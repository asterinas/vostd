use vstd::{
    arithmetic::{div_mod::lemma_div_non_zero, power2::pow2},
    prelude::*,
    seq_lib::*,
    set::lemma_set_contains_len,
};
use vstd_extra::{
    drop_tracking::*, ghost_tree::*, ownership::*, prelude::*, seq_extra::lemma_forall_seq_index,
};

use crate::specs::{
    arch::*,
    mm::{
        frame::{
            mapping::{frame_to_index, index_to_meta},
            meta_owners::MetaSlotStorage,
            meta_region_owners::MetaRegionOwners,
        },
        page_table::{
            owners::*,
            permissions::{PtBundle, tickets_complete, tickets_from, tickets_match},
            vaddr_range_proofs::*,
            *,
        },
    },
};

use crate::mm::{
    MAX_USERSPACE_VADDR,
    frame::{
        Frame,
        meta::{REF_COUNT_MAX, REF_COUNT_UNIQUE, REF_COUNT_UNUSED},
    },
    nr_subpage_per_huge,
    page_prop::PageProperty,
    page_table::*,
};
use core::marker::PhantomData;

use crate::specs::mm::frame::frame_specs::FrameRawPerms;

verus! {

broadcast use group_ghost_tree_lemmas;

pub tracked struct CursorContinuation<'rcu, C: PageTableConfig> {
    pub entry_own: EntryOwner<C>,
    pub ghost idx: usize,
    pub ghost tree_level: nat,
    pub children: Seq<Option<OwnerSubtree<C>>>,
    pub ghost guard: PageTableGuard<'rcu, C>,
}

impl<'rcu, C: PageTableConfig> CursorContinuation<'rcu, C> {
    pub open spec fn path(self) -> TreePath<NR_ENTRIES> {
        self.entry_own.path
    }

    pub open spec fn child(self) -> OwnerSubtree<C> {
        self.children[self.idx as int]->0
    }

    pub open spec fn take_child(self) -> (OwnerSubtree<C>, Self) {
        let child = self.children[self.idx as int]->0;
        let cont = Self {
            children: self.children.remove(self.idx as int).insert(self.idx as int, None),
            ..self
        };
        (child, cont)
    }

    pub proof fn tracked_take_child(tracked &mut self) -> (tracked res: OwnerSubtree<C>)
        requires
            old(self).inv(),
            old(self).idx < old(self).children.len(),
            old(self).children[old(self).idx as int] is Some,
        ensures
            res == old(self).take_child().0,
            *final(self) == old(self).take_child().1,
            res.inv(),
    {
        let tracked child = self.children.tracked_remove(old(self).idx as int).tracked_unwrap();
        self.children.tracked_insert(old(self).idx as int, None);
        child
    }

    pub open spec fn put_child(self, child: OwnerSubtree<C>) -> Self {
        Self {
            children: self.children.remove(self.idx as int).insert(self.idx as int, Some(child)),
            ..self
        }
    }

    pub proof fn tracked_put_child(tracked &mut self, tracked child: OwnerSubtree<C>)
        requires
            old(self).idx < old(self).children.len(),
            old(self).children[old(self).idx as int] is None,
        ensures
            *final(self) == old(self).put_child(child),
    {
        let _ = self.children.tracked_remove(old(self).idx as int);
        self.children.tracked_insert(old(self).idx as int, Some(child));
    }

    pub proof fn take_put_child(self)
        requires
            self.idx < self.children.len(),
            self.children[self.idx as int] is Some,
        ensures
            self.take_child().1.put_child(self.take_child().0) == self,
    {
        let child = self.take_child().0;
        let cont = self.take_child().1;
        assert(cont.put_child(child).children == self.children);
    }

    /// Taking a child preserves the continuation invariant.
    pub proof fn take_child_preserves_inv(self)
        requires
            self.inv(),
            self.idx < self.children.len(),
            self.children[self.idx as int] is Some,
        ensures
            self.take_child().1.inv(),
    {
    }

    pub open spec fn make_cont(self, idx: usize, guard: PageTableGuard<'rcu, C>) -> (Self, Self) {
        let child = Self {
            entry_own: self.children[self.idx as int]->0.value(),
            tree_level: (self.tree_level + 1) as nat,
            idx: idx,
            children: self.children[self.idx as int]->0.children(),
            guard: guard,
        };
        let cont = Self { children: self.children.update(self.idx as int, None), ..self };
        (child, cont)
    }

    pub proof fn tracked_make_cont(
        tracked &mut self,
        idx: usize,
        guard: PageTableGuard<'rcu, C>,
    ) -> (tracked res: Self)
        requires
            old(self).all_some(),
            old(self).children.len() == NR_ENTRIES,
            old(self).idx < NR_ENTRIES,
            idx < NR_ENTRIES,
        ensures
            res == old(self).make_cont(idx, guard).0,
            *final(self) == old(self).make_cont(idx, guard).1,
    {
        lemma_update_is_remove_insert(self.children, old(self).idx as int, None);
        let tracked child = self.children.tracked_remove(old(self).idx as int).tracked_unwrap();
        self.children.tracked_insert(old(self).idx as int, None);
        let tracked (entry_own, children) = child.tracked_into_parts();
        Self { entry_own, tree_level: (old(self).tree_level + 1) as nat, idx, children, guard }
    }

    pub open spec fn restore(self, child: Self) -> (Self, PageTableGuard<'rcu, C>) {
        let child_node = OwnerSubtree::new(child.entry_own, child.tree_level, child.children);
        (
            Self { children: self.children.update(self.idx as int, Some(child_node)), ..self },
            child.guard,
        )
    }

    pub proof fn tracked_restore(tracked &mut self, tracked child: Self) -> (guard: PageTableGuard<
        'rcu,
        C,
    >)
        requires
            old(self).idx < old(self).children.len(),
        ensures
            *final(self) == old(self).restore(child).0,
            guard == old(self).restore(child).1,
    {
        let tracked child_node = OwnerSubtree::tracked_new(
            child.entry_own,
            child.tree_level,
            child.children,
        );
        lemma_update_is_remove_insert(self.children, self.idx as int, Some(child_node));
        let _ = self.children.tracked_remove(self.idx as int);
        self.children.tracked_insert(self.idx as int, Some(child_node));
        child.guard
    }

    pub open spec fn new(
        owner_subtree: OwnerSubtree<C>,
        idx: usize,
        guard: PageTableGuard<'rcu, C>,
    ) -> Self {
        Self {
            entry_own: owner_subtree.value(),
            idx: idx,
            tree_level: owner_subtree.level(),
            children: owner_subtree.children(),
            guard: guard,
        }
    }

    pub proof fn tracked_new(
        tracked owner_subtree: OwnerSubtree<C>,
        idx: usize,
        guard: PageTableGuard<'rcu, C>,
    ) -> tracked Self
        returns
            Self::new(owner_subtree, idx, guard),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        let ghost tree_level = owner_subtree.level();
        let tracked (entry_own, children) = owner_subtree.tracked_into_parts();
        Self { entry_own, idx, tree_level, children, guard }
    }

    /// Every present child subtree satisfies `f` at its corresponding tree path.
    #[verifier::opaque]
    pub open spec fn map_children(
        self,
        f: spec_fn(EntryOwner<C>, TreePath<NR_ENTRIES>) -> bool,
    ) -> bool {
        forall|i: int|
            #![trigger(self.children[i])]
            0 <= i < self.children.len() ==> self.children[i] is Some
                ==> self.children[i]->0.subtree_satisfies(self.path().push_tail(i), f)
    }

    /// Extracts one child's property without exposing the sibling quantifier.
    pub proof fn lemma_map_children_unroll(
        self,
        f: spec_fn(EntryOwner<C>, TreePath<NR_ENTRIES>) -> bool,
        i: int,
    )
        requires
            self.map_children(f),
            0 <= i < self.children.len(),
            self.children[i] is Some,
        ensures
            self.children[i]->0.subtree_satisfies(self.path().push_tail(i), f),
    {
        reveal(CursorContinuation::map_children);
    }

    // map_children_lift, lemma_map_children_lift_skip_idx, as_subtree_restore
    // have been moved to tree_lemmas.rs.
    pub open spec fn level(self) -> PagingLevel {
        self.entry_own.node().level()
    }

    pub open spec fn inv_children(self) -> bool {
        self.children.all(|child: Option<OwnerSubtree<C>>| child is Some ==> child->0.inv())
    }

    pub proof fn lemma_inv_children_unroll(self, i: int)
        requires
            self.inv_children(),
            0 <= i < self.children.len(),
            self.children[i] is Some,
        ensures
            self.children[i]->0.inv(),
    {
        let pred = |child: Option<OwnerSubtree<C>>| child is Some ==> child.unwrap().inv();
        assert(pred(self.children[i]));
    }

    pub proof fn lemma_inv_children_unroll_all(self)
        requires
            self.inv_children(),
        ensures
            forall|i: int|
                #![auto]
                0 <= i < self.children.len() ==> self.children[i] is Some
                    ==> self.children[i]->0.inv(),
    {
        let pred = |child: Option<OwnerSubtree<C>>| child is Some ==> child.unwrap().inv();
        assert forall|i: int|
            0 <= i < self.children.len()
                && #[trigger] self.children[i] is Some implies self.children[i].unwrap().inv() by {
            self.lemma_inv_children_unroll(i)
        }
    }

    pub open spec fn inv_children_rel_pred(self) -> spec_fn(int, Option<OwnerSubtree<C>>) -> bool {
        |i: int, child: Option<OwnerSubtree<C>>|
            {
                child is Some ==> {
                    &&& child->0.value().is_node() ==> child->0.value().node_permission is Some
                    &&& child->0.value().slot_snapshot() == self.entry_own.node().slot_view@[i]
                    &&& child->0.value().parent_level == self.level()
                    &&& child->0.level() == self.tree_level + 1
                    &&& child->0.value().path.len() == self.entry_own.node().tree_level + 1
                    &&& child->0.value().match_pte(
                        self.entry_own.node().ptes()[i],
                        self.entry_own.node().level(),
                    )
                    &&& child->0.value().path == self.path().push_tail(i)
                }
            }
    }

    pub open spec fn inv_children_rel(self) -> bool {
        forall_seq(self.children, self.inv_children_rel_pred())
    }

    pub open spec fn pt_inv_children_pred() -> spec_fn(int, Option<OwnerSubtree<C>>) -> bool {
        |i: int, child: Option<OwnerSubtree<C>>|
            child is Some ==> PageTableOwner(child->0).pt_inv() && PageTableOwner(
                child->0,
            ).pt_complete()
    }

    pub open spec fn pt_inv_children(self) -> bool {
        forall_seq(self.children, Self::pt_inv_children_pred())
    }

    pub proof fn lemma_pt_inv_children_unroll(self, i: int)
        requires
            self.pt_inv_children(),
            0 <= i < self.children.len(),
            self.children[i] is Some,
        ensures
            PageTableOwner(self.children[i]->0).pt_inv(),
            PageTableOwner(self.children[i]->0).pt_complete(),
    {
    }

    pub proof fn lemma_inv_children_rel_unroll(self, i: int)
        requires
            self.inv_children_rel(),
            0 <= i < self.children.len(),
            self.children[i] is Some,
        ensures
            self.children[i]->0.value().is_node()
                ==> self.children[i]->0.value().node_permission is Some,
            self.children[i]->0.value().slot_snapshot() == self.entry_own.node().slot_view@[i],
            self.children[i]->0.value().parent_level == self.level(),
            self.children[i]->0.level() == self.tree_level + 1,
            self.children[i]->0.value().path.len() == self.entry_own.node().tree_level + 1,
            self.children[i]->0.value().match_pte(
                self.entry_own.node().ptes()[i],
                self.entry_own.node().level(),
            ),
            self.children[i]->0.value().path == self.path().push_tail(i),
    {
    }

    pub open spec fn inv(self) -> bool {
        &&& self.children.len() == NR_ENTRIES
        &&& 0 <= self.idx < NR_ENTRIES
        &&& self.inv_children()
        &&& self.inv_children_rel()
        &&& self.pt_inv_children()
        &&& self.entry_own.is_node()
        &&& self.entry_own.inv()
        &&& self.tree_level > 0 ==> self.entry_own.node_permission is Some
        &&& self.entry_own.node().relate_guard(self.guard)
        &&& self.tree_level == tree_level_for::<C>(self.level())
        &&& self.tree_level < C::NR_LEVELS
        &&& self.path().len() == self.tree_level
    }

    pub open spec fn all_some(self) -> bool {
        forall|i: int| 0 <= i < NR_ENTRIES ==> self.children[i] is Some
    }

    pub open spec fn all_but_index_some(self) -> bool {
        &&& forall|i: int| 0 <= i < self.idx ==> self.children[i] is Some
        &&& forall|i: int| self.idx < i < NR_ENTRIES ==> self.children[i] is Some
        &&& self.children[self.idx as int] is None
    }

    pub open spec fn inc_index(self) -> Self {
        Self { idx: (self.idx + 1) as usize, ..self }
    }

    pub proof fn do_inc_index(tracked &mut self)
        requires
            old(self).idx + 1 < NR_ENTRIES,
        ensures
            *final(self) == old(self).inc_index(),
    {
        self.idx = (self.idx + 1) as usize;
    }

    /// The cursor holds this node's lock: its guard is recorded in `guards`,
    /// and so is its lock bundle (which the cursor keeps in
    /// [`CursorOwner::held_bundles`]).
    pub open spec fn node_locked(self, guards: Guards) -> bool {
        &&& guards.lock_held(self.guard.inner.slot_vaddr())
        &&& self.entry_own.node().held_in(guards)
    }

    pub open spec fn view_mappings(self) -> Set<Mapping> {
        self.children.map(
            |i, child: Option<OwnerSubtree<C>>|
                if child is Some {
                    PageTableOwner(child->0).view_rec(self.path().push_tail(i))
                } else {
                    Set::empty()
                },
        ).to_set().flatten()
    }

    pub broadcast proof fn lemma_view_mappings_contains(self)
        ensures
            #![trigger self.view_mappings()]
            forall|m: Mapping| #[trigger]
                self.view_mappings().contains(m) ==> exists|i: int|
                    #![trigger self.children[i]]
                    0 <= i < self.children.len() && self.children[i] is Some && PageTableOwner(
                        self.children[i]->0,
                    ).view_rec(self.path().push_tail(i)).contains(m),
    {
        broadcast use group_seq_properties;

    }

    pub broadcast proof fn lemma_view_mappings_intro(self, m: Mapping, i: int)
        requires
            0 <= i < self.children.len(),
            self.children[i] is Some,
            #[trigger] PageTableOwner(self.children[i]->0).view_rec(
                self.path().push_tail(i),
            ).contains(m),
        ensures
            self.view_mappings().contains(m),
    {
        broadcast use group_seq_properties;

        let mapped = self.children.map(
            |i, child: Option<OwnerSubtree<C>>|
                if child is Some {
                    PageTableOwner(child->0).view_rec(self.path().push_tail(i))
                } else {
                    Set::empty()
                },
        );
        assert(mapped.to_set().contains(mapped[i]));
    }

    pub open spec fn as_subtree(self) -> OwnerSubtree<C> {
        OwnerSubtree::new(self.entry_own, self.tree_level, self.children)
    }

    pub open spec fn as_page_table_owner(self) -> PageTableOwner<C> {
        PageTableOwner(self.as_subtree())
    }

    pub open spec fn view_mappings_take_child_spec(self) -> Set<Mapping> {
        PageTableOwner(self.children[self.idx as int]->0).view_rec(
            self.path().push_tail(self.idx as int),
        )
    }

    /// Proves `rel_children` for a child that was taken from the continuation, modified
    /// (by protect, alloc_if_none, or split_if_mapped_huge), and placed back at the same index.
    ///
    /// The key inputs are:
    /// - `node_matching` from the operation's postcondition (provides `match_pte`)
    /// - The child's path and path length (preserved by the operation)
    /// - The entry's path (unchanged through the reconstruction)
    /// Proves `rel_children` from `node_matching`. After taking a child from a continuation,
    /// modifying it (protect/alloc/split), and restoring `entry_own.node = Some(parent_owner)`,
    /// `rel_children` holds for any `entry_own` that has `node == Some(parent_owner)` and the
    /// correct `path`.
    pub proof fn lemma_rel_children_from_node_matching(
        entry: &Entry<'_, 'rcu, C>,
        child_value: EntryOwner<C>,
        parent_owner: NodeOwner<C>,
        guard: PageTableGuard<'rcu, C>,
        entry_own: EntryOwner<C>,
        idx: usize,
    )
        requires
            entry.node_matching(child_value, parent_owner, guard),
            entry.idx == idx,
            entry_own.is_node(),
            entry_own.node() == parent_owner,
            child_value.path == entry_own.path.push_tail(idx as int),
            child_value.path.len() == parent_owner.tree_level + 1,
        ensures
            child_value.is_node() ==> child_value.node_permission is Some,
            child_value.slot_snapshot() == parent_owner.slot_view@[idx as int],
            child_value.path.len() == parent_owner.tree_level + 1,
            child_value.match_pte(parent_owner.ptes()[idx as int], parent_owner.level()),
            child_value.path == entry_own.path.push_tail(idx as int),
            child_value.parent_level == parent_owner.level(),
    {
    }

    /// After restoring `entry_own.node = Some(parent_owner)` and putting the child back
    /// at `idx`, the continuation invariant holds.
    ///
    /// Caller passes the pre-modification continuation `cont_old` and its
    /// parent_owner `parent_old` so we can recover the per-`j != idx`
    /// `inv_children_rel`/`pt_inv_children` facts from `cont_old.inv()`.
    /// Operations that take/restore (alloc_if_none, split_if_mapped_huge,
    /// protect, replace) all preserve the parent's other PTEs and the
    /// children at `j != idx`.
    pub proof fn lemma_continuation_inv_holds_after_child_restore(
        self,
        cont_old: Self,
        parent_old: NodeOwner<C>,
    )
        requires
    // Old continuation was inv with parent_old wired in

            cont_old.inv(),
            cont_old.entry_own.is_node(),
            cont_old.entry_own.node() == parent_old,
            // Frozen fields shared with cont_old
            self.children.len() == cont_old.children.len(),
            self.idx == cont_old.idx,
            self.tree_level == cont_old.tree_level,
            self.guard == cont_old.guard,
            // entry_own changed only by the Node payload and otherwise keeps
            // the surrounding owner metadata.
            self.entry_own.is_absent() == cont_old.entry_own.is_absent(),
            self.entry_own.path == cont_old.entry_own.path,
            self.entry_own.parent_level == cont_old.entry_own.parent_level,
            self.entry_own.node_permission == cont_old.entry_own.node_permission,
            // entry_own's new parent is well-formed and structurally matches the old
            self.entry_own.is_node(),
            self.entry_own.inv(),
            self.entry_own.node().relate_guard(self.guard),
            self.entry_own.node().level() == parent_old.level(),
            self.entry_own.node().tree_level == parent_old.tree_level,
            // Other PTEs preserved (operation only touched the entry at idx)
            forall|j: int|
                0 <= j < NR_ENTRIES && j != self.idx ==> #[trigger] self.entry_own.node().ptes()[j]
                    == parent_old.ptes()[j],
            forall|j: int|
                0 <= j < NR_ENTRIES && j != self.idx
                    ==> #[trigger] self.entry_own.node().slot_view@[j] == parent_old.slot_view@[j],
            // Children at j != idx untouched
            forall|j: int|
                0 <= j < NR_ENTRIES && j != self.idx ==> #[trigger] self.children[j]
                    == cont_old.children[j],
            // Standard size/index facts (also implied by cont_old.inv()
            // + frozen fields, but stated directly to avoid extra unrolls).
            self.children.len() == NR_ENTRIES,
            0 <= self.idx < NR_ENTRIES,
            self.tree_level == tree_level_for::<C>(self.level()),
            self.tree_level < C::NR_LEVELS,
            self.path().len() == self.tree_level,
            // The new child at idx is well-formed
            self.children[self.idx as int] is Some,
            self.children[self.idx as int]->0.inv(),
            self.children[self.idx as int]->0.value().is_node()
                ==> self.children[self.idx as int]->0.value().node_permission is Some,
            self.children[self.idx as int]->0.value().slot_snapshot()
                == self.entry_own.node().slot_view@[self.idx as int],
            self.children[self.idx as int]->0.value().parent_level == self.level(),
            self.children[self.idx as int]->0.value().path == self.path().push_tail(
                self.idx as int,
            ),
            self.children[self.idx as int]->0.level() == self.tree_level + 1,
            self.children[self.idx as int]->0.value().path.len() == self.entry_own.node().tree_level
                + 1,
            self.children[self.idx as int]->0.value().match_pte(
                self.entry_own.node().ptes()[self.idx as int],
                self.entry_own.node().level(),
            ),
            // The new child satisfies the PT-specific tree invariant. This is
            // operation-specific (alloc_if_none/protect/split_if_mapped_huge/
            // replace each establish it differently) so it's lifted to a
            // precondition rather than discharged here.
            PageTableOwner(self.children[self.idx as int]->0).pt_inv(),
            PageTableOwner(self.children[self.idx as int]->0).pt_complete(),
        ensures
            self.inv(),
    {
    }

    pub proof fn tracked_new_child(
        tracked &self,
        paddr: Paddr,
        prop: PageProperty,
        permission: Option<FrameRawPerms>,
    ) -> (tracked res: OwnerSubtree<C>)
        requires
            self.inv(),
            self.level() <= C::NR_LEVELS,
            valid_arch_paddr(paddr),
            permission is Some ==> paddr < MAX_PADDR,
            paddr % page_size::<C>(self.level()) == 0,
            paddr + page_size::<C>(self.level()) <= CurrentArch::ARCH_MAX_PADDR,
            C::raw_item_well_formed((paddr, self.level(), prop, Tracked(permission))),
            C::E::new_page_req(paddr, self.level(), prop),
            self.path().push_tail(self.idx as int).inv(),
        ensures
            res.value() == EntryOwner::<C>::new_frame(
                paddr,
                self.path().push_tail(self.idx as int),
                self.level(),
                prop,
                permission,
            ),
            res.inv(),
            res.level() == self.tree_level + 1,
            res == OwnerSubtree::new_val(res.value(), res.level() as nat),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        let tracked mut owner = EntryOwner::<C>::tracked_new_frame(
            paddr,
            self.path().push_tail(self.idx as int),
            self.level(),
            prop,
            permission,
        );
        OwnerSubtree::tracked_new_val(owner, self.tree_level + 1)
    }

    pub broadcast group group_lemmas {
        CursorContinuation::lemma_view_mappings_contains,
        CursorContinuation::lemma_view_mappings_intro,
    }
}

/// No node in the subtree has a live guard.
pub open spec fn node_unguarded<C: PageTableConfig>(guards: Guards) -> spec_fn(
    EntryOwner<C>,
    TreePath<NR_ENTRIES>,
) -> bool {
    |e: EntryOwner<C>, p: TreePath<NR_ENTRIES>|
        e.is_node() ==> {
            &&& guards.unlocked(e.node().slot_vaddr())
            &&& !guards.held.contains_key(e.node().slot_vaddr())
        }
}

/// No node strictly below the root of `t` has a live guard.
pub open spec fn children_unguarded<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    guards: Guards,
) -> bool {
    forall|i: int|
        0 <= i < NR_ENTRIES && #[trigger] t.has_child(i) ==> t.child(i).subtree_satisfies(
            t.value().path.push_tail(i),
            node_unguarded::<C>(guards),
        )
}

pub tracked struct CursorOwner<'rcu, C: PageTableConfig> {
    pub ghost level: PagingLevel,
    pub continuations: Map<int, CursorContinuation<'rcu, C>>,
    /// The lock bundles of the nodes the cursor has locked, by node address.
    /// They are recorded in `Guards::held` ([`Guards::held_bundles_wf`]); the page
    /// table tree in `continuations` does not hold them.
    pub held_bundles: Map<usize, PtBundle>,
    pub ghost va: Vaddr,
    pub ghost barrier_va: Range<Vaddr>,
    pub ghost guard_level: PagingLevel,
    pub ghost prefix: Vaddr,
    pub ghost popped_too_high: bool,
}

impl<'rcu, C: PageTableConfig> Inv for CursorOwner<'rcu, C> {
    open spec fn inv(self) -> bool {
        &&& self.va % C::BASE_PAGE_SIZE == 0
        &&& 1 <= self.level <= C::NR_LEVELS
        &&& 1 <= self.guard_level
            <= C::NR_LEVELS
        // A terminal cursor may equal the managed range's exclusive end.
        &&& page_table_managed_start_spec::<C>() <= self.va <= page_table_managed_end_spec::<C>()
        &&& self.locked_range().start <= self.barrier_va.start < self.barrier_va.end
            <= self.locked_range().end
        &&& self.barrier_va.start % C::BASE_PAGE_SIZE == 0
        &&& self.barrier_va.end % C::BASE_PAGE_SIZE == 0
        &&& is_valid_range_spec::<C>(self.barrier_va)
        &&& self.barrier_va.end + page_size::<C>(self.guard_level)
            <= page_table_coverage_end_spec::<
            C,
        >()
        // End states may retain a cursor level above the guard.
        &&& self.popped_too_high ==> self.level >= self.guard_level
        &&& !self.popped_too_high ==> self.level <= self.guard_level
            || self.at_or_past_barrier_end()
        &&& self.continuations[self.level - 1].all_some()
        &&& forall|i: int|
            self.level <= i < C::NR_LEVELS ==> {
                (#[trigger] self.continuations[i]).all_but_index_some()
            }
        &&& self.level <= C::NR_LEVELS - 1 ==> {
            &&& C::TOP_LEVEL_INDEX_RANGE.start <= self.continuations[C::NR_LEVELS - 1].idx
                < C::TOP_LEVEL_INDEX_RANGE.end
        }
        &&& forall|j: int|
            #![trigger self.continuations[C::NR_LEVELS - 1].children[j]]
            0 <= j < NR_ENTRIES && !(C::TOP_LEVEL_INDEX_RANGE.start <= j
                < C::TOP_LEVEL_INDEX_RANGE.end) ==> {
                self.continuations[C::NR_LEVELS - 1].children[j] matches Some(child) ==> {
                    child.value().is_borrowed() || child.value().is_absent()
                }
            }
        &&& self.prefix % C::BASE_PAGE_SIZE == 0
        &&& self.prefix <= self.va
        &&& forall|i: int|
            1 <= i <= self.guard_level ==> #[trigger] pte_index_spec::<C>(
                self.prefix,
                i as PagingLevel,
            ) == 0
        &&& self.guard_level < C::NR_LEVELS ==> page_table_managed_start_spec::<C>() <= self.prefix
            < page_table_managed_end_spec::<C>()
        &&& vaddr_leading_part_spec::<C>(self.va) == vaddr_leading_part_spec::<C>(self.prefix)
        &&& vaddr_leading_part_spec::<C>(self.prefix) == page_table_coverage_start_spec::<C>()
        &&& self.level <= self.guard_level ==> forall|i: int|
            #![trigger self.continuations[i].idx]
            self.guard_level <= i < C::NR_LEVELS ==> self.continuations[i].idx == pte_index_spec::<
                C,
            >(self.prefix, (i + 1) as PagingLevel)
        &&& !self.popped_too_high && (self.in_locked_range() || self.level < self.guard_level)
            ==> forall|i: int|
            self.guard_level <= i < C::NR_LEVELS ==> #[trigger] pte_index_spec::<C>(
                self.va,
                (i + 1) as PagingLevel,
            ) == pte_index_spec::<C>(
                self.prefix,
                (i + 1) as PagingLevel,
            )
        // Extending MAX_NR_LEVELS requires more clauses here and in Cursor::wf.
        &&& self.level <= 4 <= C::NR_LEVELS ==> {
            &&& self.continuations.contains_key(3)
            &&& self.continuations[3].inv()
            &&& self.continuations[3].level() == 4
            &&& self.continuations[3].entry_own.parent_level
                == 5
            // After leaving the guard node, its continuations retain their old indices.
            &&& self.in_locked_range() ==> pte_index_spec::<C>(self.va, 4)
                == self.continuations[3].idx
        }
        &&& self.level <= 3 <= C::NR_LEVELS ==> {
            &&& self.continuations.contains_key(2)
            &&& self.continuations[2].inv()
            &&& self.continuations[2].level() == 3
            &&& self.continuations[2].entry_own.parent_level == 4
            &&& self.in_locked_range() ==> pte_index_spec::<C>(self.va, 3)
                == self.continuations[2].idx
            &&& 4 <= C::NR_LEVELS ==> self.continuations[2].guard.inner.slot_vaddr()
                != self.continuations[3].guard.inner.slot_vaddr()
            &&& 3 < C::NR_LEVELS ==> {
                // Path consistency: child path = parent path pushed with parent's index
                &&& self.continuations[2].path() == self.continuations[3].path().push_tail(
                    self.continuations[3].idx as int,
                )
                // PTE consistency
                &&& self.continuations[2].entry_own.path.len()
                    == self.continuations[3].entry_own.node().tree_level + 1
                &&& self.continuations[2].entry_own.match_pte(
                    self.continuations[3].entry_own.node().ptes()[self.continuations[3].idx as int],
                    self.continuations[3].entry_own.node().level(),
                )
                &&& self.continuations[2].entry_own.parent_level
                    == self.continuations[3].entry_own.node().level()
                &&& self.continuations[2].entry_own.slot_snapshot()
                    == self.continuations[3].entry_own.node().slot_view@[self.continuations[3].idx as int]
            }
        }
        &&& self.level <= 2 <= C::NR_LEVELS ==> {
            &&& self.continuations.contains_key(1)
            &&& self.continuations[1].inv()
            &&& self.continuations[1].level() == 2
            &&& self.continuations[1].entry_own.parent_level == 3
            &&& self.in_locked_range() ==> pte_index_spec::<C>(self.va, 2)
                == self.continuations[1].idx
            &&& 3 <= C::NR_LEVELS ==> self.continuations[1].guard.inner.slot_vaddr()
                != self.continuations[2].guard.inner.slot_vaddr()
            &&& 4 <= C::NR_LEVELS ==> self.continuations[1].guard.inner.slot_vaddr()
                != self.continuations[3].guard.inner.slot_vaddr()
            &&& 2 < C::NR_LEVELS ==> {
                // Path consistency: child path = parent path pushed with parent's index
                &&& self.continuations[1].path() == self.continuations[2].path().push_tail(
                    self.continuations[2].idx as int,
                )
                // PTE consistency
                &&& self.continuations[1].entry_own.path.len()
                    == self.continuations[2].entry_own.node().tree_level + 1
                &&& self.continuations[1].entry_own.match_pte(
                    self.continuations[2].entry_own.node().ptes()[self.continuations[2].idx as int],
                    self.continuations[2].entry_own.node().level(),
                )
                &&& self.continuations[1].entry_own.parent_level
                    == self.continuations[2].entry_own.node().level()
                &&& self.continuations[1].entry_own.slot_snapshot()
                    == self.continuations[2].entry_own.node().slot_view@[self.continuations[2].idx as int]
            }
        }
        &&& self.level <= 1 <= C::NR_LEVELS ==> {
            &&& self.continuations.contains_key(0)
            &&& self.continuations[0].inv()
            &&& self.continuations[0].level() == 1
            &&& self.continuations[0].entry_own.parent_level == 2
            &&& self.in_locked_range() ==> pte_index_spec::<C>(self.va, 1)
                == self.continuations[0].idx
            &&& 2 <= C::NR_LEVELS ==> self.continuations[0].guard.inner.slot_vaddr()
                != self.continuations[1].guard.inner.slot_vaddr()
            &&& 3 <= C::NR_LEVELS ==> self.continuations[0].guard.inner.slot_vaddr()
                != self.continuations[2].guard.inner.slot_vaddr()
            &&& 4 <= C::NR_LEVELS ==> self.continuations[0].guard.inner.slot_vaddr()
                != self.continuations[3].guard.inner.slot_vaddr()
            &&& 1 < C::NR_LEVELS ==> {
                // Path consistency: child path = parent path pushed with parent's index
                &&& self.continuations[0].path() == self.continuations[1].path().push_tail(
                    self.continuations[1].idx as int,
                )
                // PTE consistency
                &&& self.continuations[0].entry_own.path.len()
                    == self.continuations[1].entry_own.node().tree_level + 1
                &&& self.continuations[0].entry_own.match_pte(
                    self.continuations[1].entry_own.node().ptes()[self.continuations[1].idx as int],
                    self.continuations[1].entry_own.node().level(),
                )
                &&& self.continuations[0].entry_own.parent_level
                    == self.continuations[1].entry_own.node().level()
                &&& self.continuations[0].entry_own.slot_snapshot()
                    == self.continuations[1].entry_own.node().slot_view@[self.continuations[1].idx as int]
            }
        }
    }
}

impl<'rcu, C: PageTableConfig> CursorOwner<'rcu, C> {
    /// Whether the VA range of the entry at `path` overlaps `barrier`. An
    /// entry's range is the part of the address space its parent maps through it.
    pub open spec fn overlaps_barrier(
        owner: EntryOwner<C>,
        path: TreePath<NR_ENTRIES>,
        barrier: Range<Vaddr>,
    ) -> bool {
        &&& (vaddr_of::<C>(path) as int) < barrier.end
        &&& barrier.start < vaddr_of::<C>(path) as int + page_size::<C>(owner.parent_level) as int
    }

    /// A node below the cursor's path has no live guard, and if its VA range
    /// overlaps the cursor's `barrier` range the cursor holds its lock bundle:
    /// those are the nodes [`dfs_acquire_lock`] locked when the cursor was
    /// created, and the nodes the cursor has allocated in the range since.
    /// Nodes outside the range may be locked by other cursors.
    ///
    /// [`dfs_acquire_lock`]: crate::mm::page_table::cursor::locking
    pub open spec fn node_unlocked(guards: Guards, barrier: Range<Vaddr>) -> (spec_fn(
        EntryOwner<C>,
        TreePath<NR_ENTRIES>,
    ) -> bool) {
        |owner: EntryOwner<C>, path: TreePath<NR_ENTRIES>|
            owner.is_node() ==> {
                &&& guards.unlocked(owner.node().slot_vaddr())
                &&& Self::overlaps_barrier(owner, path, barrier) ==> owner.node().held_in(guards)
            }
    }

    /// [`Self::node_unlocked`], except that the node at `addr` may have a guard.
    pub open spec fn node_unlocked_except(
        guards: Guards,
        addr: usize,
        barrier: Range<Vaddr>,
    ) -> (spec_fn(EntryOwner<C>, TreePath<NR_ENTRIES>) -> bool) {
        |owner: EntryOwner<C>, path: TreePath<NR_ENTRIES>|
            owner.is_node() ==> {
                &&& owner.node().slot_vaddr() != addr ==> guards.unlocked(owner.node().slot_vaddr())
                &&& Self::overlaps_barrier(owner, path, barrier) ==> owner.node().held_in(guards)
            }
    }

    pub open spec fn map_full_tree(
        self,
        f: spec_fn(EntryOwner<C>, TreePath<NR_ENTRIES>) -> bool,
    ) -> bool {
        forall|i: int|
            #![trigger self.continuations[i]]
            self.level - 1 <= i < C::NR_LEVELS ==> { self.continuations[i].map_children(f) }
    }

    /// The cursor holds the lock bundle of its current node.
    pub proof fn lemma_cur_node_locked(self, guards: Guards)
        requires
            self.nodes_locked(guards),
            guards.held_bundles_wf(self.held_bundles),
            1 <= self.level <= self.guard_level,
        ensures
            self.cur_node_bundle_ok(),
    {
        assert(self.continuations[self.level - 1].node_locked(guards));
    }

    /// Every frame at or above the cursor's own has a slot index in range.
    pub proof fn lemma_frame_indices_bounded(self)
        ensures
            self.inv() ==> forall|i: int|
                #![trigger self.continuations[i]]
                self.level - 1 <= i < C::NR_LEVELS ==> self.continuations[i].idx < NR_ENTRIES,
    {
        C::lemma_paging_consts_properties();
        if self.inv() {
            assert forall|i: int|
                #![trigger self.continuations[i]]
                self.level - 1 <= i < C::NR_LEVELS implies self.continuations[i].idx
                < NR_ENTRIES by {
                assert(self.continuations[i].inv());
            }
        }
    }

    /// The cursor's node is none of the nodes above it.
    pub proof fn lemma_spine_avoids_cur_node(self)
        requires
            self.inv(),
            self.level <= self.guard_level,
        ensures
            forall|i: int|
                #![trigger self.continuations[i]]
                self.level <= i < C::NR_LEVELS
                    ==> self.continuations[i].entry_own.node().slot_vaddr() != self.cur_node_addr(),
    {
        C::lemma_paging_consts_properties();
        assert forall|i: int|
            #![trigger self.continuations[i]]
            self.level <= i
                < C::NR_LEVELS implies self.continuations[i].entry_own.node().slot_vaddr()
            != self.cur_node_addr() by {
            assert(self.continuations[i].inv());
            assert(self.continuations[self.level - 1].inv());
        }
    }

    /// One frame of the spine is held.
    pub proof fn tracked_lemma_frame_held(
        tracked &self,
        i: int,
        guards: Guards,
        regions: MetaRegionOwners,
    )
        requires
            self.inv(),
            self.nodes_locked(guards),
            guards.held_bundles_wf(self.held_bundles),
            self.metaregion_sound(regions),
            self.level - 1 <= i < self.guard_level,
        ensures
            self.continuations[i].entry_own.is_node(),
            self.continuations[i].idx < NR_ENTRIES,
            self.continuations[i].children.len() == NR_ENTRIES,
            node_bundle_ok(self.continuations[i].entry_own.node(), self.held_bundles),
    {
        C::lemma_paging_consts_properties();
        let ghost node = self.continuations[i].entry_own.node();
        assert(self.continuations[i].inv());
        self.lemma_cont_entry_metaregion_at(regions, i);
        assert(self.continuations[i].node_locked(guards));
        node.lemma_held_bundle(guards, self.held_bundles);
        let tracked cont = self.continuations.tracked_borrow(i);
        let tracked n = cont.entry_own.tracked_borrow_node();
        n.tracked_lemma_holds(self.held_bundles.tracked_borrow(node.slot_vaddr()));
    }

    /// The whole spine is held, from the cursor's own frame up to the guard.
    pub proof fn tracked_lemma_spine_held(tracked &self, guards: Guards, regions: MetaRegionOwners)
        requires
            self.inv(),
            self.nodes_locked(guards),
            guards.held_bundles_wf(self.held_bundles),
            self.metaregion_sound(regions),
        ensures
            forall|i: int|
                self.level - 1 <= i < self.guard_level ==> {
                    &&& (#[trigger] self.continuations[i]).entry_own.is_node()
                    &&& self.continuations[i].idx < NR_ENTRIES
                    &&& self.continuations[i].children.len() == NR_ENTRIES
                    &&& node_bundle_ok(self.continuations[i].entry_own.node(), self.held_bundles)
                },
    {
        C::lemma_paging_consts_properties();
        if self.level - 1 <= 0 < self.guard_level {
            self.tracked_lemma_frame_held(0, guards, regions);
        }
        if self.level - 1 <= 1 < self.guard_level {
            self.tracked_lemma_frame_held(1, guards, regions);
        }
        if self.level - 1 <= 2 < self.guard_level {
            self.tracked_lemma_frame_held(2, guards, regions);
        }
        if self.level - 1 <= 3 < self.guard_level {
            self.tracked_lemma_frame_held(3, guards, regions);
        }
        assert forall|i: int| self.level - 1 <= i < self.guard_level implies {
            &&& (#[trigger] self.continuations[i]).entry_own.is_node()
            &&& node_bundle_ok(self.continuations[i].entry_own.node(), self.held_bundles)
        } by {
            assert(0 <= i < 4);
        }
    }

    /// The address of the cursor's current node.
    pub open spec fn cur_node_addr(self) -> usize {
        self.continuations[self.level - 1].entry_own.node().slot_vaddr()
    }

    /// The cursor holds the lock bundle of its current node, ready to be
    /// unlocked.
    pub open spec fn cur_node_bundle_ok(self) -> bool {
        let node = self.continuations[self.level - 1].entry_own.node();
        &&& self.held_bundles.contains_key(node.slot_vaddr())
        &&& self.held_bundles[node.slot_vaddr()].lock_const() == node.meta_value().lock.constant()
        &&& self.held_bundles[node.slot_vaddr()].inv_bundle()
    }

    /// While the cursor is in its barrier range, the entry it points to overlaps
    /// the barrier range, so if it is a node the cursor holds its lock bundle.
    pub proof fn lemma_cur_entry_overlaps_barrier(self)
        requires
            self.inv(),
            self.in_barrier_va(),
        ensures
            Self::overlaps_barrier(
                self.cur_entry_owner(),
                self.continuations[self.level - 1].path().push_tail(self.index() as int),
                self.barrier_va,
            ),
    {
        let cont = self.continuations[self.level - 1];
        self.cur_va_in_subtree_range();
        self.lemma_inv_continuation(self.level - 1);
        cont.lemma_inv_children_rel_unroll(self.index() as int);
        C::lemma_paging_consts_properties();
        crate::specs::arch::lemma_arch_specific_consts_properties::<C>();
        crate::specs::mm::page_table::cursor::page_size_lemmas::lemma_page_size_is_pow2_pte_index_bit_offset::<
            C,
        >(self.level);
        crate::specs::mm::page_table::cursor::page_size_lemmas::lemma_page_size_spec_values::<C>();
        vstd::arithmetic::power2::lemma2_to64();
        assert(self.cur_entry_owner().parent_level == self.level);
        assert(page_size::<C>(self.level) == page_size::<PagingConsts>(self.level));
        assert(self.cur_subtree().value().path == cont.path().push_tail(self.index() as int));
    }

    pub open spec fn children_not_locked(self, guards: Guards) -> bool {
        self.map_full_tree(Self::node_unlocked(guards, self.barrier_va))
    }

    pub proof fn lemma_children_not_locked_unroll(self, guards: Guards)
        requires
            self.children_not_locked(guards),
        ensures
            forall|i: int|
                #![trigger self.continuations[i]]
                self.level - 1 <= i < C::NR_LEVELS ==> self.continuations[i].map_children(
                    Self::node_unlocked(guards, self.barrier_va),
                ),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
    }

    pub open spec fn only_current_locked(self, guards: Guards) -> bool {
        self.map_full_tree(
            Self::node_unlocked_except(
                guards,
                self.cur_entry_owner().node().slot_vaddr(),
                self.barrier_va,
            ),
        )
    }

    pub proof fn lemma_never_drop_restores_children_not_locked(
        self,
        guard: PageTableGuard<'rcu, C>,
        guards0: Guards,
        guards1: Guards,
    )
        requires
            self.inv(),
            self.only_current_locked(guards0),
            guards0.lock_held(guard.inner.slot_vaddr()),
            guards1.guards == guards0.guards.remove(guard.inner.slot_vaddr()),
            guards1.held == guards0.held,
            self.cur_entry_owner().is_node(),
            guard.inner.slot_vaddr() == self.cur_entry_owner().node().slot_vaddr(),
        ensures
            self.children_not_locked(guards1),
    {
        let current_addr = self.cur_entry_owner().node().slot_vaddr();
        let f = Self::node_unlocked_except(guards0, current_addr, self.barrier_va);
        let g = Self::node_unlocked(guards1, self.barrier_va);

        self.lemma_map_children_implies(f, g);
    }

    pub open spec fn nodes_locked(self, guards: Guards) -> bool {
        forall|i: int|
            #![trigger self.continuations[i]]
            self.level - 1 <= i < self.guard_level ==> { self.continuations[i].node_locked(guards) }
    }

    pub open spec fn index(self) -> usize {
        self.continuations[self.level - 1].idx
    }

    pub open spec fn inc_index(self) -> Self {
        Self {
            continuations: self.continuations.insert(
                self.level - 1,
                self.continuations[self.level - 1].inc_index(),
            ),
            va: vaddr_replace_pte_index_spec::<C>(
                self.va,
                self.level,
                self.continuations[self.level - 1].inc_index().idx as int,
            ),
            popped_too_high: false,
            ..self
        }
    }

    /// Advances to the next slot boundary in one ghost update, without exposing an unaligned intermediate VA.
    #[verifier::spinoff_prover]
    pub proof fn do_inc_index_and_zero(tracked &mut self)
        requires
            old(self).inv(),
            old(self).level <= old(self).guard_level,
            old(self).in_barrier_va(),
            old(self).continuations[old(self).level - 1].idx + 1 < NR_ENTRIES,
            old(self).level == C::NR_LEVELS ==> (old(self).continuations[old(self).level - 1].idx
                + 1) <= C::TOP_LEVEL_INDEX_RANGE.end,
        ensures
            final(self).inv(),
            *final(self) == old(self).inc_index().zero_below_level(),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        lemma_page_table_managed_index_bounds::<C>(old(self).va);
        old(self).lemma_cur_pte_index();
        lemma_inc_slot_indices::<C>(old(self).va, old(self).level);
        old(self).lemma_inc_index_va();
        old(self).inc_and_zero_increases_va();
        lemma_align_down_indices::<C>(old(self).inc_index().va, old(self).level);
        lemma_page_size_divides::<C>(old(self).level, C::NR_LEVELS);
        lemma_nat_align_down_within_block(
            old(self).va as nat,
            page_size::<C>(old(self).level) as nat,
            page_size::<C>(C::NR_LEVELS) as nat,
        );
        let level = old(self).level;
        let next = old(self).inc_index().va;
        assert(next == old(self).va + page_size::<C>(level));
        assert(old(self).inc_index().zero_below_level().va == nat_align_down(
            next as nat,
            page_size::<C>(level) as nat,
        ) as Vaddr);
        self.popped_too_high = false;
        let tracked mut cont = self.continuations.tracked_remove(self.level - 1);
        cont.do_inc_index();
        self.va = old(self).inc_index().zero_below_level().va;
        lemma_page_table_managed_index_bounds::<C>(self.va);
        self.continuations.tracked_insert(self.level - 1, cont);
        assert(self.continuations == old(self).continuations.insert(self.level - 1, cont));
        if self.in_barrier_va() {
            old(self).lemma_barrier_va_bounds(self.va);
        }
        assert forall|i: PagingLevel|
            level <= i <= C::NR_LEVELS implies #[trigger] pte_index_spec::<C>(self.va, i)
            == pte_index_spec::<C>(old(self).va, i) + if i == level {
            1int
        } else {
            0int
        } by {
            lemma_inc_slot_indices::<C>(old(self).va, level);
            assert(pte_index_spec::<C>(next, i) == pte_index_spec::<C>(old(self).va, i) + if i
                == level {
                1int
            } else {
                0int
            });
            lemma_align_down_indices::<C>(next, level);
            assert(self.va == nat_align_down(next as nat, page_size::<C>(level) as nat) as Vaddr);
            assert(pte_index_spec::<C>(self.va, i) == pte_index_spec::<C>(next, i));
        };
        if self.level <= 1 <= C::NR_LEVELS {
            assert(self.in_locked_range() ==> pte_index_spec::<C>(self.va, 1)
                == self.continuations[0].idx);
        }
        if self.level <= 2 <= C::NR_LEVELS {
            assert(self.in_locked_range() ==> pte_index_spec::<C>(self.va, 2)
                == self.continuations[1].idx);
        }
        if self.level <= 3 <= C::NR_LEVELS {
            assert(self.in_locked_range() ==> pte_index_spec::<C>(self.va, 3)
                == self.continuations[2].idx);
        }
        if self.level <= 4 <= C::NR_LEVELS {
            assert(self.in_locked_range() ==> pte_index_spec::<C>(self.va, 4)
                == self.continuations[3].idx);
        }
    }

    pub proof fn lemma_inv_continuation(self, i: int)
        requires
            self.inv(),
            self.level - 1 <= i <= C::NR_LEVELS - 1,
        ensures
            self.continuations.contains_key(i),
            self.continuations[i].inv(),
            self.continuations[i].children.len() == NR_ENTRIES,
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
    }

    pub open spec fn view_mappings(self) -> Set<Mapping> {
        self.continuations.filter_keys(|k| self.level - 1 <= k < C::NR_LEVELS).map_values(
            |cont: CursorContinuation<'rcu, C>| cont.view_mappings(),
        ).values().flatten()
    }

    pub broadcast proof fn lemma_view_mappings_contains(self)
        requires
            1 <= self.level <= C::NR_LEVELS,
        ensures
            #![trigger self.view_mappings()]
            forall|m: Mapping| #[trigger]
                self.view_mappings().contains(m) ==> exists|i: int|
                    #![trigger self.continuations[i]]
                    self.level - 1 <= i < C::NR_LEVELS
                        && self.continuations[i].view_mappings().contains(m),
    {
        broadcast use vstd::map_lib::group_map_properties;

    }

    pub broadcast proof fn lemma_view_mappings_intro(self, m: Mapping, i: int)
        requires
            1 <= self.level <= C::NR_LEVELS,
            self.level - 1 <= i < C::NR_LEVELS,
            self.continuations.contains_key(i),
            #[trigger] self.continuations[i].view_mappings().contains(m),
        ensures
            self.view_mappings().contains(m),
    {
        broadcast use vstd::map_lib::group_map_properties;

        let filtered = self.continuations.filter_keys(|k| self.level - 1 <= k < C::NR_LEVELS);
        let mapped = filtered.map_values(|cont: CursorContinuation<'rcu, C>| cont.view_mappings());
        let values = mapped.values();
        assert(values.contains(mapped[i]));
    }

    pub open spec fn as_page_table_owner(self) -> PageTableOwner<C> {
        self.restore_to_level(C::NR_LEVELS).as_page_table_owner()
    }

    /// Reassembles the cursor chain through an actual page-table level.
    pub open spec fn restore_to_level(self, level: PagingLevel) -> CursorContinuation<'rcu, C>
        decreases level,
    {
        if level <= self.level {
            self.continuations[self.level - 1]
        } else {
            self.continuations[level - 1].restore(
                self.restore_to_level((level - 1) as PagingLevel),
            ).0
        }
    }

    pub open spec fn held_tree_wf(self) -> bool {
        held_nodes_wf(self.restore_to_level(self.guard_level).as_subtree(), self.held_bundles)
    }

    pub open spec fn cur_entry_owner(self) -> EntryOwner<C> {
        self.cur_subtree().value()
    }

    pub open spec fn cur_subtree(self) -> OwnerSubtree<C> {
        self.continuations[self.level - 1].children[self.index() as int]->0
    }

    /// Proves `clone_requires` for the item reconstructed from the current frame entry.
    pub proof fn lemma_cur_frame_clone_requires(
        self,
        item: C::Item,
        pa: Paddr,
        level: PagingLevel,
        prop: PageProperty,
        regions: MetaRegionOwners,
    )
        requires
            self.inv(),
            regions.inv(),
            self.metaregion_sound(regions),
            self.cur_entry_owner().is_frame(),
            pa == self.cur_entry_owner().frame().mapped_pa,
            C::item_from_raw(pa, level, prop, C::item_into_raw(item).3) == item,
            C::item_into_raw(item).3@ == self.cur_entry_owner().frame_permission(),
            C::item_into_raw(item).3@ is Some ==> valid_frame_paddr(pa),
            C::raw_item_well_formed((pa, level, prop, C::item_into_raw(item).3)),
            // The recorded entry trackedness matches the item being cloned.
            (C::item_into_raw(item).3@ is Some) == self.cur_entry_owner().frame_is_tracked(),
            C::item_into_raw(item).3@ is Some ==> regions.slot_owner(pa).ref_count()
                < REF_COUNT_MAX,
        ensures
            item.clone_requires(regions),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        let cont = self.continuations[self.level - 1];
        cont.lemma_map_children_unroll(
            PageTableOwner::<C>::metaregion_sound_pred(regions),
            cont.idx as int,
        );
        C::lemma_clone_requires_concrete(item, pa, level, prop, regions);
    }

    /// Incrementing the ref count of the current frame preserves `regions.inv()` and
    /// `self.metaregion_sound(new_regions)`.
    pub proof fn lemma_clone_item_preserves_invariants(
        self,
        old_regions: MetaRegionOwners,
        new_regions: MetaRegionOwners,
        idx: int,
    )
        requires
            self.inv(),
            self.metaregion_sound(old_regions),
            old_regions.inv(),
            self.cur_entry_owner().is_frame(),
            idx == frame_to_index(self.cur_entry_owner().frame().mapped_pa),
            old_regions.slot_owners.contains_key(idx),
            new_regions.slot_owners.contains_key(idx),
            // rc at idx is incremented by 1
            new_regions.ref_count(idx) == old_regions.ref_count(idx) + 1,
            // All other inner_perms fields at idx are identical (same tracked object)
            new_regions.slot_owners[idx].ref_count_perm.id()
                == old_regions.slot_owners[idx].ref_count_perm.id(),
            new_regions.slot_owners[idx].metadata_perm.id()
                == old_regions.slot_owners[idx].metadata_perm.id(),
            new_regions.slot_owners[idx].metadata_perm()
                == old_regions.slot_owners[idx].metadata_perm(),
            new_regions.slot_owners[idx].metadata_perm.frac() + 1
                == old_regions.slot_owners[idx].metadata_perm.frac(),
            new_regions.slot_owners[idx].in_list_perm == old_regions.slot_owners[idx].in_list_perm,
            // Other MetaSlotOwner fields at idx unchanged
            new_regions.slot_owners[idx].paths_in_pt == old_regions.slot_owners[idx].paths_in_pt,
            new_regions.slot_owners[idx].slot_vaddr == old_regions.slot_owners[idx].slot_vaddr,
            new_regions.slot_owners[idx].usage == old_regions.slot_owners[idx].usage,
            // All other slot_owners unchanged
            new_regions.slot_owners.dom() == old_regions.slot_owners.dom(),
            forall|i: int|
                #![trigger new_regions.slot_owners[i]]
                i != idx && old_regions.slot_owners.contains_key(i) ==> new_regions.slot_owners[i]
                    == old_regions.slot_owners[i],
            // slots map unchanged
            new_regions.slots == old_regions.slots,
            new_regions.parentage == old_regions.parentage,
            new_regions.inv(),
            // obligation ledger unchanged (clone bumps a ref count only)
            // rc overflow guard: old rc is a normal shared count; the bumped rc fits
            // in the valid `[1, REF_COUNT_MAX]` range. The `<=` form (vs strict `<`)
            // matches what callers actually have: post-`clone_item`, the new rc is
            // bounded by the slot's `inv()` (which permits `rc == REF_COUNT_MAX`).
            0 < old_regions.ref_count(idx),
            old_regions.ref_count(idx) + 1 <= REF_COUNT_MAX,
        ensures
            new_regions.inv(),
            self.metaregion_sound(new_regions),
    {
        self.lemma_metaregion_slot_owners_rc_increment(old_regions, new_regions, idx);
    }

    /// A new frame subtree at the current position has mappings equal to the singleton
    /// mapping covering the current slot range.
    pub proof fn lemma_new_child_mappings_eq_target(
        self,
        new_subtree: OwnerSubtree<C>,
        pa: Paddr,
        level: PagingLevel,
        prop: PageProperty,
    )
        requires
            self.inv(),
            self.in_barrier_va(),
            level == self.level,
            new_subtree.inv(),
            new_subtree.value().is_frame(),
            new_subtree.value().path == self.continuations[self.level - 1].path().push_tail(
                self.continuations[self.level - 1].idx as int,
            ),
            new_subtree.value().frame().mapped_pa == pa,
            new_subtree.value().frame().prop == prop,
        ensures
            PageTableOwner(new_subtree)@.mappings
                == set![Mapping {
                va_range: self@.cur_slot_range(page_size::<C>(level)),
                pa_range: pa..(pa + page_size::<C>(level)) as usize,
                page_size: page_size::<C>(level),
                property: prop,
            }],
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        self.cur_va_in_subtree_range();
    }

    /// VA interval covered by the locked node at `guard_level`, starting at `prefix`.
    /// Integer endpoints can represent the end of the address space.
    pub open spec fn locked_range(self) -> Range<int> {
        let size = page_size::<C>((self.guard_level + 1) as PagingLevel) as int;
        Range { start: self.prefix as int, end: self.prefix as int + size }
    }

    /// Whether the current VA lies in the guard node's VA interval.
    pub open spec fn in_locked_range(self) -> bool {
        self.locked_range().start <= self.va < self.locked_range().end
    }

    /// Whether the current VA belongs to the range requested when creating the cursor.
    pub open spec fn in_barrier_va(self) -> bool {
        self.barrier_va.start <= self.va < self.barrier_va.end
    }

    /// Whether the current VA has reached or passed the requested range's end.
    pub open spec fn at_or_past_barrier_end(self) -> bool {
        self.va >= self.barrier_va.end
    }

    /// Active cursor addresses select a root entry in the configured index range.
    pub proof fn lemma_in_barrier_va_top_index_bounds(self)
        requires
            self.inv(),
            self.in_barrier_va(),
            !self.popped_too_high,
        ensures
            C::TOP_LEVEL_INDEX_RANGE.start <= pte_index_spec::<C>(self.va, C::NR_LEVELS)
                < C::TOP_LEVEL_INDEX_RANGE.end,
    {
        self.lemma_barrier_va_bounds(self.va);
    }

    pub proof fn lemma_in_barrier_va_level_le_guard_level(self)
        requires
            self.inv(),
            self.in_barrier_va(),
            !self.popped_too_high,
        ensures
            self.level <= self.guard_level,
    {
    }

    /// The structural locked range spans the full guard node.
    pub proof fn lemma_locked_range_span(self)
        requires
            self.inv(),
        ensures
            self.locked_range().start == self.prefix,
            self.locked_range().end == self.prefix + page_size::<C>(
                (self.guard_level + 1) as PagingLevel,
            ),
            self.prefix % page_size::<C>((self.guard_level + 1) as PagingLevel) == 0,
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        lemma_lower_indices_aligned::<C>(self.prefix, (self.guard_level + 1) as PagingLevel);
    }

    pub proof fn lemma_prefix_aligned_to_guard_level(self)
        requires
            self.inv(),
        ensures
            self.prefix as nat % page_size::<C>(self.guard_level) as nat == 0,
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        lemma_lower_indices_aligned::<C>(self.prefix, self.guard_level);
    }

    pub proof fn lemma_in_node_holds_at_top(self, self_va: Vaddr, va: Vaddr, node_size: usize)
        requires
            self.inv(),
            self_va == self.va,
            self.guard_level == C::NR_LEVELS,
            node_size == page_size::<C>((C::NR_LEVELS + 1) as PagingLevel),
            self.locked_range().start <= va < self.locked_range().end,
        ensures
            nat_align_down(self_va as nat, node_size as nat) <= va as nat,
            (va as nat) - nat_align_down(self_va as nat, node_size as nat) < node_size as nat,
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        self.lemma_locked_range_span();
        let body_level = (C::NR_LEVELS + 1) as PagingLevel;
        lemma_page_size_is_pow2_pte_index_bit_offset::<C>(body_level);
        lemma_page_size_next::<C>(self.guard_level);
        lemma_usize_shr_is_div(self_va, nr_page_table_coverage_bits_spec::<C>());
        lemma_fundamental_div_mod(self_va as int, node_size as int);
        lemma_mul_is_commutative(self_va as int / node_size as int, node_size as int);
        lemma_nat_align_down_sound(self_va as nat, node_size as nat);
        assert(nat_align_down(self_va as nat, node_size as nat) == vaddr_leading_part_spec::<C>(
            self_va,
        ));

        lemma_vaddr_leading_part_is_align_down::<C>(self_va);
        lemma_vaddr_leading_part_is_align_down::<C>(self.prefix);
        lemma_lower_indices_aligned::<C>(self.prefix, body_level);
        lemma_usize_shr_is_div(self.prefix, nr_page_table_coverage_bits_spec::<C>());
        lemma_fundamental_div_mod(self.prefix as int, node_size as int);
        assert(nat_align_down(self_va as nat, node_size as nat) == self.prefix);
    }

    /// Guard-level headroom bounds active slot arithmetic without excluding the final top-level slot.
    pub proof fn lemma_va_plus_page_size_no_overflow(self, level: PagingLevel)
        requires
            self.inv(),
            self.in_barrier_va(),
            1 <= level <= self.guard_level,
        ensures
            self.va + page_size::<C>(level) <= usize::MAX,
            self.va + page_size::<C>(level) < page_table_coverage_end_spec::<C>(),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        lemma_leading_bits_properties::<C>();
        lemma_page_size_is_pow2_pte_index_bit_offset::<C>((C::NR_LEVELS + 1) as PagingLevel);
        lemma_page_size_monotone::<C>(level, self.guard_level);
        vstd::arithmetic::power2::lemma2_to64();
        vstd::layout::unsigned_int_max_values();
    }

    pub proof fn lemma_locked_range_page_aligned(self)
        requires
            self.inv(),
        ensures
            self.locked_range().end % (PAGE_SIZE as int) == 0,
            self.locked_range().start % (PAGE_SIZE as int) == 0,
    {
        self.lemma_locked_range_span();
        lemma_page_size_base::<C>();
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        lemma_page_size_divides::<C>(1, (self.guard_level + 1) as PagingLevel);
        lemma_fundamental_div_mod(
            page_size::<C>((self.guard_level + 1) as PagingLevel) as int,
            PAGE_SIZE as int,
        );
        assert(self.locked_range().start % (PAGE_SIZE as int) == 0);
        assert(page_size::<C>((self.guard_level + 1) as PagingLevel) % PAGE_SIZE == 0);
        lemma_add_mod_noop(
            self.prefix as int,
            page_size::<C>((self.guard_level + 1) as PagingLevel) as int,
            PAGE_SIZE as int,
        );
    }

    pub proof fn lemma_cur_subtree_inv(self)
        requires
            self.inv(),
        ensures
            self.cur_subtree().inv(),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        let cont = self.continuations[self.level - 1];
        cont.lemma_inv_children_unroll(cont.idx as int)
    }

    /// Constructs an absent subtree that fits the cursor's current slot.
    pub proof fn tracked_new_absent_subtree(self) -> (tracked res: OwnerSubtree<C>)
        requires
            self.inv(),
        ensures
            res.inv(),
            res.value().is_absent(),
            res.level() == self.continuations[self.level - 1].tree_level + 1,
            res.value().path.len() <= C::NR_LEVELS,
            res.value().parent_level == self.continuations[self.level
                - 1].child().value().parent_level,
            res.value().path == self.continuations[self.level - 1].path().push_tail(
                self.continuations[self.level - 1].idx as int,
            ),
            res == OwnerSubtree::new_val(res.value(), res.level() as nat),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        let cont = self.continuations[self.level - 1];
        self.lemma_inv_continuation(self.level - 1);

        cont.lemma_inv_children_unroll(cont.idx as int);
        cont.lemma_inv_children_rel_unroll(cont.idx as int);

        let tracked entry = EntryOwner::tracked_new_absent(self.cur_entry_owner().path, self.level);

        let tracked subtree = OwnerSubtree::tracked_new_val(entry, cont.tree_level + 1);
        subtree
    }

    /// If the current entry is absent, `!self@.present()`.
    pub proof fn lemma_cur_entry_absent_not_present(self)
        requires
            self.inv(),
            self.in_barrier_va(),
            self.cur_entry_owner().is_absent(),
        ensures
            !self@.present(),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        let cur_va = self.cur_va();

        assert forall|m: Mapping| self.view_mappings().contains(m) implies !(m.va_range.start
            <= cur_va < m.va_range.end) by {
            if m.va_range.start <= cur_va < m.va_range.end {
                self.mapping_covering_cur_va_from_cur_subtree(m);
            }
        };

        let filtered = self@.mappings.filter(
            |m: Mapping| m.va_range.start <= self@.cur_va < m.va_range.end,
        );
        assert(filtered == set![]) by {};
    }

    /// Generalises `lemma_cur_entry_absent_not_present` to any empty subtree.
    pub proof fn lemma_cur_subtree_empty_not_present(self)
        requires
            self.inv(),
            self.in_barrier_va(),
            PageTableOwner(self.cur_subtree()).view_rec(self.cur_subtree().value().path) =~= set![],
        ensures
            !self@.present(),
    {
        let cur_va = self.cur_va();

        assert forall|m: Mapping| self.view_mappings().contains(m) implies !(m.va_range.start
            <= cur_va < m.va_range.end) by {
            if m.va_range.start <= cur_va < m.va_range.end {
                self.mapping_covering_cur_va_from_cur_subtree(m);
            }
        };

        let filtered = self@.mappings.filter(
            |m: Mapping| m.va_range.start <= self@.cur_va < m.va_range.end,
        );
        assert(filtered == set![]) by {};
    }

    pub proof fn lemma_cur_entry_frame_present(self)
        requires
            self.inv(),
            self.in_barrier_va(),
            self.cur_entry_owner().is_frame(),
        ensures
            self@.present(),
            self@.query(
                self.cur_entry_owner().frame().mapped_pa,
                page_size::<C>(self.cur_entry_owner().parent_level),
                self.cur_entry_owner().frame().prop,
            ),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        self.view_preserves_inv();
        let subtree = self.cur_subtree();
        let path = subtree.value().path;
        let frame = self.cur_entry_owner().frame();
        let pt_level = C::NR_LEVELS + 1 - path.len();
        let cont = self.continuations[self.level - 1];

        let m = Mapping {
            va_range: Range {
                start: vaddr_of::<C>(path) as int,
                end: vaddr_of::<C>(path) + page_size::<C>(pt_level as PagingLevel),
            },
            pa_range: Range {
                start: frame.mapped_pa,
                end: (frame.mapped_pa + page_size::<C>(pt_level as PagingLevel)) as Paddr,
            },
            page_size: page_size::<C>(pt_level as PagingLevel),
            property: frame.prop,
        };
        cont.lemma_view_mappings_intro(m, cont.idx as int);
        self.lemma_view_mappings_intro(m, self.level - 1);
        assert(m.va_range.start <= self@.cur_va < m.va_range.end) by {
            self.cur_va_in_subtree_range();
        };

        let filtered = self@.mappings.filter(
            |m2: Mapping| m2.va_range.start <= self@.cur_va < m2.va_range.end,
        );
        lemma_set_contains_len(filtered, m);
        // Non-overlap makes the covering mapping unique, so `choose` returns this frame.
        let queried = self@.query_mapping();
        assert(filtered.contains(queried));
        assert(queried == m);
    }

    /// The entry_own at each continuation level satisfies `metaregion_sound`.
    #[verifier::opaque]
    pub open spec fn path_metaregion_sound(self, regions: MetaRegionOwners) -> bool {
        forall|i: int|
            #![trigger self.continuations[i]]
            self.level - 1 <= i < C::NR_LEVELS ==> self.continuations[i].entry_own.metaregion_sound(
                regions,
            )
    }

    pub open spec fn metaregion_sound(self, regions: MetaRegionOwners) -> bool {
        &&& self.map_full_tree(
            |entry_owner: EntryOwner<C>, path: TreePath<NR_ENTRIES>|
                entry_owner.metaregion_sound(regions),
        )
        &&& self.path_metaregion_sound(regions)
    }

    pub proof fn lemma_metaregion_preserved(
        self,
        other: Self,
        regions0: MetaRegionOwners,
        regions1: MetaRegionOwners,
    )
        requires
            self.inv(),
            self.metaregion_sound(regions0),
            self.level == other.level,
            self.continuations =~= other.continuations,
            OwnerSubtree::implies(
                PageTableOwner::<C>::metaregion_sound_pred(regions0),
                PageTableOwner::<C>::metaregion_sound_pred(regions1),
            ),
        ensures
            other.metaregion_sound(regions1),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        let f = PageTableOwner::metaregion_sound_pred(regions0);
        let g = PageTableOwner::metaregion_sound_pred(regions1);

        assert forall|i: int| #![auto] self.level - 1 <= i < C::NR_LEVELS implies {
            other.continuations[i].map_children(g)
        } by {
            reveal(CursorContinuation::map_children);
            let cont = self.continuations[i];
            assert forall|j: int|
                0 <= j < NR_ENTRIES
                    && #[trigger] cont.children[j] is Some implies cont.children[j].unwrap().subtree_satisfies(
            cont.path().push_tail(j), g) by {
                cont.children[j].unwrap().lemma_subtree_satisfies_implies(
                    cont.path().push_tail(j),
                    f,
                    g,
                );
            };
        };
        assert(other.path_metaregion_sound(regions1)) by {
            reveal(CursorOwner::path_metaregion_sound);
            assert forall|i: int|
                #![trigger other.continuations[i]]
                self.level - 1 <= i
                    < C::NR_LEVELS implies other.continuations[i].entry_own.metaregion_sound(
                regions1,
            ) by {
                let eo = self.continuations[i].entry_own;
                assert(g(eo, self.continuations[i].path()));
            };
        };
    }

    /// Transfers `metaregion_sound` when `slot_owners` is preserved.
    pub proof fn lemma_metaregion_slot_owners_preserved(
        self,
        regions0: MetaRegionOwners,
        regions1: MetaRegionOwners,
    )
        requires
            self.inv(),
            self.metaregion_sound(regions0),
            regions0.slot_owners =~= regions1.slot_owners,
            forall|k: int|
                regions0.slots.contains_key(k) ==> #[trigger] regions1.slots.contains_key(k),
            forall|k: int|
                regions0.slots.contains_key(k) ==> regions0.slots[k]
                    == #[trigger] regions1.slots[k],
            // Who is whose child did not change either.
            regions0.parentage_auth() == regions1.parentage_auth(),
            forall|p: Paddr|
                regions0.parentage@.contains_key(p) == #[trigger] regions1.parentage@.contains_key(
                    p,
                ),
        ensures
            self.metaregion_sound(regions1),
    {
        let f = PageTableOwner::<C>::metaregion_sound_pred(regions0);
        let g = PageTableOwner::<C>::metaregion_sound_pred(regions1);
        assert(OwnerSubtree::implies(f, g)) by {
            assert forall|entry: EntryOwner<C>, path: TreePath<NR_ENTRIES>|
                entry.inv() && f(entry, path) implies #[trigger] g(entry, path) by {
                entry.metaregion_sound_slot_owners_only(regions0, regions1);
            };
        };
        self.lemma_metaregion_preserved(self, regions0, regions1);
    }

    pub proof fn lemma_metaregion_slot_owners_rc_increment(
        self,
        regions0: MetaRegionOwners,
        regions1: MetaRegionOwners,
        idx: int,
    )
        requires
            self.inv(),
            self.metaregion_sound(regions0),
            regions0.inv(),
            regions1.slots == regions0.slots,
            regions1.parentage == regions0.parentage,
            regions1.slot_owners.dom() == regions0.slot_owners.dom(),
            regions1.ref_count(idx) == regions0.ref_count(idx) + 1,
            regions1.slot_owners[idx].ref_count_perm.id()
                == regions0.slot_owners[idx].ref_count_perm.id(),
            regions1.slot_owners[idx].metadata_perm.id()
                == regions0.slot_owners[idx].metadata_perm.id(),
            regions1.slot_owners[idx].metadata_perm() == regions0.slot_owners[idx].metadata_perm(),
            regions1.slot_owners[idx].metadata_perm.frac() + 1
                == regions0.slot_owners[idx].metadata_perm.frac(),
            regions1.slot_owners[idx].in_list_perm == regions0.slot_owners[idx].in_list_perm,
            regions1.slot_owners[idx].paths_in_pt == regions0.slot_owners[idx].paths_in_pt,
            regions1.slot_owners[idx].slot_vaddr == regions0.slot_owners[idx].slot_vaddr,
            regions1.slot_owners[idx].usage == regions0.slot_owners[idx].usage,
            regions1.ref_count(idx) != REF_COUNT_UNUSED,
            // Bumped rc stays in the SHARED range (needed for the node branch).
            regions1.ref_count(idx) <= REF_COUNT_MAX,
            regions1.inv(),
            forall|i: int|
                #![trigger regions1.slot_owners[i]]
                i != idx && regions0.slot_owners.contains_key(i) ==> regions1.slot_owners[i]
                    == regions0.slot_owners[i],
        ensures
            self.metaregion_sound(regions1),
    {
        let f = PageTableOwner::<C>::metaregion_sound_pred(regions0);
        let g = PageTableOwner::<C>::metaregion_sound_pred(regions1);
        assert(OwnerSubtree::implies(f, g)) by {
            assert forall|entry: EntryOwner<C>, path: TreePath<NR_ENTRIES>|
                entry.inv() && f(entry, path) implies #[trigger] g(entry, path) by {
                if entry.is_frame() && !entry.frame_is_tracked() {
                    entry.lemma_untracked_frame_metaregion_sound(regions1);
                } else if entry.is_frame() {
                    let pa = entry.frame().mapped_pa;
                    C::lemma_perm_well_formed_with_region_preserved(
                        pa,
                        Tracked(entry.frame_permission()),
                        regions0,
                        regions1,
                    );
                }
            };
        };
        self.lemma_metaregion_preserved(self, regions0, regions1);
    }

    /// The continuation entry at `i` satisfies `metaregion_sound`.
    pub proof fn lemma_cont_entry_metaregion_at(self, regions: MetaRegionOwners, i: int)
        requires
            self.inv(),
            self.metaregion_sound(regions),
            self.level - 1 <= i < C::NR_LEVELS,
        ensures
            self.continuations[i].entry_own.metaregion_sound(regions),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        reveal(CursorOwner::path_metaregion_sound);
    }

    pub open spec fn new(
        owner_subtree: OwnerSubtree<C>,
        barrier_va: Range<Vaddr>,
        guard: PageTableGuard<'rcu, C>,
    ) -> Self {
        let va = barrier_va.start;
        let idx = pte_index_spec::<C>(va, C::NR_LEVELS);
        Self {
            level: C::NR_LEVELS,
            continuations: Map::empty().insert(
                C::NR_LEVELS - 1,
                CursorContinuation::new(owner_subtree, idx, guard),
            ),
            held_bundles: Map::empty(),
            va,
            barrier_va,
            guard_level: C::NR_LEVELS,
            prefix: nat_align_down(
                va as nat,
                page_size::<C>((C::NR_LEVELS + 1) as PagingLevel) as nat,
            ) as Vaddr,
            popped_too_high: false,
        }
    }

    pub proof fn tracked_new(
        tracked owner_subtree: OwnerSubtree<C>,
        barrier_va: Range<Vaddr>,
        guard: PageTableGuard<'rcu, C>,
    ) -> tracked Self
        returns
            Self::new(owner_subtree, barrier_va, guard),
    {
        let ghost va = barrier_va.start;
        let ghost idx = pte_index_spec::<C>(va, C::NR_LEVELS);
        let tracked continuation = CursorContinuation::tracked_new(owner_subtree, idx, guard);
        let tracked mut continuations = Map::tracked_empty();
        continuations.tracked_insert(C::NR_LEVELS - 1, continuation);
        let tracked held_bundles = Map::tracked_empty();
        Self {
            level: C::NR_LEVELS,
            continuations,
            held_bundles,
            va,
            barrier_va,
            guard_level: C::NR_LEVELS,
            prefix: nat_align_down(
                va as nat,
                page_size::<C>((C::NR_LEVELS + 1) as PagingLevel) as nat,
            ) as Vaddr,
            popped_too_high: false,
        }
    }

    pub broadcast group group_lemmas {
        CursorOwner::lemma_view_mappings_contains,
        CursorOwner::lemma_view_mappings_intro,
    }
}

pub ghost struct CursorView<C: PageTableConfig> {
    pub cur_va: Vaddr,
    pub mappings: Set<Mapping>,
    pub phantom: PhantomData<C>,
}

impl<'rcu, C: PageTableConfig> View for CursorOwner<'rcu, C> {
    type V = CursorView<C>;

    open spec fn view(&self) -> Self::V {
        CursorView { cur_va: self.cur_va(), mappings: self.view_mappings(), phantom: PhantomData }
    }
}

impl<C: PageTableConfig> Inv for CursorView<C> {
    open spec fn inv(self) -> bool {
        &&& mappings_well_formed(
            self.mappings,
        )
        // Config-aware VA range: user page tables live in `[0, 2^47)`,
        // kernel page tables in `[0xffff_8000_…, usize::MAX]`, etc.
        // Managed bounds account for the configured upper bits and top-level index range,
        // so `Mapping::inv` can stay config-agnostic.
        &&& forall|m: Mapping|
            #![auto]
            self.mappings.contains(m) ==> {
                &&& page_table_managed_start_spec::<C>() <= m.va_range.start
                &&& m.va_range.end <= page_table_managed_end_spec::<C>()
            }
        &&& self.non_overlapping()
    }
}

impl<C: PageTableConfig> CursorView<C> {
    /// Mappings in the view are non-overlapping. This is a consequence of the
    /// page table tree structure: distinct paths map to disjoint VA ranges.
    pub open spec fn non_overlapping(self) -> bool {
        mappings_disjoint_vaddrs(self.mappings)
    }
}

/// Every mapping in a cursor's view has its VA range within the page
/// table's managed range.
pub proof fn lemma_view_in_vaddr_range<'rcu, C: PageTableConfig>(owner: &CursorOwner<'rcu, C>)
    requires
        owner.inv(),
    ensures
        forall|m: Mapping|
            #![auto]
            owner.view_mappings().contains(m) ==> {
                &&& page_table_managed_start_spec::<C>() <= m.va_range.start
                &&& m.va_range.end <= page_table_managed_end_spec::<C>()
            },
{
    C::lemma_paging_consts_properties();
    C::lemma_page_table_config_constant_properties();

    lemma_page_table_managed_bounds::<C>();
    let end = C::TOP_LEVEL_INDEX_RANGE.end as int;

    assert forall|m: Mapping| #[trigger] owner.view_mappings().contains(m) implies {
        &&& page_table_managed_start_spec::<C>() <= m.va_range.start
        &&& m.va_range.end <= page_table_managed_end_spec::<C>()
    } by {
        let i = choose|i: int|
            owner.level - 1 <= i < C::NR_LEVELS && (
            #[trigger] owner.continuations[i]).view_mappings().contains(m);
        let cont = owner.continuations[i];
        let j = choose|j: int|
            0 <= j < cont.children.len() && #[trigger] cont.children[j] is Some && PageTableOwner(
                cont.children[j].unwrap(),
            ).view_rec(cont.path().push_tail(j)).contains(m);
        let child = PageTableOwner(cont.children[j].unwrap());
        let p = cont.path().push_tail(j);
        let pidx = p[0] as int;
        child.lemma_view_rec_top_index_va_bound(p, m, end);
        lemma_mul_inequality(
            C::TOP_LEVEL_INDEX_RANGE.start as int,
            pidx,
            page_size::<C>(C::NR_LEVELS) as int,
        );
    }
}

/// Every mapping in a user cursor lies in `[0, 2^47)`, specializing the
/// generic cursor bound with the user configuration's address range.
pub proof fn lemma_view_in_vaddr_range_user<'rcu>(owner: &CursorOwner<'rcu, UserPtConfig>)
    requires
        owner.inv(),
    ensures
        forall|m: Mapping|
            #![auto]
            owner.view_mappings().contains(m) ==> {
                &&& 0 <= m.va_range.start
                &&& m.va_range.end <= page_table_managed_end_spec::<UserPtConfig>()
            },
{
    lemma_view_in_vaddr_range(owner);
    lemma_vaddr_range_spec_user();
}

impl<'rcu, C: PageTableConfig> InvView for CursorOwner<'rcu, C> {
    proof fn view_preserves_inv(self) {
        self.view_non_overlapping();
        self.lemma_view_mapping_inv();
        lemma_view_in_vaddr_range::<C>(&self);
    }
}

impl<'rcu, C: PageTableConfig> CursorOwner<'rcu, C> {
    /// The cursor's view has non-overlapping mappings.
    pub proof fn view_non_overlapping(self)
        requires
            self.inv(),
        ensures
            self@.non_overlapping(),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        self.as_page_table_owner_view_non_overlapping();
    }
}

impl<'rcu, C: PageTableConfig> Inv for Cursor<'rcu, C> {
    open spec fn inv(self) -> bool {
        // `level <= guard_level + 1` (not `<= guard_level`) admits the
        // transient "popped one above the guard" state: `pop_level` at
        // `level == guard_level` legitimately yields `level == guard_level
        // + 1` (real Rust does not panic there — the guard-node lock slot
        // is still `Some`). The next `pop_level` on such a cursor reads a
        // `None` path slot (`level > guard_level`, by `wf`) and diverges,
        // so the state never propagates further.
        &&& 1 <= self.level <= self.guard_level + 1
        &&& self.guard_level <= C::NR_LEVELS
        &&& self.va >= self.barrier_va.start
        &&& self.va % PAGE_SIZE == 0
        &&& self.barrier_va.start < self.barrier_va.end
        &&& self.barrier_va.start % PAGE_SIZE == 0
        &&& self.barrier_va.end % PAGE_SIZE == 0
        &&& is_valid_range_spec::<C>(self.barrier_va)
        &&& self.barrier_va.end + page_size::<C>(self.guard_level)
            <= page_table_coverage_end_spec::<C>()
        &&& self.barrier_va.end - self.barrier_va.start <= page_size::<C>(
            (self.guard_level + 1) as PagingLevel,
        )
    }
}

impl<'rcu, C: PageTableConfig> OwnerOf for Cursor<'rcu, C> {
    type Owner = CursorOwner<'rcu, C>;

    open spec fn wf(self, owner: Self::Owner) -> bool {
        &&& owner.va == self.va
        &&& owner.barrier_va == self.barrier_va
        &&& self.level == owner.level
        &&& owner.guard_level == self.guard_level
        &&& owner.locked_range().start <= self.barrier_va.start
        &&& self.barrier_va.end
            <= owner.locked_range().end
        // `path` holds lock guards only for levels in `[self.level,
        // self.guard_level]` (see the `Cursor.path` doc comment and
        // `locking.rs`: `lock_range` only locks the subtree rooted at
        // `guard_level`). The ghost `continuations` chain still extends above
        // `guard_level` up to the root, but those ancestor nodes are NOT
        // locked, so their `path` slots are `None` and are not tied to a
        // continuation guard.
        &&& self.level <= 4 <= C::NR_LEVELS ==> {
            &&& 4 <= self.guard_level ==> {
                &&& self.path[3] is Some
                &&& owner.continuations.contains_key(3)
                &&& owner.continuations[3].guard == self.path[3]->0
            }
            &&& 4 > self.guard_level ==> self.path[3] is None
        }
        &&& self.level <= 3 <= C::NR_LEVELS ==> {
            &&& 3 <= self.guard_level ==> {
                &&& self.path[2] is Some
                &&& owner.continuations.contains_key(2)
                &&& owner.continuations[2].guard == self.path[2]->0
            }
            &&& 3 > self.guard_level ==> self.path[2] is None
        }
        &&& self.level <= 2 <= C::NR_LEVELS ==> {
            &&& 2 <= self.guard_level ==> {
                &&& self.path[1] is Some
                &&& owner.continuations.contains_key(1)
                &&& owner.continuations[1].guard == self.path[1]->0
            }
            &&& 2 > self.guard_level ==> self.path[1] is None
        }
        &&& self.level == 1 <= C::NR_LEVELS ==> {
            // `1 <= self.guard_level` always holds (`inv` gives
            // `guard_level >= 1`), so this clause is equivalent to the
            // original level-1 case; the `None` branch is vacuous.
            &&& 1 <= self.guard_level ==> {
                &&& self.path[0] is Some
                &&& owner.continuations.contains_key(0)
                &&& owner.continuations[0].guard == self.path[0]->0
            }
            &&& 1 > self.guard_level ==> self.path[0] is None
        }
    }
}

} // verus!
verus! {

// ---------------------------------------------------------------------------
// The held-tree predicates. These say what a thread's held bundles amount to,
// over the owner tree they belong to.
// ---------------------------------------------------------------------------
/// Spec-level ceiling division: `ceil(x / d)` for non-negative `x` and positive `d`.
pub open spec fn ceil_div(x: int, d: int) -> int
    recommends
        d > 0,
        x >= 0,
{
    (x + d - 1) / d
}

/// The node's lock bundle is in `bundles`, agrees with the node ([`NodeOwner::holds`]),
/// and counts the node's children ([`NodeOwner::count_consistent`]):
/// whoever holds `bundles` has locked the node.
pub open spec fn node_bundle_ok<C: PageTableConfig>(
    node: NodeOwner<C>,
    bundles: Map<usize, PtBundle>,
) -> bool {
    &&& bundles.contains_key(node.slot_vaddr())
    &&& node.holds(bundles[node.slot_vaddr()])
    &&& node.count_consistent(bundles[node.slot_vaddr()])
    &&& tickets_match(bundles[node.slot_vaddr()])
    &&& tickets_complete(bundles[node.slot_vaddr()])
}

/// The owner has the child at slot `i`, it is a page table node, and this thread holds its bundle.
pub open spec fn child_node_held<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    bundles: Map<usize, PtBundle>,
    i: int,
) -> bool {
    &&& t.has_child(i)
    &&& t.child(i).value().is_node()
    &&& node_bundle_ok(t.child(i).value().node(), bundles)
}

/// In a given subtree, all nodes held by the the current thread have valid edges to their
/// parents and are governed by the same authority.
pub open spec fn held_nodes_wf_rec<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    bundles: Map<usize, PtBundle>,
    depth: nat,
) -> bool
    decreases depth,
{
    &&& node_bundle_ok(t.value().node(), bundles)
    &&& depth > 0 ==> forall|i: int|
        #![trigger t.has_child(i)]
        0 <= i < NR_ENTRIES && child_node_held(t, bundles, i) ==> {
            &&& bundles[t.value().node().slot_vaddr()].has_edge(i)
            &&& bundles[t.child(i).value().node().slot_vaddr()].auth()
                == bundles[t.value().node().slot_vaddr()].auth()
            &&& held_nodes_wf_rec(t.child(i), bundles, (depth - 1) as nat)
        }
}

/// [`held_nodes_wf_rec`] over a node subtree.
pub open spec fn held_nodes_wf<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    bundles: Map<usize, PtBundle>,
) -> bool {
    held_nodes_wf_rec(t, bundles, t.value().node().level() as nat)
}

/// Within a subtree, the current thread holds all nodes within a virtual address range.
pub open spec fn held_complete_in_range<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    bundles: Map<usize, PtBundle>,
    node_va: int,
    va_start: int,
    va_end: int,
    depth: nat,
) -> bool
    decreases depth,
{
    depth > 0 && t.value().is_node() && t.value().node().level() > 1 ==> {
        let ps = page_size::<C>(t.value().node().level()) as int;
        forall|i: int|
            #![trigger t.child(i)]
            0 <= i < NR_ENTRIES && (va_start - node_va) / ps <= i < ceil_div(va_end - node_va, ps)
                ==> {
                let cva = node_va + i * ps;
                &&& (bundles[t.value().node().slot_vaddr()].value().child_key(i) is Some
                    <==> child_node_held(t, bundles, i))
                &&& child_node_held(t, bundles, i) ==> held_complete_in_range::<C>(
                    t.child(i),
                    bundles,
                    cva,
                    if va_start < cva {
                        cva
                    } else {
                        va_start
                    },
                    if va_end < cva + ps {
                        va_end
                    } else {
                        cva + ps
                    },
                    (depth - 1) as nat,
                )
            }
    }
}

/// If the root is locked, the owner tree plus the bundles this thread holds form a
/// well-formed held tree, complete over the range.
pub open spec fn dfs_held_wf<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    bundles: Map<usize, PtBundle>,
    node_va: Vaddr,
    va_range: Range<Vaddr>,
) -> bool {
    node_bundle_ok(t.value().node(), bundles) ==> {
        &&& held_nodes_wf(t, bundles)
        &&& held_complete_in_range::<C>(
            t,
            bundles,
            node_va as int,
            va_range.start as int,
            va_range.end as int,
            t.value().node().level() as nat,
        )
    }
}

// ---------------------------------------------------------------------------
// Framing the held-tree property.
//
// Every cursor operation that mutates `bundles` has to put `held_nodes_wf` back
// together afterwards. Most of them do not touch the subtree at all -- they
// lock a sibling, or rewrite a bundle for a node that is nowhere under `t` --
// and for those the property should come back for free.
// ---------------------------------------------------------------------------
/// Two bundle maps hold the same thing at one address: either neither has it, or
/// both do and the bundles are equal.
pub open spec fn bundle_agrees_at(
    addr: usize,
    cells0: Map<usize, PtBundle>,
    cells1: Map<usize, PtBundle>,
) -> bool {
    &&& cells0.contains_key(addr) <==> cells1.contains_key(addr)
    &&& cells0.contains_key(addr) ==> cells0[addr] == cells1[addr]
}

/// A weaker equivalence relation over bundles: they agree on the bundle's edges and parentage
/// authority, and on whether it is held.
pub open spec fn bundle_equiv_at<C: PageTableConfig>(
    node: NodeOwner<C>,
    cells0: Map<usize, PtBundle>,
    cells1: Map<usize, PtBundle>,
) -> bool {
    let a = node.slot_vaddr();
    &&& node_bundle_ok(node, cells1) ==> node_bundle_ok(node, cells0)
    &&& cells0.contains_key(a) && cells1.contains_key(a) ==> {
        &&& forall|i: int| #[trigger] cells1[a].has_edge(i) == cells0[a].has_edge(i)
        &&& cells1[a].auth() == cells0[a].auth()
    }
}

/// The addresses [`held_nodes_wf_rec`] reads out of `bundles`, from `t` down to
/// `depth`, hold the same bundle in both maps.
pub open spec fn bundles_agree_below<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    cells0: Map<usize, PtBundle>,
    cells1: Map<usize, PtBundle>,
    depth: nat,
) -> bool
    decreases depth,
{
    let addr = t.value().node().slot_vaddr();
    &&& bundle_agrees_at(addr, cells0, cells1)
    &&& depth > 0 ==> forall|i: int|
        #![trigger t.has_child(i)]
        0 <= i < NR_ENTRIES && t.has_child(i) && t.child(i).value().is_node()
            ==> bundles_agree_below(t.child(i), cells0, cells1, (depth - 1) as nat)
}

/// [`bundles_agree_below`] composes, which lets a caller whose operation touches multiple
/// bundles discharge them one at a time.
pub proof fn lemma_bundles_agree_below_trans<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    cells0: Map<usize, PtBundle>,
    cells1: Map<usize, PtBundle>,
    cells2: Map<usize, PtBundle>,
    depth: nat,
)
    requires
        bundles_agree_below(t, cells0, cells1, depth),
        bundles_agree_below(t, cells1, cells2, depth),
    ensures
        bundles_agree_below(t, cells0, cells2, depth),
    decreases depth,
{
    if depth > 0 {
        assert forall|i: int|
            #![trigger t.has_child(i)]
            0 <= i < NR_ENTRIES && t.has_child(i) && t.child(
                i,
            ).value().is_node() implies bundles_agree_below(
            t.child(i),
            cells0,
            cells2,
            (depth - 1) as nat,
        ) by {
            lemma_bundles_agree_below_trans(t.child(i), cells0, cells1, cells2, (depth - 1) as nat);
        }
    }
}

/// **Frame lemma 1: independence.** A change to `bundles` that leaves every address under
/// `t` alone cannot disturb the held-tree property.
pub proof fn lemma_held_nodes_wf_rec_frame<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    cells0: Map<usize, PtBundle>,
    cells1: Map<usize, PtBundle>,
    depth: nat,
)
    requires
        held_nodes_wf_rec(t, cells0, depth),
        bundles_agree_below(t, cells0, cells1, depth),
    ensures
        held_nodes_wf_rec(t, cells1, depth),
    decreases depth,
{
    let addr = t.value().node().slot_vaddr();
    assert(node_bundle_ok(t.value().node(), cells1));
    if depth > 0 {
        assert forall|i: int| 0 <= i < NR_ENTRIES && child_node_held(t, cells1, i) implies {
            &&& cells1[addr].has_edge(i)
            &&& cells1[t.child(i).value().node().slot_vaddr()].auth() == cells1[addr].auth()
            &&& held_nodes_wf_rec(t.child(i), cells1, (depth - 1) as nat)
        } by {
            assert(t.has_child(i));
            assert(bundles_agree_below(t.child(i), cells0, cells1, (depth - 1) as nat));
            assert(child_node_held(t, cells0, i));
            lemma_held_nodes_wf_rec_frame(t.child(i), cells0, cells1, (depth - 1) as nat);
        }
    }
}

/// `(t0, cells0)` and `(t1, cells1)` agree on everything [`held_nodes_wf_rec`] reads
/// of them, down to `depth`.
pub open spec fn held_nodes_agree<C: PageTableConfig>(
    t0: OwnerSubtree<C>,
    cells0: Map<usize, PtBundle>,
    t1: OwnerSubtree<C>,
    cells1: Map<usize, PtBundle>,
    depth: nat,
) -> bool
    decreases depth,
{
    let a = t0.value().node().slot_vaddr();
    &&& t1.value().node().slot_vaddr() == a
    &&& node_bundle_ok(t1.value().node(), cells1) ==> node_bundle_ok(t0.value().node(), cells0)
    &&& cells0.contains_key(a) && cells1.contains_key(a) ==> {
        &&& forall|i: int| #[trigger] cells1[a].has_edge(i) == cells0[a].has_edge(i)
        &&& cells1[a].auth() == cells0[a].auth()
    }
    &&& depth > 0 ==> forall|i: int|
        #![trigger t0.has_child(i)]
        0 <= i < NR_ENTRIES ==> {
            &&& t1.has_child(i) == t0.has_child(i)
            &&& t0.has_child(i) ==> {
                &&& t1.child(i).value().is_node() == t0.child(i).value().is_node()
                &&& t0.child(i).value().is_node() ==> {
                    &&& node_bundle_ok(t1.child(i).value().node(), cells1) ==> node_bundle_ok(
                        t0.child(i).value().node(),
                        cells0,
                    )
                    &&& child_node_held(t0, cells0, i) ==> held_nodes_agree(
                        t0.child(i),
                        cells0,
                        t1.child(i),
                        cells1,
                        (depth - 1) as nat,
                    )
                }
            }
        }
}

/// **Frame lemma 2: congruence.** Rewriting nodes and their bundles together
/// preserves `held_nodes_wf`, so long as the rewrite leaves every node
/// address, every parent's edges and authority, and the node/non-node shape
/// of every child alone. Stonger but more expensive than frame lemma 1.
pub proof fn lemma_held_nodes_wf_rec_congruent<C: PageTableConfig>(
    t0: OwnerSubtree<C>,
    cells0: Map<usize, PtBundle>,
    t1: OwnerSubtree<C>,
    cells1: Map<usize, PtBundle>,
    depth: nat,
)
    requires
        held_nodes_wf_rec(t0, cells0, depth),
        node_bundle_ok(t1.value().node(), cells1),
        held_nodes_agree(t0, cells0, t1, cells1, depth),
    ensures
        held_nodes_wf_rec(t1, cells1, depth),
    decreases depth,
{
    let a = t0.value().node().slot_vaddr();
    if depth > 0 {
        assert forall|i: int| 0 <= i < NR_ENTRIES && child_node_held(t1, cells1, i) implies {
            &&& cells1[t1.value().node().slot_vaddr()].has_edge(i)
            &&& cells1[t1.child(i).value().node().slot_vaddr()].auth() == cells1[a].auth()
            &&& held_nodes_wf_rec(t1.child(i), cells1, (depth - 1) as nat)
        } by {
            assert(t0.has_child(i));
            assert(t0.child(i).value().is_node());
            assert(held_nodes_agree(t0.child(i), cells0, t1.child(i), cells1, (depth - 1) as nat));
            assert(child_node_held(t0, cells0, i));
            assert(node_bundle_ok(t1.child(i).value().node(), cells1));
            lemma_held_nodes_wf_rec_congruent(
                t0.child(i),
                cells0,
                t1.child(i),
                cells1,
                (depth - 1) as nat,
            );
        }
    }
}

/// A change that only moves `bundles` is the `t0 == t1` case of [`held_nodes_agree`].
pub proof fn lemma_bundles_agree_below_agrees<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    cells0: Map<usize, PtBundle>,
    cells1: Map<usize, PtBundle>,
    depth: nat,
)
    requires
        bundles_agree_below(t, cells0, cells1, depth),
    ensures
        held_nodes_agree(t, cells0, t, cells1, depth),
    decreases depth,
{
    if depth > 0 {
        assert forall|i: int| #![trigger t.has_child(i)] 0 <= i < NR_ENTRIES implies {
            &&& t.has_child(i) == t.has_child(i)
            &&& t.has_child(i) ==> {
                &&& t.child(i).value().is_node() == t.child(i).value().is_node()
                &&& t.child(i).value().is_node() ==> {
                    &&& node_bundle_ok(t.child(i).value().node(), cells1) ==> node_bundle_ok(
                        t.child(i).value().node(),
                        cells0,
                    )
                    &&& child_node_held(t, cells0, i) ==> held_nodes_agree(
                        t.child(i),
                        cells0,
                        t.child(i),
                        cells1,
                        (depth - 1) as nat,
                    )
                }
            }
        } by {
            if t.has_child(i) && t.child(i).value().is_node() {
                lemma_bundles_agree_below_agrees(t.child(i), cells0, cells1, (depth - 1) as nat);
            }
        }
    }
}

/// Putting agreeing children back into the same continuation yields agreeing trees.
pub proof fn lemma_restore_agrees<'rcu, C: PageTableConfig>(
    cont: CursorContinuation<'rcu, C>,
    c0: CursorContinuation<'rcu, C>,
    c1: CursorContinuation<'rcu, C>,
    cells0: Map<usize, PtBundle>,
    cells1: Map<usize, PtBundle>,
    depth: nat,
)
    requires
        cont.idx < NR_ENTRIES,
        cont.children.len() == NR_ENTRIES,
        bundle_equiv_at(cont.entry_own.node(), cells0, cells1),
        c1.entry_own.is_node() == c0.entry_own.is_node(),
        held_nodes_agree(c0.as_subtree(), cells0, c1.as_subtree(), cells1, depth),
        forall|i: int|
            #![trigger cont.children[i]]
            0 <= i < NR_ENTRIES && i != cont.idx && cont.children[i] is Some
                && cont.children[i]->0.value().is_node() ==> held_nodes_agree(
                cont.children[i]->0,
                cells0,
                cont.children[i]->0,
                cells1,
                depth,
            ),
    ensures
        held_nodes_agree(
            cont.restore(c0).0.as_subtree(),
            cells0,
            cont.restore(c1).0.as_subtree(),
            cells1,
            depth + 1,
        ),
{
    let t0 = cont.restore(c0).0.as_subtree();
    let t1 = cont.restore(c1).0.as_subtree();
    assert(t0.value() == cont.entry_own);
    assert(t1.value() == cont.entry_own);
    assert forall|i: int| #![trigger t0.has_child(i)] 0 <= i < NR_ENTRIES implies {
        &&& t1.has_child(i) == t0.has_child(i)
        &&& t0.has_child(i) ==> {
            &&& t1.child(i).value().is_node() == t0.child(i).value().is_node()
            &&& t0.child(i).value().is_node() ==> {
                &&& node_bundle_ok(t1.child(i).value().node(), cells1) ==> node_bundle_ok(
                    t0.child(i).value().node(),
                    cells0,
                )
                &&& child_node_held(t0, cells0, i) ==> held_nodes_agree(
                    t0.child(i),
                    cells0,
                    t1.child(i),
                    cells1,
                    depth,
                )
            }
        }
    } by {
        if i == cont.idx as int {
            assert(t0.child(i) == c0.as_subtree());
            assert(t1.child(i) == c1.as_subtree());
        } else {
            assert(t0.child(i) == t1.child(i));
            assert(t0.has_child(i) == (cont.children[i] is Some));
        }
    }
}

/// [`CursorOwner::restore_to_level`] carries the root frame's entry owner
/// straight through, at every level: `restore` only rewrites `children`.
pub proof fn lemma_restore_to_level_root<'rcu, C: PageTableConfig>(
    o: CursorOwner<'rcu, C>,
    level: PagingLevel,
)
    requires
        1 <= o.level <= level,
    ensures
        o.restore_to_level(level).entry_own == o.continuations[level - 1].entry_own,
{
    if level <= o.level {
        assert(level == o.level);
    }
}

pub open spec fn frames_agree_above<'rcu, C: PageTableConfig>(
    o: CursorOwner<'rcu, C>,
    cells0: Map<usize, PtBundle>,
    cells1: Map<usize, PtBundle>,
    level: PagingLevel,
    depth: nat,
) -> bool
    decreases level,
{
    level > o.level ==> {
        let cont = o.continuations[level - 1];
        let d = (depth + level - 1 - o.level) as nat;
        &&& cont.idx < NR_ENTRIES
        &&& cont.children.len() == NR_ENTRIES
        &&& bundle_equiv_at(cont.entry_own.node(), cells0, cells1)
        &&& forall|i: int|
            #![trigger cont.children[i]]
            0 <= i < NR_ENTRIES && i != cont.idx && cont.children[i] is Some
                && cont.children[i]->0.value().is_node() ==> held_nodes_agree(
                cont.children[i]->0,
                cells0,
                cont.children[i]->0,
                cells1,
                d,
            )
        &&& frames_agree_above(o, cells0, cells1, (level - 1) as PagingLevel, depth)
    }
}

/// **Frame lemma 3: reassembly congruence.** Agreement at the frame the
/// cursor is standing on propagates up to the reassembled tree at any level
/// above it.
pub proof fn lemma_restore_to_level_agrees<'rcu, C: PageTableConfig>(
    o0: CursorOwner<'rcu, C>,
    o1: CursorOwner<'rcu, C>,
    level: PagingLevel,
    depth: nat,
)
    requires
        o0.level == o1.level,
        1 <= o0.level <= level,
        forall|i: int|
            o0.level <= i < level ==> #[trigger] o1.continuations[i] == o0.continuations[i],
        o1.continuations[o0.level - 1].entry_own.is_node() == o0.continuations[o0.level
            - 1].entry_own.is_node(),
        held_nodes_agree(
            o0.continuations[o0.level - 1].as_subtree(),
            o0.held_bundles,
            o1.continuations[o0.level - 1].as_subtree(),
            o1.held_bundles,
            depth,
        ),
        frames_agree_above(o0, o0.held_bundles, o1.held_bundles, level, depth),
    ensures
        held_nodes_agree(
            o0.restore_to_level(level).as_subtree(),
            o0.held_bundles,
            o1.restore_to_level(level).as_subtree(),
            o1.held_bundles,
            (depth + level - o0.level) as nat,
        ),
    decreases level,
{
    if level <= o0.level {
        assert(level == o0.level);
    } else {
        let lower = (level - 1) as PagingLevel;
        lemma_restore_to_level_agrees(o0, o1, lower, depth);
        let cont = o0.continuations[level - 1];
        assert(o1.continuations[level - 1] == cont);

        lemma_restore_to_level_root(o0, lower);
        lemma_restore_to_level_root(o1, lower);
        if lower > o0.level {
            assert(o1.continuations[lower - 1] == o0.continuations[lower - 1]);
        }
        lemma_restore_agrees(
            cont,
            o0.restore_to_level(lower),
            o1.restore_to_level(lower),
            o0.held_bundles,
            o1.held_bundles,
            (depth + lower - o0.level) as nat,
        );
    }
}

// ---------------------------------------------------------------------------
// Grafting: hanging a freshly held node on a new edge.
//
// Splitting a huge page, allocating a node into an absent slot, and replacing
// an entry *extend* the held tree, so the new tree disagrees with the old.
// So the composition goes the other way round here. Instead of
// pushing agreement up the reassembly and applying frame lemma 2 at the guard
// level, the graft lemma establishes `held_nodes_wf_rec` at the bottom frame
// directly, and `lemma_restore_to_level_preserves` carries *that* up, which it
// can do because every frame above the bottom one is untouched.
// ---------------------------------------------------------------------------
/// **The grafting lemma.** Hanging a freshly held page table node on a new
/// edge of a node of the held tree keeps the held tree well formed.
pub proof fn lemma_graft_preserves_held_nodes_wf_rec<C: PageTableConfig>(
    t0: OwnerSubtree<C>,
    cells0: Map<usize, PtBundle>,
    t1: OwnerSubtree<C>,
    cells1: Map<usize, PtBundle>,
    i: int,
    depth: nat,
)
    requires
        held_nodes_wf_rec(t0, cells0, depth),
        depth > 0,
        0 <= i < NR_ENTRIES,
        // The root: the same node, re-held after the write.
        t1.value().node().slot_vaddr() == t0.value().node().slot_vaddr(),
        node_bundle_ok(t1.value().node(), cells1),
        // The root's bundle: slot `i` gained an edge, nothing else moved.
        cells1[t0.value().node().slot_vaddr()].has_edge(i),
        forall|j: int|
            #![trigger cells1[t0.value().node().slot_vaddr()].has_edge(j)]
            j != i ==> cells1[t0.value().node().slot_vaddr()].has_edge(j)
                == cells0[t0.value().node().slot_vaddr()].has_edge(j),
        cells1[t0.value().node().slot_vaddr()].auth()
            == cells0[t0.value().node().slot_vaddr()].auth(),
        // Slot `i`: the grafted node, held, under the root's authority.
        t1.has_child(i),
        t1.child(i).value().is_node(),
        node_bundle_ok(t1.child(i).value().node(), cells1),
        cells1[t1.child(i).value().node().slot_vaddr()].auth()
            == cells1[t0.value().node().slot_vaddr()].auth(),
        held_nodes_wf_rec(t1.child(i), cells1, (depth - 1) as nat),
        // Every other slot: untouched, and `bundles` agrees over it.
        forall|j: int|
            #![trigger t1.has_child(j)]
            0 <= j < NR_ENTRIES && j != i ==> {
                &&& t1.has_child(j) == t0.has_child(j)
                &&& t0.has_child(j) ==> t1.child(j) == t0.child(j)
                &&& t0.has_child(j) && t0.child(j).value().is_node() ==> bundles_agree_below(
                    t0.child(j),
                    cells0,
                    cells1,
                    (depth - 1) as nat,
                )
            },
    ensures
        held_nodes_wf_rec(t1, cells1, depth),
{
    let a = t0.value().node().slot_vaddr();
    assert forall|j: int| 0 <= j < NR_ENTRIES && child_node_held(t1, cells1, j) implies {
        &&& cells1[t1.value().node().slot_vaddr()].has_edge(j)
        &&& cells1[t1.child(j).value().node().slot_vaddr()].auth() == cells1[a].auth()
        &&& held_nodes_wf_rec(t1.child(j), cells1, (depth - 1) as nat)
    } by {
        if j != i {
            // The slot is untouched, so its bundle is the one it had, and what
            // the holder has on the new side it had on the old side too.
            assert(t1.has_child(j));
            assert(t1.child(j) == t0.child(j));
            assert(bundle_agrees_at(t0.child(j).value().node().slot_vaddr(), cells0, cells1));
            assert(child_node_held(t0, cells0, j));
            lemma_held_nodes_wf_rec_frame(t0.child(j), cells0, cells1, (depth - 1) as nat);
        }
    }
}

/// A change to the current bundle does not change bundles outside the 'spine'
pub proof fn lemma_off_spine_bundles_agree_rewrite<'rcu, C: PageTableConfig>(
    o: CursorOwner<'rcu, C>,
    guards: Guards,
    cells1: Map<usize, PtBundle>,
    a: usize,
)
    requires
        o.inv(),
        o.children_not_locked(guards),
        guards.lock_held(a),
        cells1 == o.held_bundles.insert(a, cells1[a]),
    ensures
        forall|i: int, j: int, d: nat|
            #![trigger bundles_agree_below(o.continuations[i].children[j]->0, o.held_bundles, cells1, d)]
            o.level - 1 <= i < C::NR_LEVELS && 0 <= j < NR_ENTRIES
                && o.continuations[i].children[j] is Some
                && o.continuations[i].children[j]->0.value().is_node() ==> bundles_agree_below(
                o.continuations[i].children[j]->0,
                o.held_bundles,
                cells1,
                d,
            ),
{
    C::lemma_paging_consts_properties();
    o.lemma_children_not_locked_unroll(guards);
    assert forall|i: int, j: int, d: nat|
        #![trigger bundles_agree_below(o.continuations[i].children[j]->0, o.held_bundles, cells1, d)]
        o.level - 1 <= i < C::NR_LEVELS && 0 <= j < NR_ENTRIES
            && o.continuations[i].children[j] is Some
            && o.continuations[i].children[j]->0.value().is_node() implies bundles_agree_below(
        o.continuations[i].children[j]->0,
        o.held_bundles,
        cells1,
        d,
    ) by {
        o.lemma_inv_continuation(i);
        let cont = o.continuations[i];
        let sub = cont.children[j]->0;
        let pj = cont.path().push_tail(j);
        cont.lemma_map_children_unroll(
            CursorOwner::<'rcu, C>::node_unlocked(guards, o.barrier_va),
            j,
        );
        lemma_unguarded_subtree_avoids(sub, guards, o.barrier_va, a, pj);
        lemma_avoids_addr_bundles_agree(sub, o.held_bundles, cells1, a, pj, d);
    }
}

/// Grafting a new node does not change bundles outside of the path from the root to the current node.
pub proof fn lemma_off_spine_bundles_agree_graft<'rcu, C: PageTableConfig>(
    o: CursorOwner<'rcu, C>,
    regions: MetaRegionOwners,
    cells1: Map<usize, PtBundle>,
    fresh: NodeOwner<C>,
)
    requires
        o.inv(),
        o.metaregion_sound(regions),
        regions.ref_count(frame_to_index(fresh.paddr())) == REF_COUNT_UNUSED,
        cells1 == o.held_bundles.insert(fresh.slot_vaddr(), cells1[fresh.slot_vaddr()]),
    ensures
        forall|i: int, j: int, d: nat|
            #![trigger bundles_agree_below(o.continuations[i].children[j]->0, o.held_bundles, cells1, d)]
            o.level - 1 <= i < C::NR_LEVELS && 0 <= j < NR_ENTRIES
                && o.continuations[i].children[j] is Some
                && o.continuations[i].children[j]->0.value().is_node() ==> bundles_agree_below(
                o.continuations[i].children[j]->0,
                o.held_bundles,
                cells1,
                d,
            ),
{
    C::lemma_paging_consts_properties();
    assert forall|i: int, j: int, d: nat|
        #![trigger bundles_agree_below(o.continuations[i].children[j]->0, o.held_bundles, cells1, d)]
        o.level - 1 <= i < C::NR_LEVELS && 0 <= j < NR_ENTRIES
            && o.continuations[i].children[j] is Some
            && o.continuations[i].children[j]->0.value().is_node() implies bundles_agree_below(
        o.continuations[i].children[j]->0,
        o.held_bundles,
        cells1,
        d,
    ) by {
        o.lemma_inv_continuation(i);
        reveal(CursorOwner::path_metaregion_sound);
        let cont = o.continuations[i];
        let sub = cont.children[j]->0;
        let pj = cont.path().push_tail(j);
        cont.lemma_map_children_unroll(PageTableOwner::<C>::metaregion_sound_pred(regions), j);
        lemma_unused_slot_subtree_avoids(sub, regions, fresh, pj);
        lemma_avoids_addr_bundles_agree(sub, o.held_bundles, cells1, fresh.slot_vaddr(), pj, d);
    }
}

/// Releasing locks does not change bundles outside of the path from the root to the current node.
pub proof fn lemma_off_spine_bundles_agree_release<'rcu, C: PageTableConfig>(
    o: CursorOwner<'rcu, C>,
    cells1: Map<usize, PtBundle>,
    gone: spec_fn(usize) -> bool,
)
    requires
        o.inv(),
        forall|x: usize| #[trigger]
            cells1.contains_key(x) ==> o.held_bundles.contains_key(x) && cells1[x]
                == o.held_bundles[x],
        forall|x: usize| #[trigger]
            o.held_bundles.contains_key(x) && !cells1.contains_key(x) ==> gone(x),
        forall|i: int|
            o.level - 1 <= i < C::NR_LEVELS ==> (#[trigger] o.continuations[i]).map_children(
                avoids_addrs::<C>(gone),
            ),
    ensures
        forall|i: int, j: int, d: nat|
            #![trigger bundles_agree_below(o.continuations[i].children[j]->0, o.held_bundles, cells1, d)]
            o.level - 1 <= i < C::NR_LEVELS && 0 <= j < NR_ENTRIES
                && o.continuations[i].children[j] is Some
                && o.continuations[i].children[j]->0.value().is_node() ==> bundles_agree_below(
                o.continuations[i].children[j]->0,
                o.held_bundles,
                cells1,
                d,
            ),
{
    C::lemma_paging_consts_properties();
    assert forall|i: int, j: int, d: nat|
        #![trigger bundles_agree_below(o.continuations[i].children[j]->0, o.held_bundles, cells1, d)]
        o.level - 1 <= i < C::NR_LEVELS && 0 <= j < NR_ENTRIES
            && o.continuations[i].children[j] is Some
            && o.continuations[i].children[j]->0.value().is_node() implies bundles_agree_below(
        o.continuations[i].children[j]->0,
        o.held_bundles,
        cells1,
        d,
    ) by {
        o.lemma_inv_continuation(i);
        let cont = o.continuations[i];
        let sub = cont.children[j]->0;
        let pj = cont.path().push_tail(j);
        cont.lemma_map_children_unroll(avoids_addrs::<C>(gone), j);
        lemma_avoids_set_bundles_agree(sub, o.held_bundles, cells1, gone, pj, d);
    }
}

/// **The detaching lemma.** Taking a page table node off a node of the held
/// tree -- retiring its edge, and putting something that is not a node in its
/// place -- keeps the held tree well formed.
pub proof fn lemma_detach_preserves_held_nodes_wf_rec<C: PageTableConfig>(
    t0: OwnerSubtree<C>,
    cells0: Map<usize, PtBundle>,
    t1: OwnerSubtree<C>,
    cells1: Map<usize, PtBundle>,
    i: int,
    depth: nat,
)
    requires
        held_nodes_wf_rec(t0, cells0, depth),
        depth > 0,
        0 <= i < NR_ENTRIES,
        // The root: the same node, re-held after the write.
        t1.value().node().slot_vaddr() == t0.value().node().slot_vaddr(),
        node_bundle_ok(t1.value().node(), cells1),
        // The root's bundle: no other slot's edge moved, and the node was not
        // re-parented.
        forall|j: int|
            #![trigger cells1[t0.value().node().slot_vaddr()].has_edge(j)]
            j != i ==> cells1[t0.value().node().slot_vaddr()].has_edge(j)
                == cells0[t0.value().node().slot_vaddr()].has_edge(j),
        cells1[t0.value().node().slot_vaddr()].auth()
            == cells0[t0.value().node().slot_vaddr()].auth(),
        // Slot `i` is not a child the holder has any more.
        !child_node_held(t1, cells1, i),
        // Every other slot: untouched, and `bundles` agrees over it.
        forall|j: int|
            #![trigger t1.has_child(j)]
            0 <= j < NR_ENTRIES && j != i ==> {
                &&& t1.has_child(j) == t0.has_child(j)
                &&& t0.has_child(j) ==> t1.child(j) == t0.child(j)
                &&& t0.has_child(j) && t0.child(j).value().is_node() ==> bundles_agree_below(
                    t0.child(j),
                    cells0,
                    cells1,
                    (depth - 1) as nat,
                )
            },
    ensures
        held_nodes_wf_rec(t1, cells1, depth),
{
    let a = t0.value().node().slot_vaddr();
    assert forall|j: int| 0 <= j < NR_ENTRIES && child_node_held(t1, cells1, j) implies {
        &&& cells1[t1.value().node().slot_vaddr()].has_edge(j)
        &&& cells1[t1.child(j).value().node().slot_vaddr()].auth() == cells1[a].auth()
        &&& held_nodes_wf_rec(t1.child(j), cells1, (depth - 1) as nat)
    } by {
        // `j == i` cannot arise: the holder does not have that child.
        assert(t1.has_child(j));
        assert(t1.child(j) == t0.child(j));
        assert(bundle_agrees_at(t0.child(j).value().node().slot_vaddr(), cells0, cells1));
        assert(child_node_held(t0, cells0, j));
        lemma_held_nodes_wf_rec_frame(t0.child(j), cells0, cells1, (depth - 1) as nat);
    }
}

pub open spec fn frames_untouched_above<'rcu, C: PageTableConfig>(
    o: CursorOwner<'rcu, C>,
    cells0: Map<usize, PtBundle>,
    cells1: Map<usize, PtBundle>,
    level: PagingLevel,
    depth: nat,
) -> bool
    decreases level,
{
    level > o.level ==> {
        let cont = o.continuations[level - 1];
        let d = (depth + level - 1 - o.level) as nat;
        &&& cont.idx < NR_ENTRIES
        &&& cont.children.len() == NR_ENTRIES
        &&& bundle_agrees_at(cont.entry_own.node().slot_vaddr(), cells0, cells1)
        &&& forall|i: int|
            #![trigger cont.children[i]]
            0 <= i < NR_ENTRIES && i != cont.idx && cont.children[i] is Some
                && cont.children[i]->0.value().is_node() ==> bundles_agree_below(
                cont.children[i]->0,
                cells0,
                cells1,
                d,
            )
        &&& frames_untouched_above(o, cells0, cells1, (level - 1) as PagingLevel, depth)
    }
}

/// The inverse of [`lemma_restore_to_level_preserves`]: if `held_nodes_wf_red` holds on the
/// reassembled tree, it holds on the cursor's current subtree.
pub proof fn lemma_restore_to_level_descends<'rcu, C: PageTableConfig>(
    o: CursorOwner<'rcu, C>,
    level: PagingLevel,
    depth: nat,
)
    requires
        1 <= o.level <= level,
        held_nodes_wf_rec(
            o.restore_to_level(level).as_subtree(),
            o.held_bundles,
            (depth + level - o.level) as nat,
        ),
        forall|i: int|
            o.level - 1 <= i < level ==> {
                &&& (#[trigger] o.continuations[i]).entry_own.is_node()
                &&& o.continuations[i].idx < NR_ENTRIES
                &&& o.continuations[i].children.len() == NR_ENTRIES
                &&& node_bundle_ok(o.continuations[i].entry_own.node(), o.held_bundles)
            },
    ensures
        held_nodes_wf_rec(o.continuations[o.level - 1].as_subtree(), o.held_bundles, depth),
    decreases level,
{
    if level > o.level {
        let lower = (level - 1) as PagingLevel;
        let cont = o.continuations[level - 1];
        lemma_restore_to_level_root(o, lower);
        let t = o.restore_to_level(level).as_subtree();
        let c = o.restore_to_level(lower).as_subtree();
        assert(t.value() == cont.entry_own);
        assert(t.child(cont.idx as int) == c);
        assert(node_bundle_ok(o.continuations[lower - 1].entry_own.node(), o.held_bundles));
        assert(child_node_held(t, o.held_bundles, cont.idx as int));
        lemma_restore_to_level_descends(o, lower, depth);
    }
}

/// [`frames_untouched_above`] as a flat statement about the frames, rather
/// than a recursive one.
pub proof fn lemma_frames_untouched_above_flat<'rcu, C: PageTableConfig>(
    o: CursorOwner<'rcu, C>,
    cells0: Map<usize, PtBundle>,
    cells1: Map<usize, PtBundle>,
    level: PagingLevel,
    depth: nat,
)
    requires
        level <= C::NR_LEVELS,
        forall|i: int|
            o.level <= i < C::NR_LEVELS ==> {
                &&& (#[trigger] o.continuations[i]).idx < NR_ENTRIES
                &&& o.continuations[i].children.len() == NR_ENTRIES
                &&& bundle_agrees_at(
                    o.continuations[i].entry_own.node().slot_vaddr(),
                    cells0,
                    cells1,
                )
                &&& forall|j: int|
                    #![trigger o.continuations[i].children[j]]
                    0 <= j < NR_ENTRIES && j != o.continuations[i].idx
                        && o.continuations[i].children[j] is Some
                        && o.continuations[i].children[j]->0.value().is_node()
                        ==> bundles_agree_below(
                        o.continuations[i].children[j]->0,
                        cells0,
                        cells1,
                        (depth + i - o.level) as nat,
                    )
            },
    ensures
        frames_untouched_above(o, cells0, cells1, level, depth),
    decreases level,
{
    if level > o.level {
        lemma_frames_untouched_above_flat(o, cells0, cells1, (level - 1) as PagingLevel, depth);
    }
}

/// Where [`lemma_restore_to_level_agrees`] pushes *agreement* up the continuation
/// stack for frame lemma 2 to consume at  the top, this pushes the held-tree property itself.
pub proof fn lemma_restore_to_level_preserves<'rcu, C: PageTableConfig>(
    o0: CursorOwner<'rcu, C>,
    o1: CursorOwner<'rcu, C>,
    level: PagingLevel,
    depth: nat,
)
    requires
        o0.level == o1.level,
        1 <= o0.level <= level,
        forall|i: int|
            o0.level <= i < level ==> #[trigger] o1.continuations[i] == o0.continuations[i],
        held_nodes_wf_rec(
            o0.restore_to_level(level).as_subtree(),
            o0.held_bundles,
            (depth + level - o0.level) as nat,
        ),
        held_nodes_wf_rec(o1.continuations[o0.level - 1].as_subtree(), o1.held_bundles, depth),
        // Every frame the reassembly passes through, and the bottom one, is a node whose
        // bundle the thread had before the graft.
        forall|i: int|
            o0.level - 1 <= i < level ==> {
                &&& (#[trigger] o0.continuations[i]).entry_own.is_node()
                &&& node_bundle_ok(o0.continuations[i].entry_own.node(), o0.held_bundles)
            },
        // The bottom frame is at the same address, and the graft did not
        // re-parent it.
        o1.continuations[o0.level - 1].entry_own.node().slot_vaddr() == o0.continuations[o0.level
            - 1].entry_own.node().slot_vaddr(),
        o1.held_bundles[o0.continuations[o0.level - 1].entry_own.node().slot_vaddr()].auth()
            == o0.held_bundles[o0.continuations[o0.level - 1].entry_own.node().slot_vaddr()].auth(),
        frames_untouched_above(o0, o0.held_bundles, o1.held_bundles, level, depth),
    ensures
        held_nodes_wf_rec(
            o1.restore_to_level(level).as_subtree(),
            o1.held_bundles,
            (depth + level - o0.level) as nat,
        ),
    decreases level,
{
    if level <= o0.level {
        assert(level == o0.level);
    } else {
        let lower = (level - 1) as PagingLevel;
        let d = (depth + lower - o0.level) as nat;
        let cont = o0.continuations[level - 1];
        let a = cont.entry_own.node().slot_vaddr();
        lemma_restore_to_level_root(o0, lower);
        lemma_restore_to_level_root(o1, lower);
        assert(o1.continuations[level - 1] == cont);
        let t0 = o0.restore_to_level(level).as_subtree();
        let t1 = o1.restore_to_level(level).as_subtree();
        let c0 = o0.restore_to_level(lower).as_subtree();
        let c1 = o1.restore_to_level(lower).as_subtree();
        assert(t0.value() == cont.entry_own);
        assert(t1.value() == cont.entry_own);
        // The old side descends one step, which is where the spine hypothesis
        // is spent: without it `held_nodes_wf_rec` would say nothing below here.
        assert(node_bundle_ok(o0.continuations[lower - 1].entry_own.node(), o0.held_bundles));
        assert(t0.child(cont.idx as int) == c0);
        assert(child_node_held(t0, o0.held_bundles, cont.idx as int));
        assert(held_nodes_wf_rec(c0, o0.held_bundles, d));
        lemma_restore_to_level_preserves(o0, o1, lower, depth);
        assert forall|j: int|
            0 <= j < NR_ENTRIES && child_node_held(t1, o1.held_bundles, j) implies {
            &&& o1.held_bundles[a].has_edge(j)
            &&& o1.held_bundles[t1.child(j).value().node().slot_vaddr()].auth()
                == o1.held_bundles[a].auth()
            &&& held_nodes_wf_rec(t1.child(j), o1.held_bundles, d)
        } by {
            if j == cont.idx as int {
                assert(t0.child(j) == c0);
                assert(t1.child(j) == c1);
                assert(child_node_held(t0, o0.held_bundles, j));
            } else {
                assert(t0.child(j) == t1.child(j));
                assert(t0.has_child(j) == (cont.children[j] is Some));
                assert(bundles_agree_below(t0.child(j), o0.held_bundles, o1.held_bundles, d));
                assert(bundle_agrees_at(
                    t0.child(j).value().node().slot_vaddr(),
                    o0.held_bundles,
                    o1.held_bundles,
                ));
                assert(child_node_held(t0, o0.held_bundles, j));
                lemma_held_nodes_wf_rec_frame(t0.child(j), o0.held_bundles, o1.held_bundles, d);
            }
        }
    }
}

/// No node in the subtree this is applied over sits at address `a`.
pub open spec fn avoids_addr<C: PageTableConfig>(a: usize) -> (spec_fn(
    EntryOwner<C>,
    TreePath<NR_ENTRIES>,
) -> bool) {
    |owner: EntryOwner<C>, path: TreePath<NR_ENTRIES>|
        owner.is_node() ==> owner.node().slot_vaddr() != a
}

/// **Injectivity, from the guards.** A subtree none of whose nodes is guarded
/// avoids the address of any node that is.
pub proof fn lemma_unguarded_subtree_avoids<'rcu, C: PageTableConfig>(
    t: OwnerSubtree<C>,
    guards: Guards,
    barrier: Range<Vaddr>,
    a: usize,
    p: TreePath<NR_ENTRIES>,
)
    requires
        t.inv(),
        guards.lock_held(a),
        t.subtree_satisfies(p, CursorOwner::<'rcu, C>::node_unlocked(guards, barrier)),
    ensures
        t.subtree_satisfies(p, avoids_addr::<C>(a)),
{
    t.lemma_subtree_satisfies_implies(
        p,
        CursorOwner::<'rcu, C>::node_unlocked(guards, barrier),
        avoids_addr::<C>(a),
    );
}

/// No node in the subtree this is applied over sits at any address in `gone`.
pub open spec fn avoids_addrs<C: PageTableConfig>(gone: spec_fn(usize) -> bool) -> (spec_fn(
    EntryOwner<C>,
    TreePath<NR_ENTRIES>,
) -> bool) {
    |owner: EntryOwner<C>, path: TreePath<NR_ENTRIES>|
        owner.is_node() ==> !gone(owner.node().slot_vaddr())
}

/// Returning a detached subtree's bundles to their locks does not touch a subtree
/// that avoids those addresses.
pub proof fn lemma_avoids_set_bundles_agree<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    cells0: Map<usize, PtBundle>,
    cells1: Map<usize, PtBundle>,
    gone: spec_fn(usize) -> bool,
    p: TreePath<NR_ENTRIES>,
    depth: nat,
)
    requires
        t.inv(),
        t.value().is_node(),
        forall|a: usize| #[trigger]
            cells1.contains_key(a) ==> cells0.contains_key(a) && cells1[a] == cells0[a],
        forall|a: usize| #[trigger] cells0.contains_key(a) && !cells1.contains_key(a) ==> gone(a),
        t.subtree_satisfies(p, avoids_addrs::<C>(gone)),
    ensures
        bundles_agree_below(t, cells0, cells1, depth),
    decreases depth,
{
    assert(bundle_agrees_at(t.value().node().slot_vaddr(), cells0, cells1));
    if depth > 0 {
        assert forall|i: int|
            #![trigger t.has_child(i)]
            0 <= i < NR_ENTRIES && t.has_child(i) && t.child(
                i,
            ).value().is_node() implies bundles_agree_below(
            t.child(i),
            cells0,
            cells1,
            (depth - 1) as nat,
        ) by {
            assert(t.level() < INC_LEVELS - 1) by {
                if t.level() == INC_LEVELS - 1 {
                    assert(t.children()[i] is None);
                }
            };
            t.lemma_subtree_satisfies_unroll_once(p, avoids_addrs::<C>(gone), i);
            lemma_avoids_set_bundles_agree(
                t.child(i),
                cells0,
                cells1,
                gone,
                p.push_tail(i),
                (depth - 1) as nat,
            );
        }
    }
}

/// **Injectivity, from the metadata region.** A subtree of live page table
/// nodes avoids the address of a slot that is not in use.
pub proof fn lemma_unused_slot_subtree_avoids<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    regions: MetaRegionOwners,
    fresh: NodeOwner<C>,
    p: TreePath<NR_ENTRIES>,
)
    requires
        t.inv(),
        regions.ref_count(frame_to_index(fresh.paddr())) == REF_COUNT_UNUSED,
        t.subtree_satisfies(p, PageTableOwner::<C>::metaregion_sound_pred(regions)),
    ensures
        t.subtree_satisfies(p, avoids_addr::<C>(fresh.slot_vaddr())),
{
    assert(OwnerSubtree::<C>::implies(
        PageTableOwner::<C>::metaregion_sound_pred(regions),
        avoids_addr::<C>(fresh.slot_vaddr()),
    )) by {
        assert forall|e: EntryOwner<C>, q: TreePath<NR_ENTRIES>|
            e.inv() && #[trigger] PageTableOwner::<C>::metaregion_sound_pred(regions)(
                e,
                q,
            ) implies avoids_addr::<C>(fresh.slot_vaddr())(e, q) by {
            if e.is_node() && e.node().slot_vaddr() == fresh.slot_vaddr() {
                // Same slot address, so the same slot index, so the same
                // reference count -- which the region says is both in use and
                // not.
                assert(e.meta_slot_paddr()->0 == fresh.paddr());
            }
        }
    };
    t.lemma_subtree_satisfies_implies(
        p,
        PageTableOwner::<C>::metaregion_sound_pred(regions),
        avoids_addr::<C>(fresh.slot_vaddr()),
    );
}

/// Rewriting a bundle does not touch a subtree that avoids that bundle's address, so the
/// one-sided frame hypothesis holds outright.
pub proof fn lemma_avoids_addr_bundles_agree<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    cells0: Map<usize, PtBundle>,
    cells1: Map<usize, PtBundle>,
    a: usize,
    p: TreePath<NR_ENTRIES>,
    depth: nat,
)
    requires
        t.inv(),
        t.value().is_node(),
        cells1 == cells0.insert(a, cells1[a]),
        t.subtree_satisfies(p, avoids_addr::<C>(a)),
    ensures
        bundles_agree_below(t, cells0, cells1, depth),
    decreases depth,
{
    assert(bundle_agrees_at(t.value().node().slot_vaddr(), cells0, cells1));
    if depth > 0 {
        assert forall|i: int|
            #![trigger t.has_child(i)]
            0 <= i < NR_ENTRIES && t.has_child(i) && t.child(
                i,
            ).value().is_node() implies bundles_agree_below(
            t.child(i),
            cells0,
            cells1,
            (depth - 1) as nat,
        ) by {
            // A node at the bottom storage level has no children, so the
            // subtree hypothesis still unrolls here.
            assert(t.level() < INC_LEVELS - 1) by {
                if t.level() == INC_LEVELS - 1 {
                    assert(t.children()[i] is None);
                }
            };
            t.lemma_subtree_satisfies_unroll_once(p, avoids_addr::<C>(a), i);
            lemma_avoids_addr_bundles_agree(
                t.child(i),
                cells0,
                cells1,
                a,
                p.push_tail(i),
                (depth - 1) as nat,
            );
        }
    }
}

// ---------------------------------------------------------------------------
// Preservation: rewriting one entry of the cursor's own node.
//
// Used in every operation that rewrites a frame entry in place. One bundle in
// `bundles` replaced with one whose edges and authority are the same, one frame's
// node owner replaced with one at the same address, one non-node child replaced.
// ---------------------------------------------------------------------------
pub open spec fn frame_entry_rewritten<'rcu, C: PageTableConfig>(
    c0: CursorContinuation<'rcu, C>,
    c1: CursorContinuation<'rcu, C>,
) -> bool {
    &&& c1.tree_level == c0.tree_level
    &&& c1.idx == c0.idx
    &&& c1.entry_own.is_node()
    &&& c1.entry_own.node().slot_vaddr() == c0.entry_own.node().slot_vaddr()
    &&& c1.entry_own.node().level() == c0.entry_own.node().level()
    &&& forall|i: int|
        #![trigger c1.children[i]]
        0 <= i < NR_ENTRIES && i != c0.idx ==> c1.children[i] == c0.children[i]
    &&& (c1.children[c0.idx as int] is Some) == (c0.children[c0.idx as int] is Some)
    &&& c0.children[c0.idx as int] is Some ==> {
        &&& !c0.children[c0.idx as int]->0.value().is_node()
        &&& !c1.children[c0.idx as int]->0.value().is_node()
    }
}

pub open spec fn cell_rewritten_in_place(
    cells0: Map<usize, PtBundle>,
    cells1: Map<usize, PtBundle>,
    a: usize,
) -> bool {
    &&& cells0.contains_key(a)
    &&& cells1 == cells0.insert(a, cells1[a])
    &&& forall|i: int| #[trigger] cells1[a].has_edge(i) == cells0[a].has_edge(i)
    &&& cells1[a].auth() == cells0[a].auth()
}

/// A subtree hanging off one of the cursor's frames is untouched by a rewrite
/// of a node the cursor holds a guard for.
pub proof fn lemma_off_spine_child_agrees<'rcu, C: PageTableConfig>(
    cont: CursorContinuation<'rcu, C>,
    guards: Guards,
    barrier: Range<Vaddr>,
    cells0: Map<usize, PtBundle>,
    cells1: Map<usize, PtBundle>,
    a: usize,
    i: int,
    depth: nat,
)
    requires
        cont.inv(),
        cont.map_children(CursorOwner::<'rcu, C>::node_unlocked(guards, barrier)),
        guards.lock_held(a),
        cell_rewritten_in_place(cells0, cells1, a),
        0 <= i < NR_ENTRIES,
        cont.children[i] is Some,
        cont.children[i]->0.value().is_node(),
    ensures
        held_nodes_agree(cont.children[i]->0, cells0, cont.children[i]->0, cells1, depth),
{
    let t = cont.children[i]->0;
    let p = cont.path().push_tail(i);
    cont.lemma_map_children_unroll(CursorOwner::<'rcu, C>::node_unlocked(guards, barrier), i);
    lemma_unguarded_subtree_avoids(t, guards, barrier, a, p);
    lemma_avoids_addr_bundles_agree(t, cells0, cells1, a, p, depth);
    lemma_bundles_agree_below_agrees(t, cells0, cells1, depth);
}

/// Frame lemma 3's base hypothesis, for a rewrite of one entry of the cursor's own node.
pub proof fn lemma_frame_rewrite_agrees<'rcu, C: PageTableConfig>(
    o0: CursorOwner<'rcu, C>,
    o1: CursorOwner<'rcu, C>,
    guards: Guards,
    depth: nat,
)
    requires
        o0.inv(),
        o0.level == o1.level,
        o0.children_not_locked(guards),
        guards.lock_held(o0.cur_node_addr()),
        node_bundle_ok(o0.continuations[o0.level - 1].entry_own.node(), o0.held_bundles),
        cell_rewritten_in_place(o0.held_bundles, o1.held_bundles, o0.cur_node_addr()),
        frame_entry_rewritten(o0.continuations[o0.level - 1], o1.continuations[o0.level - 1]),
    ensures
        held_nodes_agree(
            o0.continuations[o0.level - 1].as_subtree(),
            o0.held_bundles,
            o1.continuations[o0.level - 1].as_subtree(),
            o1.held_bundles,
            depth,
        ),
{
    let a = o0.cur_node_addr();
    let c0 = o0.continuations[o0.level - 1];
    let c1 = o1.continuations[o0.level - 1];
    let t0 = c0.as_subtree();
    let t1 = c1.as_subtree();
    C::lemma_paging_consts_properties();
    assert(c0.inv());
    o0.lemma_children_not_locked_unroll(guards);
    if depth > 0 {
        assert forall|i: int| #![trigger t0.has_child(i)] 0 <= i < NR_ENTRIES implies {
            &&& t1.has_child(i) == t0.has_child(i)
            &&& t0.has_child(i) ==> {
                &&& t1.child(i).value().is_node() == t0.child(i).value().is_node()
                &&& t0.child(i).value().is_node() ==> {
                    &&& node_bundle_ok(t1.child(i).value().node(), o1.held_bundles)
                        ==> node_bundle_ok(t0.child(i).value().node(), o0.held_bundles)
                    &&& child_node_held(t0, o0.held_bundles, i) ==> held_nodes_agree(
                        t0.child(i),
                        o0.held_bundles,
                        t1.child(i),
                        o1.held_bundles,
                        (depth - 1) as nat,
                    )
                }
            }
        } by {
            if i != c0.idx && t0.has_child(i) && t0.child(i).value().is_node() {
                lemma_off_spine_child_agrees(
                    c0,
                    guards,
                    o0.barrier_va,
                    o0.held_bundles,
                    o1.held_bundles,
                    a,
                    i,
                    (depth - 1) as nat,
                );
            }
        }
    }
}

/// Frame lemma 3's per-frame hypothesis, for the same rewrite: each frame the
/// reassembly passes through is a node at an address the rewrite did not touch,
/// and its siblings are not on the path from the root to the rewritten node.
pub proof fn lemma_frames_agree_above_rewrite<'rcu, C: PageTableConfig>(
    o0: CursorOwner<'rcu, C>,
    o1: CursorOwner<'rcu, C>,
    guards: Guards,
    level: PagingLevel,
    depth: nat,
)
    requires
        o0.inv(),
        o0.level == o1.level,
        o0.children_not_locked(guards),
        guards.lock_held(o0.cur_node_addr()),
        cell_rewritten_in_place(o0.held_bundles, o1.held_bundles, o0.cur_node_addr()),
        level <= C::NR_LEVELS,
        forall|i: int|
            #![trigger o0.continuations[i]]
            o0.level <= i < C::NR_LEVELS ==> o0.continuations[i].entry_own.node().slot_vaddr()
                != o0.cur_node_addr(),
    ensures
        frames_agree_above(o0, o0.held_bundles, o1.held_bundles, level, depth),
    decreases level,
{
    if level > o0.level {
        let a = o0.cur_node_addr();
        let cont = o0.continuations[level - 1];
        let d = (depth + level - 1 - o0.level) as nat;
        C::lemma_paging_consts_properties();
        assert(cont.inv());
        o0.lemma_children_not_locked_unroll(guards);
        assert(bundle_equiv_at(cont.entry_own.node(), o0.held_bundles, o1.held_bundles));
        assert forall|i: int|
            #![trigger cont.children[i]]
            0 <= i < NR_ENTRIES && i != cont.idx && cont.children[i] is Some
                && cont.children[i]->0.value().is_node() implies held_nodes_agree(
            cont.children[i]->0,
            o0.held_bundles,
            cont.children[i]->0,
            o1.held_bundles,
            d,
        ) by {
            lemma_off_spine_child_agrees(
                cont,
                guards,
                o0.barrier_va,
                o0.held_bundles,
                o1.held_bundles,
                a,
                i,
                d,
            );
        }
        lemma_frames_agree_above_rewrite(o0, o1, guards, (level - 1) as PagingLevel, depth);
    }
}

/// **Preservation.** Rewriting one entry of the cursor's own node, in place,
/// preserves [`CursorOwner::held_tree_wf`].
pub proof fn lemma_entry_rewrite_preserves_held_tree_wf<'rcu, C: PageTableConfig>(
    o0: CursorOwner<'rcu, C>,
    o1: CursorOwner<'rcu, C>,
    guards: Guards,
)
    requires
        o0.inv(),
        o0.level == o1.level,
        o0.guard_level == o1.guard_level,
        o0.level <= o0.guard_level,
        o0.children_not_locked(guards),
        guards.lock_held(o0.cur_node_addr()),
        node_bundle_ok(o0.continuations[o0.level - 1].entry_own.node(), o0.held_bundles),
        cell_rewritten_in_place(o0.held_bundles, o1.held_bundles, o0.cur_node_addr()),
        frame_entry_rewritten(o0.continuations[o0.level - 1], o1.continuations[o0.level - 1]),
        forall|i: int|
            #![trigger o1.continuations[i]]
            o0.level <= i < C::NR_LEVELS ==> o1.continuations[i] == o0.continuations[i],
        o0.guard_level == o0.level ==> node_bundle_ok(
            o1.continuations[o0.level - 1].entry_own.node(),
            o1.held_bundles,
        ),
        o0.held_tree_wf(),
    ensures
        o1.held_tree_wf(),
{
    let a = o0.cur_node_addr();
    let gl = o0.guard_level;
    let t0 = o0.restore_to_level(gl).as_subtree();
    let t1 = o1.restore_to_level(gl).as_subtree();
    C::lemma_paging_consts_properties();
    o0.lemma_spine_avoids_cur_node();
    lemma_restore_to_level_root(o0, gl);
    lemma_restore_to_level_root(o1, gl);
    lemma_frame_rewrite_agrees(o0, o1, guards, o0.level as nat);
    lemma_frames_agree_above_rewrite(o0, o1, guards, gl, o0.level as nat);
    lemma_restore_to_level_agrees(o0, o1, gl, o0.level as nat);
    // The root's forward `node_bundle_ok`: either the cursor stands on the guard
    // node, and the caller supplies it, or the root is an untouched ancestor.
    assert(node_bundle_ok(t1.value().node(), o1.held_bundles));
    assert(t1.value().node().level() == t0.value().node().level());
    lemma_held_nodes_wf_rec_congruent(t0, o0.held_bundles, t1, o1.held_bundles, gl as nat);
}

/// The bottom frame changed exactly as a graft changes it: its node's own
/// owner, at the same address and level, and one slot that now holds a page
/// table node, with every other slot carried over.
pub open spec fn frame_entry_grafted<'rcu, C: PageTableConfig>(
    c0: CursorContinuation<'rcu, C>,
    c1: CursorContinuation<'rcu, C>,
    i: int,
) -> bool {
    &&& c1.tree_level == c0.tree_level
    &&& c1.idx == c0.idx
    &&& c1.entry_own.is_node()
    &&& c1.entry_own.node().slot_vaddr() == c0.entry_own.node().slot_vaddr()
    &&& c1.entry_own.node().level() == c0.entry_own.node().level()
    &&& forall|j: int|
        #![trigger c1.children[j]]
        0 <= j < NR_ENTRIES && j != i ==> c1.children[j] == c0.children[j]
    &&& c1.children[i] is Some
    &&& c1.children[i]->0.value().is_node()
}

/// **Preservation across a graft, end to end.** Hanging a freshly held node on
/// a new edge of the cursor's own node preserves [`CursorOwner::held_tree_wf`].
pub proof fn lemma_graft_preserves_held_tree_wf<'rcu, C: PageTableConfig>(
    o0: CursorOwner<'rcu, C>,
    o1: CursorOwner<'rcu, C>,
    guards: Guards,
    regions: MetaRegionOwners,
    fresh: NodeOwner<C>,
)
    requires
        o0.inv(),
        o0.level == o1.level,
        o0.guard_level == o1.guard_level,
        o0.level <= o0.guard_level,
        o0.children_not_locked(guards),
        o0.metaregion_sound(regions),
        guards.lock_held(o0.cur_node_addr()),
        regions.ref_count(frame_to_index(fresh.paddr())) == REF_COUNT_UNUSED,
        // The spine, held before the graft.
        forall|i: int|
            o0.level - 1 <= i < o0.guard_level ==> {
                &&& (#[trigger] o0.continuations[i]).entry_own.is_node()
                &&& o0.continuations[i].idx < NR_ENTRIES
                &&& o0.continuations[i].children.len() == NR_ENTRIES
                &&& node_bundle_ok(o0.continuations[i].entry_own.node(), o0.held_bundles)
            },
        forall|i: int|
            o0.level <= i < C::NR_LEVELS ==> #[trigger] o1.continuations[i] == o0.continuations[i],
        // The bundles: the cursor's own rewritten in place, the fresh one added.
        o1.held_bundles == o0.held_bundles.insert(
            o0.cur_node_addr(),
            o1.held_bundles[o0.cur_node_addr()],
        ).insert(fresh.slot_vaddr(), o1.held_bundles[fresh.slot_vaddr()]),
        o0.cur_node_addr() != fresh.slot_vaddr(),
        // The bottom frame, grafted at the slot the cursor is on.
        frame_entry_grafted(
            o0.continuations[o0.level - 1],
            o1.continuations[o0.level - 1],
            o0.continuations[o0.level - 1].idx as int,
        ),
        o1.continuations[o0.level - 1].children[o0.continuations[o0.level
            - 1].idx as int]->0.value().node() == fresh,
        node_bundle_ok(o1.continuations[o0.level - 1].entry_own.node(), o1.held_bundles),
        node_bundle_ok(fresh, o1.held_bundles),
        o1.held_bundles[o0.cur_node_addr()].has_edge(o0.continuations[o0.level - 1].idx as int),
        forall|j: int|
            #![trigger o1.held_bundles[o0.cur_node_addr()].has_edge(j)]
            j != o0.continuations[o0.level - 1].idx
                ==> o1.held_bundles[o0.cur_node_addr()].has_edge(j)
                == o0.held_bundles[o0.cur_node_addr()].has_edge(j),
        o1.held_bundles[o0.cur_node_addr()].auth() == o0.held_bundles[o0.cur_node_addr()].auth(),
        o1.held_bundles[fresh.slot_vaddr()].auth() == o1.held_bundles[o0.cur_node_addr()].auth(),
        held_nodes_wf_rec(
            o1.continuations[o0.level - 1].children[o0.continuations[o0.level - 1].idx as int]->0,
            o1.held_bundles,
            (o0.level - 1) as nat,
        ),
        o0.held_tree_wf(),
    ensures
        o1.held_tree_wf(),
{
    C::lemma_paging_consts_properties();
    let a = o0.cur_node_addr();
    let c0 = o0.continuations[o0.level - 1];
    let c1 = o1.continuations[o0.level - 1];
    let i = c0.idx as int;
    let mid = o0.held_bundles.insert(a, o1.held_bundles[a]);
    o0.lemma_spine_avoids_cur_node();
    // Down to the frame the graft happens at.
    lemma_restore_to_level_root(o0, o0.guard_level);
    lemma_restore_to_level_descends(o0, o0.guard_level, o0.level as nat);
    // The two steps the bundles took, over everything off the spine.
    lemma_off_spine_bundles_agree_rewrite(o0, guards, mid, a);
    assert(o1.held_bundles =~= mid.insert(fresh.slot_vaddr(), o1.held_bundles[fresh.slot_vaddr()]));
    assert forall|j: int, d: nat|
        #![trigger bundles_agree_below(c0.children[j]->0, o0.held_bundles, o1.held_bundles, d)]
        0 <= j < NR_ENTRIES && j != i && c0.children[j] is Some
            && c0.children[j]->0.value().is_node() implies bundles_agree_below(
        c0.children[j]->0,
        o0.held_bundles,
        o1.held_bundles,
        d,
    ) by {
        o0.lemma_inv_continuation(o0.level - 1);
        reveal(CursorOwner::path_metaregion_sound);
        let pj = c0.path().push_tail(j);
        c0.lemma_map_children_unroll(PageTableOwner::<C>::metaregion_sound_pred(regions), j);
        lemma_unused_slot_subtree_avoids(c0.children[j]->0, regions, fresh, pj);
        lemma_avoids_addr_bundles_agree(
            c0.children[j]->0,
            mid,
            o1.held_bundles,
            fresh.slot_vaddr(),
            pj,
            d,
        );
        lemma_bundles_agree_below_trans(
            c0.children[j]->0,
            o0.held_bundles,
            mid,
            o1.held_bundles,
            d,
        );
    }
    lemma_graft_preserves_held_nodes_wf_rec(
        c0.as_subtree(),
        o0.held_bundles,
        c1.as_subtree(),
        o1.held_bundles,
        i,
        o0.level as nat,
    );
    // And back up the reassembly.
    assert forall|k: int, j: int, d: nat|
        #![trigger bundles_agree_below(o0.continuations[k].children[j]->0, o0.held_bundles, o1.held_bundles, d)]
        o0.level <= k < C::NR_LEVELS && 0 <= j < NR_ENTRIES
            && o0.continuations[k].children[j] is Some
            && o0.continuations[k].children[j]->0.value().is_node() implies bundles_agree_below(
        o0.continuations[k].children[j]->0,
        o0.held_bundles,
        o1.held_bundles,
        d,
    ) by {
        o0.lemma_inv_continuation(k);
        reveal(CursorOwner::path_metaregion_sound);
        let cont = o0.continuations[k];
        let pj = cont.path().push_tail(j);
        cont.lemma_map_children_unroll(PageTableOwner::<C>::metaregion_sound_pred(regions), j);
        lemma_unused_slot_subtree_avoids(cont.children[j]->0, regions, fresh, pj);
        lemma_avoids_addr_bundles_agree(
            cont.children[j]->0,
            mid,
            o1.held_bundles,
            fresh.slot_vaddr(),
            pj,
            d,
        );
        lemma_bundles_agree_below_trans(
            cont.children[j]->0,
            o0.held_bundles,
            mid,
            o1.held_bundles,
            d,
        );
    }
    assert forall|k: int| o0.level <= k < C::NR_LEVELS implies {
        &&& (#[trigger] o0.continuations[k]).idx < NR_ENTRIES
        &&& o0.continuations[k].children.len() == NR_ENTRIES
        &&& bundle_agrees_at(
            o0.continuations[k].entry_own.node().slot_vaddr(),
            o0.held_bundles,
            o1.held_bundles,
        )
    } by {
        o0.lemma_inv_continuation(k);
        o0.lemma_cont_entry_metaregion_at(regions, k);
        assert(o0.continuations[k].entry_own.node().slot_vaddr() != fresh.slot_vaddr()) by {
            assert(o0.continuations[k].entry_own.meta_slot_paddr()->0
                == o0.continuations[k].entry_own.node().paddr());
        };
    };
    lemma_frames_untouched_above_flat(
        o0,
        o0.held_bundles,
        o1.held_bundles,
        o0.guard_level,
        o0.level as nat,
    );
    lemma_restore_to_level_preserves(o0, o1, o0.guard_level, o0.level as nat);
}

pub open spec fn grafts_nothing_new<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    cells0: Map<usize, PtBundle>,
    cells1: Map<usize, PtBundle>,
    depth: nat,
) -> bool
    decreases depth,
{
    depth > 0 ==> forall|i: int|
        #![trigger t.has_child(i)]
        0 <= i < NR_ENTRIES && t.has_child(i) && t.child(i).value().is_node() ==> {
            &&& node_bundle_ok(t.child(i).value().node(), cells1) ==> node_bundle_ok(
                t.child(i).value().node(),
                cells0,
            )
            &&& child_node_held(t, cells0, i) ==> grafts_nothing_new(
                t.child(i),
                cells0,
                cells1,
                (depth - 1) as nat,
            )
        }
}

/// A subtree whose root is held agrees with itself across a bundle rewrite that
/// does not touch it, as long as the rewrite keeps that bundle's edges and authority.
pub proof fn lemma_untouched_subtree_agrees<C: PageTableConfig>(
    t: OwnerSubtree<C>,
    cells0: Map<usize, PtBundle>,
    cells1: Map<usize, PtBundle>,
    a: usize,
    depth: nat,
)
    requires
        node_bundle_ok(t.value().node(), cells0),
        cells0.contains_key(a),
        cells1 == cells0.insert(a, cells1[a]),
        forall|i: int| #[trigger] cells1[a].has_edge(i) == cells0[a].has_edge(i),
        cells1[a].auth() == cells0[a].auth(),
        grafts_nothing_new(t, cells0, cells1, depth),
    ensures
        held_nodes_agree(t, cells0, t, cells1, depth),
    decreases depth,
{
    assert(node_bundle_ok(t.value().node(), cells0));
    if depth > 0 {
        assert forall|i: int| #![trigger t.has_child(i)] 0 <= i < NR_ENTRIES implies {
            &&& t.has_child(i) == t.has_child(i)
            &&& t.has_child(i) ==> {
                &&& t.child(i).value().is_node() == t.child(i).value().is_node()
                &&& t.child(i).value().is_node() ==> {
                    &&& node_bundle_ok(t.child(i).value().node(), cells1) ==> node_bundle_ok(
                        t.child(i).value().node(),
                        cells0,
                    )
                    &&& child_node_held(t, cells0, i) ==> held_nodes_agree(
                        t.child(i),
                        cells0,
                        t.child(i),
                        cells1,
                        (depth - 1) as nat,
                    )
                }
            }
        } by {
            if t.has_child(i) && t.child(i).value().is_node() && child_node_held(t, cells0, i) {
                lemma_untouched_subtree_agrees(t.child(i), cells0, cells1, a, (depth - 1) as nat);
            }
        }
    }
}

} // verus!
