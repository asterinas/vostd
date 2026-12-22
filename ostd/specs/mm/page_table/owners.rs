use vstd::{
    arithmetic::{
        div_mod::{lemma_mod_adds, lemma_mod_equivalence},
        mul::lemma_mul_is_associative,
        power2::{lemma2_to64, lemma2_to64_rest},
    },
    prelude::*,
    seq::*,
    seq_lib::*,
    set::lemma_set_choose_len,
    set_lib::*,
};
use vstd_extra::{drop_tracking::*, ghost_tree::*, ownership::*};

use crate::specs::{
    arch::*,
    mm::{
        frame::{mapping::frame_to_index, meta_region_owners::MetaRegionOwners},
        page_table::{
            vaddr_range_proofs::{lemma_leading_bits_properties, lemma_paging_layout_bits},
            *,
        },
    },
};

use crate::mm::{
    MAX_NR_LEVELS,
    frame::meta::{REF_COUNT_MAX, REF_COUNT_UNIQUE, REF_COUNT_UNUSED},
    page_table::{PageTableEntryTrait, PageTableGuard},
};
use core::ops::Deref;

verus! {

broadcast use group_ghost_tree_lemmas;

#[verifier::inline]
pub open spec fn vaddr_make<C: PagingConstsTrait>(idx: int, offset: usize) -> usize
    recommends
        0 <= idx < C::NR_LEVELS,
        offset < NR_ENTRIES,
{
    (page_size::<C>((C::NR_LEVELS - idx) as PagingLevel) * offset) as usize
}

pub open spec fn rec_vaddr<C: PagingConstsTrait>(path: TreePath<NR_ENTRIES>, idx: int) -> usize
    decreases path.len() - idx,
    when 0 <= idx <= path.len()
{
    if idx == path.len() {
        0
    } else {
        let offset = path[idx] as usize;
        (vaddr_make::<C>(idx, offset) + rec_vaddr::<C>(path, idx + 1)) as usize
    }
}

pub open spec fn vaddr<C: PageTableConfig>(path: TreePath<NR_ENTRIES>) -> usize {
    rec_vaddr::<C>(path, 0)
}

/// Reconstructs a path address with the configuration's derived upper-address contribution.
pub open spec fn vaddr_of<C: PageTableConfig>(path: TreePath<NR_ENTRIES>) -> usize {
    (vaddr::<C>(path) + page_table_coverage_start_spec::<C>()) as usize
}

/// A valid path fits within the address space covered by the configured levels.
#[verifier::spinoff_prover]
pub proof fn lemma_vaddr_strict_bound<C: PageTableConfig>(path: TreePath<NR_ENTRIES>)
    requires
        path.inv(),
        path.len() <= C::NR_LEVELS,
    ensures
        vaddr::<C>(path) < page_size::<C>((C::NR_LEVELS + 1) as PagingLevel),
{
    C::lemma_paging_consts_properties();
    C::lemma_page_table_config_constant_properties();
    lemma_rec_vaddr_suffix_bound::<C>(path, 0);
    lemma_page_size_ge_base::<C>((C::NR_LEVELS + 1 - path.len()) as PagingLevel);
    lemma_page_size_spec_values::<C>();
}

/// The VA of any path is within the slot selected by its top-level index.
pub proof fn lemma_vaddr_top_index_cell<C: PageTableConfig>(path: TreePath<NR_ENTRIES>)
    requires
        path.inv(),
        1 <= path.len() <= C::NR_LEVELS,
    ensures
        (path[0]) * page_size::<C>(C::NR_LEVELS as PagingLevel) <= vaddr::<C>(path),
        vaddr::<C>(path) + page_size::<C>((C::NR_LEVELS + 1 - path.len()) as PagingLevel) <= (
        path[0] + 1) * page_size::<C>(C::NR_LEVELS as PagingLevel),
{
    C::lemma_paging_consts_properties();
    C::lemma_page_table_config_constant_properties();
    broadcast use TreePath::lemma_index_satisfies_elem_inv;

    lemma_rec_vaddr_suffix_bound::<C>(path, 1);
    lemma_rec_vaddr_unfold::<C>(path, 0);
    lemma_page_size_next::<C>(C::NR_LEVELS as PagingLevel);
    C::lemma_paging_consts_properties();
    C::lemma_page_table_config_constant_properties();
    lemma_page_size_spec_values::<C>();
    let i0 = path[0];
    lemma_vaddr_make_eq_page_size::<C>(0, i0);
    let size = page_size::<C>(C::NR_LEVELS) as int;
    assert((path[0] + 1) * size == path[0] * size + size) by (nonlinear_arith);
}

/// Adding the configured upper-address contribution does not wrap.
pub proof fn lemma_vaddr_of_eq_int<C: PageTableConfig>(path: TreePath<NR_ENTRIES>)
    requires
        path.inv(),
        path.len() <= C::NR_LEVELS,
    ensures
        vaddr_of::<C>(path) == vaddr::<C>(path) + page_table_coverage_start_spec::<C>(),
{
    C::lemma_page_table_config_constant_properties();
    lemma_leading_bits_properties::<C>();
    C::lemma_paging_consts_properties();
    C::lemma_page_table_config_constant_properties();
    lemma_vaddr_strict_bound::<C>(path);
    lemma_paging_layout_bits::<C>();
    lemma2_to64();
    let body_level = (C::NR_LEVELS + 1) as PagingLevel;
    lemma_page_size_is_pow2_pte_index_bit_offset::<C>(body_level);
    lemma_page_size_spec_values::<C>();
}

/// A path of concrete PTE indices identifies the aligned slot containing the address.
pub proof fn lemma_vaddr_path_aligned<C: PageTableConfig>(path: TreePath<NR_ENTRIES>, va: Vaddr)
    requires
        path.inv(),
        path.len() <= C::NR_LEVELS,
        forall|k: int|
            0 <= k < path.len() ==> #[trigger] path[k] == pte_index_spec::<C>(
                va,
                (C::NR_LEVELS - k) as PagingLevel,
            ),
    ensures
        vaddr::<C>(path) + vaddr_leading_part_spec::<C>(va) == nat_align_down(
            va as nat,
            page_size::<C>((C::NR_LEVELS - path.len() + 1) as PagingLevel) as nat,
        ),
    decreases path.len(),
{
    C::lemma_paging_consts_properties();
    C::lemma_page_table_config_constant_properties();
    let level = (C::NR_LEVELS - path.len() + 1) as PagingLevel;
    lemma_page_size_is_pow2_pte_index_bit_offset::<C>(level);
    let size = page_size::<C>(level) as int;
    lemma_fundamental_div_mod(va as int, size);
    vstd::arithmetic::div_mod::lemma_mod_bound(va as int, size);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(va as int, size);
    if path.len() == 0 {
        lemma_usize_shr_is_div(va, nr_page_table_coverage_bits_spec::<C>());
        lemma_mul_is_commutative(size, va as int / size);
    } else {
        let (index, parent) = path.pop_tail();
        path.lemma_pop_tail_preserves_inv();
        path.lemma_index_satisfies_elem_inv(path.len() - 1);
        assert(0 <= index < NR_ENTRIES);
        assert(parent.push_tail(index) == path);
        assert forall|k: int| 0 <= k < parent.len() implies #[trigger] parent[k]
            == pte_index_spec::<C>(va, (C::NR_LEVELS - k) as PagingLevel) by {
            assert(parent[k] == path[k]);
        };
        lemma_vaddr_path_aligned::<C>(parent, va);
        PageTableOwner::<C>::lemma_vaddr_push_tail_eq(parent, index);
        lemma_page_size_next::<C>(level);
        lemma_pte_index_spec_is_div_mod::<C>(va, level);

        let fanout = nr_subpage_per_huge::<C>() as int;
        let quotient = va as int / size;
        let parent_size = page_size::<C>((level + 1) as PagingLevel) as int;
        lemma_div_denominator(va as int, size, fanout);
        lemma_fundamental_div_mod(quotient, fanout);
        lemma_fundamental_div_mod(va as int, parent_size);
        vstd::arithmetic::div_mod::lemma_mod_bound(va as int, parent_size);
        vstd::arithmetic::div_mod::lemma_div_pos_is_pos(va as int, parent_size);
        assert(vaddr::<C>(parent) + vaddr_leading_part_spec::<C>(va) == nat_align_down(
            va as nat,
            parent_size as nat,
        ));
        assert(vaddr::<C>(path) == vaddr::<C>(parent) + index * size);
        assert(index == pte_index_spec::<C>(va, level));
        assert(quotient == fanout * (va as int / parent_size) + index);
        assert(size * quotient == parent_size * (va as int / parent_size) + size * index)
            by (nonlinear_arith)
            requires
                quotient == fanout * (va as int / parent_size) + index,
                parent_size == size * fanout,
        ;
        lemma_mul_is_commutative(size, index);
    }
}

/// Sibling paths (same prefix, different last index) have disjoint VA ranges,
/// separated by at least the child page size.
///
/// Generic in `C` only so the proof can reach
/// `PageTableOwner<C>::lemma_vaddr_push_tail_eq`; the body does not depend
/// on `C`.
pub proof fn sibling_paths_disjoint<C: PageTableConfig>(
    prefix: TreePath<NR_ENTRIES>,
    j: int,
    k: int,
    size: usize,
)
    requires
        prefix.inv(),
        prefix.len() < C::NR_LEVELS,
        0 <= j,
        0 <= k,
        j < NR_ENTRIES,
        k < NR_ENTRIES,
        j != k,
        size == page_size::<C>((C::NR_LEVELS - prefix.len()) as PagingLevel),
    ensures
        vaddr::<C>(prefix.push_tail(j)) + size <= vaddr::<C>(prefix.push_tail(k)) || vaddr::<C>(
            prefix.push_tail(k),
        ) + size <= vaddr::<C>(prefix.push_tail(j)),
{
    C::lemma_paging_consts_properties();
    C::lemma_page_table_config_constant_properties();
    PageTableOwner::<C>::lemma_vaddr_push_tail_eq(prefix, j);
    PageTableOwner::<C>::lemma_vaddr_push_tail_eq(prefix, k);
    let s = size as int;
    let vp = vaddr::<C>(prefix) as int;
    let vj = vaddr::<C>(prefix.push_tail(j)) as int;
    let vk = vaddr::<C>(prefix.push_tail(k)) as int;
    if j < k {
        assert(vj + s <= vk) by (nonlinear_arith)
            requires
                vj == vp + j * s,
                vk == vp + k * s,
                j < k,
                s >= 0,
        ;
    } else {
        assert(vk + s <= vj) by (nonlinear_arith)
            requires
                vj == vp + j * s,
                vk == vp + k * s,
                k < j,
                s >= 0,
        ;
    }
}

impl<C: PageTableConfig, const L: usize> TreeNodeValue<L> for EntryOwner<C> {
    open spec fn la_inv(self, lv: nat) -> bool {
        self.is_node() ==> lv < L - 1
    }

    // PT-specific per-edge facts now live in `PageTableOwner::pt_inv` /
    // `CursorContinuation::pt_inv_children`.
    open spec fn rel_children(self, i: int, child: Option<Self>) -> bool {
        true
    }
}

pub const INC_LEVELS: usize = MAX_NR_LEVELS + 1;

/// `OwnerSubtree` is a [`TreeNode`] containing `EntryOwner`s.
/// Nodes follow `tree_level_for::<C>`; entries at depth `C::NR_LEVELS` are terminal.
/// Storage capacity is `INC_LEVELS`.
pub type OwnerSubtree<C> = TreeNode<EntryOwner<C>, NR_ENTRIES, INC_LEVELS>;

/// Converts a paging level to its depth from the configured root.
pub open spec fn tree_level_for<C: PageTableConfig>(level: PagingLevel) -> int {
    C::NR_LEVELS - level
}

/// Specifies that `owner` is the ghost owner of a newly allocated empty page table node.
/// Captures the structural post-conditions of `PageTableNode::alloc`.
///
/// The `level` parameter is the **NODE level** (i.e., the PT level of the
/// freshly-allocated PT itself). The entry-side `parent_level` is one above
/// (`level + 1`). This convention is internally consistent with `NodeOwner::inv`
/// (which requires `1 <= level <= C::NR_LEVELS`) for any `level` in `[1, C::NR_LEVELS-1]`,
/// unlike the prior convention where `alloc(1)` was unsatisfiable.
pub open spec fn allocated_empty_node_owner<C: PageTableConfig>(
    owner: OwnerSubtree<C>,
    level: PagingLevel,
) -> bool {
    &&& owner.inv()
    &&& owner.value().is_node()
    &&& owner.value().path == TreePath::<NR_ENTRIES>::new(Seq::empty())
    &&& owner.value().parent_level == (level + 1) as PagingLevel
    &&& owner.value().node().level()
        == level
    // The fresh subtree's ghost-tree depth. Lets `alloc_if_none` discharge
    // `final(owner).inv()`'s `child.level == self.level + 1`: the grafted
    // children sit at `new_node.level + 1`, which must match the cursor entry's
    // depth + 1.
    &&& owner.level() == tree_level_for::<C>(level)
    &&& owner.value().node().inv()
    &&& !owner.value().node().ptes().all(
        |child: C::E| child.is_present(),
    )
    // Nor does any slot hold a child-node token or a frame permission (as `PageTablePageMeta::new`
    // establishes for the lock bundle's half of the slot snapshots).
    &&& forall|i: int|
        0 <= i < NR_ENTRIES ==> (#[trigger] owner.value().node().slot_view@[i]) == (
        crate::specs::mm::frame::meta_owners::SlotSnapshot { node: None, frame: None })
    &&& forall|i: int|
        0 <= i < NR_ENTRIES ==> {
            &&& #[trigger] owner.has_child(i)
            &&& owner.child(i).value().is_absent()
            &&& owner.child(i).value().inv()
            &&& owner.child(i).value().path == owner.value().path.push_tail(i)
        }
    &&& forall|i: int|
        #![auto]
        0 <= i < NR_ENTRIES ==> owner.child(i).value().match_pte(
            owner.value().node().ptes()[i],
            owner.child(i).value().parent_level,
        )
    &&& forall|i: int|
        #![auto]
        0 <= i < NR_ENTRIES ==> owner.child(i).value().parent_level
            == owner.value().node().level()
    // The freshly-allocated PT node is zero-filled, so every PTE in
    // `ptes()` is the absent PTE. (Stronger than the existing
    // "not all are present" clause; needed by `split_if_mapped_huge`'s
    // loop invariant which inspects each slot's PTE.)
    &&& forall|j: int|
        0 <= j < NR_ENTRIES ==> #[trigger] owner.value().node().ptes()[j] == C::E::new_absent()
}

/// Grandchildren of a freshly-allocated PT node are all `None`. The absent
/// children come from `OwnerSubtree::tracked_new_val` (see
/// `vstd_extra::ghost_tree`), which initializes `children = Seq::new(N, |_| None)`.
/// Kept as a separate predicate (rather than folded into
/// `allocated_empty_node_owner`) to avoid SMT trigger pressure at every
/// `allocated_empty_node_owner` reference; threaded through
/// `PageTableNode::alloc` and `alloc_if_none` only where it's actually needed.
pub open spec fn allocated_empty_node_grandchildren_none<C: PageTableConfig>(
    owner: OwnerSubtree<C>,
) -> bool {
    forall|i: int, j: int|
        0 <= i < NR_ENTRIES && 0 <= j < NR_ENTRIES ==> !#[trigger] owner.child(i).has_child(j)
}

proof fn tracked_rebase_freshly_allocated_children_at<C: PageTableConfig>(
    tracked owner: &mut OwnerSubtree<C>,
    new_path: TreePath<NR_ENTRIES>,
    i: usize,
)
    requires
        i <= NR_ENTRIES,
        old(owner).inv(),
        old(owner).children().len() == NR_ENTRIES,
        new_path.inv(),
        forall|j: int| i <= j < NR_ENTRIES ==> (#[trigger] old(owner).children()[j]) is Some,
    ensures
        final(owner).inv(),
        final(owner).value() == old(owner).value(),
        final(owner).level() == old(owner).level(),
        final(owner).children().len() == NR_ENTRIES,
        forall|j: int|
            0 <= j < i ==> (#[trigger] final(owner).children()[j]) == old(owner).children()[j],
        forall|j: int|
            i <= j < NR_ENTRIES ==> {
                let c_old = old(owner).child(j);
                let c_new = (#[trigger] final(owner).children()[j])->0;
                &&& final(owner).has_child(j)
                &&& c_new.value() == EntryOwner { path: new_path.push_tail(j), ..c_old.value() }
                &&& c_new.level() == c_old.level()
                &&& c_new.children() == c_old.children()
                &&& c_new.value().is_absent() == c_old.value().is_absent()
            },
    decreases NR_ENTRIES - i,
{
    if i < NR_ENTRIES {
        {
            let tracked child = owner.tracked_borrow_mut_child(i as int);
            let before = *child;
            assert(before.inv());
            {
                let tracked child_value = child.tracked_borrow_mut_value();
                child_value.path = new_path.push_tail(i as int);
            }
            assert(child.value().inv());
            assert(child.inv_node());
            assert(child.inv_children());
            assert forall|j: int|
                0 <= j < NR_ENTRIES && (#[trigger] child.children()[j]) is Some implies child.child(
                j,
            ).inv() by {
                assert(before.child(j).inv());
            };
            assert(child.inv());
        }
        assert(owner.inv());
        tracked_rebase_freshly_allocated_children_at(owner, new_path, (i + 1) as usize);
    }
}

/// Rebases the children of a freshly-allocated PT node onto a new path.
///
/// `PageTableNode::alloc` produces an `allocated_empty_node_owner` whose
/// `value.path == empty`, so its children's paths are `empty.push_tail(i)
/// == [i]`. When `alloc_if_none` plugs that subtree into the cursor at a
/// non-empty path, it rewrites the parent's path but leaves children with
/// stale `[i]` paths. This helper walks the children seq and rewrites each
/// child's `value.path` to `new_path.push_tail(i)`, producing a subtree
/// whose `pt_edge_at(_, i)` clauses can be discharged.
pub proof fn tracked_rebase_freshly_allocated_children<C: PageTableConfig>(
    tracked owner: &mut OwnerSubtree<C>,
    new_path: TreePath<NR_ENTRIES>,
)
    requires
        old(owner).inv(),
        old(owner).children().len() == NR_ENTRIES,
        new_path.inv(),
        forall|i: int| 0 <= i < NR_ENTRIES ==> (#[trigger] old(owner).children()[i]) is Some,
    ensures
        final(owner).inv(),
        final(owner).value() == old(owner).value(),
        final(owner).level() == old(owner).level(),
        final(owner).children().len() == NR_ENTRIES,
        forall|i: int|
            0 <= i < NR_ENTRIES ==> {
                let c_old = old(owner).child(i);
                let c_new = (#[trigger] final(owner).children()[i])->0;
                &&& final(owner).has_child(i)
                &&& c_new.value() == EntryOwner { path: new_path.push_tail(i), ..c_old.value() }
                &&& c_new.level() == c_old.level()
                &&& c_new.children() == c_old.children()
                &&& c_new.value().is_absent() == c_old.value().is_absent()
            },
        allocated_empty_node_grandchildren_none(*old(owner))
            ==> allocated_empty_node_grandchildren_none(*final(owner)),
{
    tracked_rebase_freshly_allocated_children_at(owner, new_path, 0);
    if allocated_empty_node_grandchildren_none(*old(owner)) {
        assert forall|i: int, j: int|
            0 <= i < NR_ENTRIES && 0 <= j < NR_ENTRIES implies !#[trigger] owner.child(i).has_child(
            j,
        ) by {
            assert(!old(owner).child(i).has_child(j));
            assert(owner.child(i).children() == old(owner).child(i).children());
        };
    }
}

/// `subtree_satisfies` for a freshly-allocated node grafted into the cursor:
/// every child is a `new_val`-shaped node (all grandchildren `None`), so each
/// child's `subtree_satisfies` reduces to `f` at that child
/// (`lemma_new_val_subtree_satisfies`). Combined with `f` at the root node, this
/// discharges the whole one-level subtree. Used by `alloc_if_none` for the
/// `node_unlocked_except` / `metaregion_sound_pred` / `path_tracked_pred`
/// predicates over the fresh node (all of which hold trivially at the absent
/// children).
pub proof fn lemma_fresh_node_subtree_satisfies<C: PageTableConfig>(
    node: OwnerSubtree<C>,
    path: TreePath<NR_ENTRIES>,
    f: spec_fn(EntryOwner<C>, TreePath<NR_ENTRIES>) -> bool,
)
    requires
        node.inv(),
        node.level() < C::NR_LEVELS,
        f(node.value(), path),
        forall|i: int| 0 <= i < NR_ENTRIES ==> #[trigger] node.has_child(i),
        forall|i: int, j: int|
            0 <= i < NR_ENTRIES && 0 <= j < NR_ENTRIES ==> !#[trigger] node.child(i).has_child(j),
        forall|i: int|
            0 <= i < NR_ENTRIES ==> #[trigger] f(node.child(i).value(), path.push_tail(i)),
    ensures
        node.subtree_satisfies(path, f),
{
    assert forall|i: int|
        0 <= i < node.children().len() && #[trigger] node.has_child(i) implies node.child(
        i,
    ).subtree_satisfies(path.push_tail(i), f) by {
        assert(node.child(i).inv());
    };
}

/// # Verification Design
/// `PageTableOwner` is a wrapper around [`OwnerSubtree`], which is a [`TreeNode`].
/// in a tree of [`EntryOwner`]s. In turn, `EntryOwner` carries a enum that may be a
/// [`FrameEntryOwner`] if the entry is a leaf node that maps a frame, or a [`NodeOwner`] if
/// the entry is a sub-table. The root of the top-level page table owner should always be
/// a `NodeOwner`.
pub tracked struct PageTableOwner<C: PageTableConfig>(pub OwnerSubtree<C>);

impl<C: PageTableConfig> PageTableOwner<C> {
    /// Resolves the actual leaf owner, retaining its tracked/untracked identity.
    #[verifier::opaque]
    pub open spec fn query_leaf(self, va: Vaddr) -> Option<EntryOwner<C>>
        decreases INC_LEVELS - self.0.level(),
        when self.0.inv()
    {
        if self.0.value().is_frame() {
            Some(self.0.value())
        } else if self.0.value().is_node() && self.0.level() < INC_LEVELS - 1 {
            let idx = pte_index_spec::<C>(va, self.0.value().node().level());
            if 0 <= idx < NR_ENTRIES && self.0.has_child(idx as int) {
                PageTableOwner(self.0.child(idx as int)).query_leaf(va)
            } else {
                None
            }
        } else {
            None
        }
    }

    /// Per-edge constraint between a node-parent and its child at index `i`.
    pub open spec fn pt_edge_at(parent: OwnerSubtree<C>, i: int) -> bool {
        &&& parent.has_child(i)
        &&& parent.child(i).value().is_node() ==> parent.child(i).value().node_permission is Some
        &&& parent.child(i).value().slot_snapshot() == parent.value().node().slot_view@[i]
        &&& parent.child(i).value().path.len() == parent.value().node().tree_level
            + 1
        // The child either matches its PTE as an owned node/frame/absent
        // entry, OR — only at the top level (`level == C::NR_LEVELS`, e.g. a user
        // PT's shared kernel-half slots) — is a `borrowed` (translation-only)
        // entry whose PTE is a present non-leaf node-PTE pointing at a sub-tree
        // owned by another config. Borrowed children contribute nothing to
        // `view_rec`. The top-level guard keeps deeper consumers on pure
        // `match_pte`, so borrowing never appears below the root.
        &&& (parent.child(i).value().match_pte(
            parent.value().node().ptes()[i],
            parent.value().node().level(),
        ) || (parent.value().node().level() == C::NR_LEVELS && leading_bits_spec::<C>() == 0
            && parent.child(i).value().borrowed_match_pte(
            parent.value().node().ptes()[i],
            parent.value().node().level(),
        )))
        &&& parent.child(i).value().path == parent.value().path.push_tail(i)
        &&& parent.child(i).value().parent_level == parent.value().node().level()
    }

    /// Depth-indexed PT-specific per-edge invariant. `depth` is a manifest
    /// fuel counter that decreases at each recursive call, so termination
    /// doesn't depend on tree structure.
    #[verifier::opaque]
    pub open spec fn pt_inv_at_depth(self, depth: nat) -> bool
        decreases depth,
    {
        if depth == 0 {
            true
        } else if self.0.value().is_node() {
            forall|i: int|
                #![trigger self.0.has_child(i)]
                0 <= i < NR_ENTRIES && self.0.has_child(i) ==> Self::pt_edge_at(self.0, i)
                    && PageTableOwner(self.0.child(i)).pt_inv_at_depth((depth - 1) as nat)
        } else {
            forall|i: int|
                #![trigger self.0.has_child(i)]
                0 <= i < NR_ENTRIES ==> !self.0.has_child(i)
        }
    }

    /// [`Self::pt_inv`] reads a subtree's root only through its node and path,
    /// so a root that agrees on those, over the same children, keeps it.
    pub proof fn lemma_pt_inv_root_value(t0: OwnerSubtree<C>, t1: OwnerSubtree<C>)
        requires
            Self(t0).pt_inv(),
            Self(t0).pt_complete(),
            t1.inv(),
            t1.level() == t0.level(),
            t1.children() == t0.children(),
            t1.value().is_node() == t0.value().is_node(),
            t1.value().is_node() ==> t1.value().node() == t0.value().node(),
            t1.value().path == t0.value().path,
        ensures
            Self(t1).pt_inv(),
            Self(t1).pt_complete(),
    {
        let depth = (INC_LEVELS - t1.level()) as nat;
        if t0.value().is_node() {
            // Triggered on `child` too: unfolding `t1`'s invariant mentions
            // `has_child` only inside `pt_edge_at`.
            assert forall|i: int|
                #![trigger t1.has_child(i)]
                #![trigger t1.child(i)]
                0 <= i < NR_ENTRIES implies Self::pt_edge_at(t1, i) && PageTableOwner(
                t1.child(i),
            ).pt_inv_at_depth((depth - 1) as nat) by {
                Self(t0).pt_inv_unroll(i);
                assert(t0.has_child(i));
                assert(t1.child(i) == t0.child(i));
                assert(t0.child(i).level() == t0.level() + 1);
            }
        } else {
            assert forall|i: int|
                #![trigger t1.has_child(i)]
                0 <= i < NR_ENTRIES implies !t1.has_child(i) by {
                Self(t0).pt_inv_non_node(i);
            }
        }
        if t0.value().is_node() {
            assert(depth > 0);
            assert forall|i: int|
                #![trigger t1.has_child(i)]
                0 <= i < NR_ENTRIES implies t1.has_child(i) && PageTableOwner(
                t1.child(i),
            ).pt_complete_at((depth - 1) as nat) by {
                assert(t1.has_child(i) == t0.has_child(i));
                assert(t1.child(i) == t0.child(i));
            }
        } else {
            Self(t1).lemma_non_node_pt_complete_at(depth);
        }
        // Unfold `t1` after establishing the opaque child invariants.
        reveal(PageTableOwner::pt_inv_at_depth);
    }

    /// Every slot of every node below `self` is actually here: nothing has
    /// been lent out.
    pub open spec fn pt_complete_at(self, depth: nat) -> bool
        decreases depth,
    {
        if depth == 0 {
            true
        } else if self.0.value().is_node() {
            forall|i: int|
                #![trigger self.0.has_child(i)]
                0 <= i < NR_ENTRIES ==> self.0.has_child(i) && PageTableOwner(
                    self.0.child(i),
                ).pt_complete_at((depth - 1) as nat)
        } else {
            true
        }
    }

    /// [`Self::pt_complete_at`] over this subtree.
    pub open spec fn pt_complete(self) -> bool {
        self.pt_complete_at((INC_LEVELS - self.0.level()) as nat)
    }

    /// A subtree that is not a node is trivially complete.
    pub proof fn lemma_non_node_pt_complete_at(self, depth: nat)
        requires
            !self.0.value().is_node(),
        ensures
            self.pt_complete_at(depth),
    {
    }

    /// PT-specific tree invariant. Wraps `self.0.inv()` (the ghost
    /// tree's structural invariants) and adds path identity, `match_pte`,
    /// `parent_level`, "nodes have all children Some", and "non-nodes
    /// have all children None" recursively via `pt_inv_at_depth`.
    pub open spec fn pt_inv(self) -> bool {
        &&& self.0.inv()
        &&& self.pt_inv_at_depth((INC_LEVELS - self.0.level()) as nat)
    }

    /// [`Self::pt_inv_unroll`] for a slot that is known to be present,
    /// without requiring that every slot is. This is the form a holder of a
    /// tree with something lent out can use.
    #[verifier::spinoff_prover]
    pub proof fn pt_inv_unroll_present(self, i: int)
        requires
            self.pt_inv(),
            self.0.value().is_node(),
            0 <= i < NR_ENTRIES,
            self.0.has_child(i),
        ensures
            Self::pt_edge_at(self.0, i),
            PageTableOwner(self.0.child(i)).pt_inv(),
    {
        reveal(PageTableOwner::pt_inv_at_depth);
        let depth = (INC_LEVELS - self.0.level()) as nat;
        assert(<EntryOwner<C> as TreeNodeValue<INC_LEVELS>>::la_inv(
            self.0.value(),
            self.0.level(),
        ));
        assert(self.0.inv_children());
        assert(self.0.level() < INC_LEVELS - 1);
        assert(self.0.child(i).level() == self.0.level() + 1);
    }

    #[verifier::spinoff_prover]
    pub proof fn pt_inv_unroll(self, i: int)
        requires
            self.pt_inv(),
            self.pt_complete(),
            self.0.value().is_node(),
            0 <= i < NR_ENTRIES,
        ensures
            Self::pt_edge_at(self.0, i),
            PageTableOwner(self.0.child(i)).pt_inv(),
            PageTableOwner(self.0.child(i)).pt_complete(),
    {
        // la_inv + is_node() gives tree_level < L-1, so depth > 0 and the
        // node branch of pt_inv_at_depth fires.
        reveal(PageTableOwner::pt_inv_at_depth);
        let depth = (INC_LEVELS - self.0.level()) as nat;
        assert(<EntryOwner<C> as TreeNodeValue<INC_LEVELS>>::la_inv(
            self.0.value(),
            self.0.level(),
        ));
        assert(self.0.inv_children());
        assert(self.0.level() < INC_LEVELS - 1);
        assert(self.0.has_child(i));
        assert(self.0.child(i).level() == self.0.level() + 1);
    }

    /// Hands the subtree at slot `i` to another holder.
    pub proof fn tracked_lend_child(tracked t: OwnerSubtree<C>, i: int) -> (tracked res: (
        OwnerSubtree<C>,
        OwnerSubtree<C>,
    ))
        requires
            PageTableOwner(t).pt_inv(),
            PageTableOwner(t).pt_complete(),
            t.value().is_node(),
            0 <= i < NR_ENTRIES,
        ensures
            res.0 == t.remove(i),
            res.1 == t.child(i),
            !res.0.has_child(i),
            PageTableOwner(res.0).pt_inv(),
            PageTableOwner(res.1).pt_inv(),
            PageTableOwner(res.1).pt_complete(),
    {
        let ghost t0 = t;
        let ghost lv = t.level();
        let ghost depth = (INC_LEVELS - lv) as nat;
        PageTableOwner(t).pt_inv_unroll(i);
        let tracked (value, mut children) = t.tracked_into_parts();
        let tracked child = children.tracked_remove(i).tracked_unwrap();
        children.tracked_insert(i, None);
        assert(children =~= t0.children().update(i, None));
        let tracked rest = OwnerSubtree::<C>::tracked_new(value, lv, children);
        assert(rest == t0.remove(i));
        assert(rest.inv());
        assert(rest.value() == t0.value());
        assert(rest.value().is_node());
        assert(depth > 0);
        assert forall|j: int|
            #![trigger rest.has_child(j)]
            0 <= j < NR_ENTRIES && rest.has_child(j) implies Self::pt_edge_at(rest, j)
            && PageTableOwner(rest.child(j)).pt_inv_at_depth((depth - 1) as nat) by {
            assert(j != i);
            assert(rest.child(j) == t0.child(j));
            PageTableOwner(t0).pt_inv_unroll(j);
        }
        reveal(PageTableOwner::pt_inv_at_depth);
        (rest, child)
    }

    /// Puts a lent-out subtree back at slot `i`, the inverse of
    /// [`Self::tracked_lend_child`].
    pub proof fn tracked_return_child(
        tracked rest: OwnerSubtree<C>,
        i: int,
        tracked child: OwnerSubtree<C>,
    ) -> (tracked res: OwnerSubtree<C>)
        requires
            PageTableOwner(rest).pt_inv(),
            PageTableOwner(child).pt_inv(),
            PageTableOwner(child).pt_complete(),
            rest.value().is_node(),
            0 <= i < NR_ENTRIES,
            !rest.has_child(i),
            child.level() == rest.level() + 1,
            Self::pt_edge_at(rest.insert(i, child), i),
        ensures
            res == rest.insert(i, child),
            PageTableOwner(res).pt_inv(),
    {
        let ghost r0 = rest;
        let ghost lv = rest.level();
        let ghost depth = (INC_LEVELS - lv) as nat;
        let ghost old_children = rest.children();
        let tracked (value, mut children) = rest.tracked_into_parts();
        let tracked _ = children.tracked_remove(i);
        children.tracked_insert(i, Some(child));
        assert(children =~= old_children.update(i, Some(child)));
        let tracked res = OwnerSubtree::<C>::tracked_new(value, lv, children);
        assert(res == r0.insert(i, child));
        assert(res.value() == r0.value());
        assert(res.value().is_node());
        assert(depth > 0);
        assert(res.inv());
        assert forall|j: int|
            #![trigger res.has_child(j)]
            0 <= j < NR_ENTRIES && res.has_child(j) implies Self::pt_edge_at(res, j)
            && PageTableOwner(res.child(j)).pt_inv_at_depth((depth - 1) as nat) by {
            if j != i {
                assert(res.child(j) == r0.child(j));
                PageTableOwner(r0).pt_inv_unroll_present(j);
            }
        }
        reveal(PageTableOwner::pt_inv_at_depth);
        res
    }

    pub proof fn pt_inv_non_node(self, i: int)
        requires
            self.pt_inv(),
            self.pt_complete(),
            !self.0.value().is_node(),
            0 <= i < NR_ENTRIES,
        ensures
            !self.0.has_child(i),
    {
        reveal(PageTableOwner::pt_inv_at_depth);
    }

    /// `pt_inv_at_depth(depth)` for a non-node subtree whose grandchildren are
    /// all `None`.
    pub proof fn lemma_non_node_pt_inv_at_depth(self, depth: nat)
        requires
            !self.0.value().is_node(),
            forall|j: int| 0 <= j < NR_ENTRIES ==> !#[trigger] self.0.has_child(j),
        ensures
            self.pt_inv_at_depth(depth),
        decreases depth,
    {
        reveal(PageTableOwner::pt_inv_at_depth);
    }

    /// A node whose every slot holds a present non-node child is complete.
    pub proof fn lemma_node_of_leaves_pt_complete(owner: OwnerSubtree<C>, depth: nat)
        requires
            owner.value().is_node(),
            depth > 0,
            forall|i: int|
                0 <= i < NR_ENTRIES ==> #[trigger] owner.has_child(i) && !owner.child(
                    i,
                ).value().is_node(),
        ensures
            PageTableOwner(owner).pt_complete_at(depth),
    {
        // Fuel 2 lets each child's `pt_complete_at` unfold to its non-node
        // case; the quantifier is phrased over the definition's own terms so
        // its trigger matches the unfolded body.
        reveal_with_fuel(PageTableOwner::pt_complete_at, 2);
        assert forall|i: int|
            #![trigger PageTableOwner(owner).0.has_child(i)]
            0 <= i < NR_ENTRIES implies PageTableOwner(owner).0.has_child(i) && !PageTableOwner(
                owner,
            ).0.child(i).value().is_node() by {
            assert(owner.has_child(i));
        }
    }

    /// A fresh node with correctly rebased absent or frame children satisfies `pt_inv`.
    #[verifier::spinoff_prover]
    pub proof fn lemma_fresh_node_pt_inv(owner: OwnerSubtree<C>)
        requires
            owner.inv(),
            owner.value().is_node(),
            owner.children().len() == NR_ENTRIES,
            forall|i: int|
                0 <= i < NR_ENTRIES ==> {
                    &&& #[trigger] owner.has_child(i)
                    &&& !owner.child(i).value().is_node()
                    &&& owner.child(i).value().path.len() == owner.value().node().tree_level + 1
                    &&& owner.child(i).value().match_pte(
                        owner.value().node().ptes()[i],
                        owner.value().node().level(),
                    )
                    &&& owner.child(i).value().path == owner.value().path.push_tail(i)
                    &&& owner.child(i).value().parent_level == owner.value().node().level()
                },
            allocated_empty_node_grandchildren_none(owner),
            // No slot holds a child-node token or a frame permission: the
            // children are not nodes, and frames among them are untracked.
            forall|i: int|
                0 <= i < NR_ENTRIES && #[trigger] owner.child(i).value().is_frame() ==> owner.child(
                    i,
                ).value().frame_permission() is None,
            forall|i: int|
                0 <= i < NR_ENTRIES ==> (#[trigger] owner.value().node().slot_view@[i]) == (
                crate::specs::mm::frame::meta_owners::SlotSnapshot { node: None, frame: None }),
        ensures
            PageTableOwner(owner).pt_inv(),
            PageTableOwner(owner).pt_complete(),
    {
        C::lemma_paging_consts_properties();
        let depth = (INC_LEVELS - owner.level()) as nat;
        // Nothing is lent out: every slot is here, and a non-node child is
        // complete for free.
        assert(depth > 0);
        Self::lemma_node_of_leaves_pt_complete(owner, depth);
        let parent = PageTableOwner(owner);
        reveal_with_fuel(PageTableOwner::pt_inv_at_depth, 2);
        if !parent.pt_inv_at_depth(depth) {
            let i = choose|i: int|
                0 <= i < NR_ENTRIES && !(#[trigger] Self::pt_edge_at(owner, i) && PageTableOwner(
                    owner.child(i),
                ).pt_inv_at_depth((depth - 1) as nat));
            assert(owner.has_child(i));
            // A non-node, untracked entry claims nothing, as its slot records.
            assert(owner.child(i).inv());
            assert(owner.child(i).value().inv());
            assert(owner.value().node().slot_view@[i] == (
            crate::specs::mm::frame::meta_owners::SlotSnapshot { node: None, frame: None }));
            PageTableOwner(owner.child(i)).lemma_non_node_pt_inv_at_depth((depth - 1) as nat);
            assert(Self::pt_edge_at(owner, i));
        }
    }

    /// The frames produced by a huge-page split have exactly the split mapping view.
    pub proof fn lemma_split_node_view(self, old: Self)
        requires
            self.0.inv(),
            old.0.inv(),
            self.0.value().is_node(),
            old.0.value().is_frame(),
            self.0.value().path == old.0.value().path,
            old.0.value().path.len() == old.0.level(),
            old.0.level() + old.0.value().parent_level == C::NR_LEVELS + 1,
            1 < old.0.value().parent_level <= C::NR_LEVELS,
            forall|i: int|
                0 <= i < NR_ENTRIES ==> {
                    let child = self.0.child(i).value();
                    &&& #[trigger] self.0.has_child(i)
                    &&& child.is_frame()
                    &&& child.path == old.0.value().path.push_tail(i)
                    &&& child.parent_level == old.0.value().parent_level - 1
                    &&& child.frame().prop == old.0.value().frame().prop
                    &&& child.frame().mapped_pa == old.0.value().frame().mapped_pa + i
                        * page_size::<C>((old.0.value().parent_level - 1) as PagingLevel)
                },
        ensures
            self.view_rec(self.0.value().path) == Set::<int>::range(0, NR_ENTRIES as int).map(
                |i: int|
                    CursorView::<C>::split_index(
                        old.view_rec(old.0.value().path).choose(),
                        page_size::<C>((old.0.value().parent_level - 1) as PagingLevel),
                        i as usize,
                    ),
            ),
    {
        let path = old.0.value().path;
        let level = old.0.value().parent_level;
        let size = page_size::<C>((level - 1) as PagingLevel);
        let huge = Mapping {
            va_range: vaddr_of::<C>(path) as int..vaddr_of::<C>(path) + page_size::<C>(level),
            pa_range: old.0.value().frame().mapped_pa..(old.0.value().frame().mapped_pa
                + page_size::<C>(level)) as usize,
            page_size: page_size::<C>(level),
            property: old.0.value().frame().prop,
        };
        assert(old.view_rec(path) == set![huge]);
        lemma_set_choose_len(set![huge]);
        assert(old.view_rec(path).choose() == huge);
        let pieces = Set::<int>::range(0, NR_ENTRIES as int).map(
            |i: int| CursorView::<C>::split_index(huge, size, i as usize),
        );
        self.lemma_view_rec_contains(path);
        assert forall|i: int| 0 <= i < NR_ENTRIES implies #[trigger] PageTableOwner(
            self.0.child(i),
        ).view_rec(path.push_tail(i))
            == set![CursorView::<C>::split_index(huge, size, i as usize)] by {
            assert(self.0.has_child(i));
            assert(self.0.child(i).inv());
            assert(self.0.child(i).value().is_frame());
            Self::lemma_vaddr_push_tail_eq(path, i);
            lemma_vaddr_of_eq_int::<C>(path);
            lemma_vaddr_of_eq_int::<C>(path.push_tail(i));
            assert(vaddr_of::<C>(path.push_tail(i)) == vaddr_of::<C>(path) + i * size);
            vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(size as int, i, 1);
            let child = self.0.child(i);
            let piece = CursorView::<C>::split_index(huge, size, i as usize);
            assert(child.value().path == path.push_tail(i));
            assert(child.value().frame().mapped_pa == huge.pa_range.start + i * size);
            let child_mapping = Mapping {
                va_range: vaddr_of::<C>(path.push_tail(i)) as int..vaddr_of::<C>(path.push_tail(i))
                    + size,
                pa_range: child.value().frame().mapped_pa..(child.value().frame().mapped_pa
                    + size) as usize,
                page_size: size,
                property: child.value().frame().prop,
            };
            assert(PageTableOwner(child).view_rec(path.push_tail(i)) == set![child_mapping]);
        };
        assert forall|m: Mapping|
            self.view_rec(path).contains(m) implies #[trigger] pieces.contains(m) by {
            let i = self.view_rec_contains_choose(path, m);
            assert(self.0.has_child(i));
            assert(m == CursorView::<C>::split_index(huge, size, i as usize));
            assert(Set::<int>::range(0, NR_ENTRIES as int).contains(i));
            assert(pieces.contains(CursorView::<C>::split_index(huge, size, i as usize)));
        };
        assert forall|m: Mapping| #[trigger] pieces.contains(m) implies self.view_rec(
            path,
        ).contains(m) by {
            let i = choose|i: int|
                0 <= i < NR_ENTRIES && m == #[trigger] CursorView::<C>::split_index(
                    huge,
                    size,
                    i as usize,
                );
            assert(self.0.has_child(i));
            assert(PageTableOwner(self.0.child(i)).view_rec(path.push_tail(i)).contains(m));
            self.lemma_view_rec_contains_intro(path, m, i);
        };
    }

    pub open spec fn view_rec_node_children(self, path: TreePath<NR_ENTRIES>) -> Seq<Set<Mapping>>
        decreases C::NR_LEVELS + 1 - path.len(), 0nat,
        when self.0.inv() && path.len() < C::NR_LEVELS
    {
        self.0.children().map(
            |i, child: Option<OwnerSubtree<C>>|
                if child is Some {
                    PageTableOwner(child->0).view_rec(path.push_tail(i))
                } else {
                    Set::empty()
                },
        )
    }

    pub open spec fn view_rec(self, path: TreePath<NR_ENTRIES>) -> Set<Mapping>
        decreases C::NR_LEVELS + 1 - path.len(), 1nat,
        when self.0.inv() && path.len() <= C::NR_LEVELS
    {
        if self.0.value().is_frame() {
            let va = vaddr_of::<C>(path);
            let pt_level = C::NR_LEVELS + 1 - path.len();
            let page_size = page_size::<C>(pt_level as PagingLevel);

            set![Mapping {
                va_range: Range { start: va as int, end: va + page_size },
                pa_range: Range {
                    start: self.0.value().frame().mapped_pa,
                    end: (self.0.value().frame().mapped_pa + page_size) as Paddr,
                },
                page_size: page_size,
                property: self.0.value().frame().prop,
            }]
        } else if self.0.value().is_node() && path.len() < C::NR_LEVELS {
            self.view_rec_node_children(path).to_set().flatten()
        } else {
            set![]
        }
    }

    pub broadcast proof fn lemma_view_rec_contains_intro(
        self,
        path: TreePath<NR_ENTRIES>,
        m: Mapping,
        i: int,
    )
        requires
            self.0.inv(),
            path.len() < C::NR_LEVELS,
            self.0.value().is_node(),
            0 <= i < self.0.children().len(),
            self.0.has_child(i),
            #[trigger] PageTableOwner(self.0.children()[i]->0).view_rec(path.push_tail(i)).contains(
                m,
            ),
        ensures
            self.view_rec(path).contains(m),
    {
        broadcast use group_seq_properties;

        let mapped = self.view_rec_node_children(path);
        assert(mapped.to_set().contains(mapped[i]));
    }

    pub broadcast proof fn lemma_view_rec_contains(self, path: TreePath<NR_ENTRIES>)
        requires
            self.0.inv(),
            path.len() < C::NR_LEVELS,
            self.0.value().is_node(),
        ensures
            #![trigger self.view_rec(path)]
            forall|m: Mapping|
                #![trigger self.view_rec(path).contains(m)]
                self.view_rec(path).contains(m) ==> exists|i: int|
                    #![trigger self.0.children()[i]]
                    0 <= i < self.0.children().len() && self.0.children()[i] is Some
                        && PageTableOwner(self.0.children()[i]->0).view_rec(
                        path.push_tail(i),
                    ).contains(m),
    {
        broadcast use group_seq_properties;

    }

    pub proof fn view_rec_contains_choose(self, path: TreePath<NR_ENTRIES>, m: Mapping) -> (i: int)
        requires
            self.0.inv(),
            path.len() < C::NR_LEVELS,
            self.view_rec(path).contains(m),
            self.0.value().is_node(),
        ensures
            0 <= i < self.0.children().len() && self.0.children()[i] is Some && PageTableOwner(
                self.0.children()[i]->0,
            ).view_rec(path.push_tail(i)).contains(m),
    {
        broadcast use PageTableOwner::group_lemmas;

        choose|i: int|
            #![auto]
            0 <= i < self.0.children().len() && self.0.children()[i] is Some && PageTableOwner(
                self.0.children()[i].unwrap(),
            ).view_rec(path.push_tail(i)).contains(m)
    }

    /// Appending an index advances the VA by the entry size at that depth.
    pub proof fn lemma_vaddr_push_tail_eq(path: TreePath<NR_ENTRIES>, i: int)
        requires
            path.inv(),
            path.len() < C::NR_LEVELS,
            0 <= i < NR_ENTRIES,
        ensures
            vaddr::<C>(path.push_tail(i)) == vaddr::<C>(path) + i * page_size::<C>(
                (C::NR_LEVELS - path.len()) as PagingLevel,
            ),
            vaddr::<C>(path) + (i + 1) * page_size::<C>((C::NR_LEVELS - path.len()) as PagingLevel)
                <= usize::MAX,
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        broadcast use {
            TreePath::lemma_push_tail_len,
            TreePath::lemma_push_tail_preserves_inv,
            TreePath::lemma_index_satisfies_elem_inv,
        };

        let pt = path.push_tail(i);
        lemma_rec_vaddr_push_tail::<C>(path, i, 0);
        lemma_rec_vaddr_suffix_bound::<C>(pt, 0);
        let entry_size = page_size::<C>((C::NR_LEVELS - path.len()) as PagingLevel) as int;
        assert(vaddr::<C>(path) + (i + 1) * entry_size == vaddr::<C>(pt) + entry_size)
            by (nonlinear_arith)
            requires
                vaddr::<C>(pt) == vaddr::<C>(path) + i * entry_size,
        ;
    }

    pub proof fn lemma_view_rec_vaddr_range(self, path: TreePath<NR_ENTRIES>, m: Mapping)
        requires
            self.pt_inv(),
            self.pt_complete(),
            path.inv(),
            path.len() <= C::NR_LEVELS,
            path.len() == self.0.level(),
            self.0.value().parent_level == (C::NR_LEVELS + 1 - self.0.level()) as PagingLevel,
            self.view_rec(path).contains(m),
        ensures
            vaddr_of::<C>(path) <= m.va_range.start,
            m.va_range.start < m.va_range.end,
            m.va_range.end <= vaddr_of::<C>(path) + page_size::<C>(
                (C::NR_LEVELS + 1 - path.len()) as PagingLevel,
            ),
        decreases C::NR_LEVELS + 1 - path.len(),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        broadcast use PageTableOwner::group_lemmas;

        lemma_page_size_spec_values::<C>();
        if self.0.value().is_frame() {
            let frame = self.0.value().frame();
            let pt_level = (C::NR_LEVELS + 1 - path.len()) as PagingLevel;
            let expected = Mapping {
                va_range: Range {
                    start: vaddr_of::<C>(path) as int,
                    end: vaddr_of::<C>(path) + page_size::<C>(pt_level),
                },
                pa_range: Range {
                    start: frame.mapped_pa,
                    end: (frame.mapped_pa + page_size::<C>(pt_level)) as Paddr,
                },
                page_size: page_size::<C>(pt_level),
                property: frame.prop,
            };
        } else if self.0.value().is_node() && path.len() < C::NR_LEVELS {
            let i = choose|i: int|
                #![trigger self.0.children()[i]]
                0 <= i < self.0.children().len() && self.0.children()[i] is Some && PageTableOwner(
                    self.0.children()[i].unwrap(),
                ).view_rec(path.push_tail(i)).contains(m);
            self.pt_inv_unroll(i);
            let child = PageTableOwner(self.0.children()[i].unwrap());
            child.lemma_view_rec_vaddr_range(path.push_tail(i), m);
            Self::lemma_vaddr_push_tail_eq(path, i);

            let child_ps = page_size::<C>((C::NR_LEVELS - path.len()) as PagingLevel) as int;
            assert((i + 1) * child_ps <= NR_ENTRIES * child_ps) by (nonlinear_arith)
                requires
                    0 <= i < NR_ENTRIES,
                    child_ps >= 0,
            ;
            lemma_vaddr_of_eq_int::<C>(path.push_tail(i));
            assert(i * child_ps + child_ps == (i + 1) * child_ps) by (nonlinear_arith);
        }
    }

    /// Bounds subtree mappings by their top-level slot and the configuration's
    /// upper-address contribution, using the configured top-level page size.
    pub proof fn lemma_view_rec_top_index_va_bound(
        self,
        path: TreePath<NR_ENTRIES>,
        m: Mapping,
        t: int,
    )
        requires
            self.pt_inv(),
            self.pt_complete(),
            path.inv(),
            1 <= path.len() <= C::NR_LEVELS,
            path.len() == self.0.level(),
            self.0.value().parent_level == (C::NR_LEVELS + 1 - self.0.level()) as PagingLevel,
            path[0] < t,
            self.view_rec(path).contains(m),
        ensures
            (path[0]) * page_size::<C>(C::NR_LEVELS) + page_table_coverage_start_spec::<C>()
                <= m.va_range.start,
            m.va_range.start < m.va_range.end,
            m.va_range.end <= t * page_size::<C>(C::NR_LEVELS) + page_table_coverage_start_spec::<
                C,
            >(),
    {
        self.lemma_view_rec_vaddr_range(path, m);
        lemma_vaddr_of_eq_int::<C>(path);
        lemma_vaddr_top_index_cell::<C>(path);
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        lemma_paging_layout_bits::<C>();
        lemma_page_size_is_pow2_pte_index_bit_offset::<C>(C::NR_LEVELS);
        lemma_page_size_spec_values::<C>();
        lemma_mul_inequality(path[0] + 1, t, page_size::<C>(C::NR_LEVELS) as int);
    }

    /// `pt_inv` (plus the root's recorded path) lifts to a full
    /// `path_correct_pred` tree predicate: every entry's `.path` field
    /// equals its structural position. This also applies to leaf/frame-rooted
    /// child subtrees of a cursor continuation.
    pub proof fn lemma_pt_inv_implies_path_correct(
        subtree: OwnerSubtree<C>,
        path: TreePath<NR_ENTRIES>,
    )
        requires
            PageTableOwner(subtree).pt_inv(),
            PageTableOwner(subtree).pt_complete(),
            subtree.value().path == path,
        ensures
            subtree.subtree_satisfies(path, Self::path_correct_pred()),
        decreases INC_LEVELS - subtree.level(),
    {
        // Root: path_correct_pred(value, path) == (value.path == path).
        if subtree.level() < INC_LEVELS - 1 {
            assert forall|i: int|
                0 <= i < subtree.children().len() && (
                #[trigger] subtree.children()[i]) is Some implies subtree.children()[i].unwrap().subtree_satisfies(
            path.push_tail(i), Self::path_correct_pred()) by {
                if subtree.value().is_node() {
                    PageTableOwner(subtree).pt_inv_unroll(i);
                    // pt_edge_at: child.value.path == subtree.value.path.push_tail(i)
                    Self::lemma_pt_inv_implies_path_correct(
                        subtree.children()[i].unwrap(),
                        path.push_tail(i),
                    );
                } else {
                    // Non-node ⟹ children all None, contradicts `is Some`.
                    PageTableOwner(subtree).pt_inv_non_node(i);
                }
            };
        }
    }

    /// Forward dual of [`Self::lemma_view_rec_vaddr_range`]: in a `pt_inv`,
    /// path-correct subtree whose mappings are all contained in
    /// `ambient`, if no mapping in `ambient` starts at
    /// `vaddr_of(removed_path)`, then no *frame* entry anywhere in the
    /// subtree carries `removed_path` as its path.  A frame entry at
    /// structural position `pos` contributes exactly one mapping starting
    /// at `vaddr_of(pos)`; path-correctness makes `pos == entry.path`, so
    /// a frame with `.path == removed_path` would force a mapping starting
    /// at `vaddr_of(removed_path)` into `ambient` — a contradiction.
    pub proof fn lemma_no_frame_with_path_rec(
        self,
        path: TreePath<NR_ENTRIES>,
        removed_path: TreePath<NR_ENTRIES>,
        ambient: Set<Mapping>,
    )
        requires
            self.pt_inv(),
            self.pt_complete(),
            path.inv(),
            path.len() <= C::NR_LEVELS,
            path.len() == self.0.level(),
            self.0.value().parent_level == (C::NR_LEVELS + 1 - self.0.level()) as PagingLevel,
            self.0.value().path == path,
            self.0.subtree_satisfies(path, Self::path_correct_pred()),
            forall|mm: Mapping|
                #![trigger self.view_rec(path).contains(mm)]
                self.view_rec(path).contains(mm) ==> ambient.contains(mm),
            forall|mm: Mapping|
                #![trigger ambient.contains(mm)]
                ambient.contains(mm) ==> mm.va_range.start != vaddr_of::<C>(removed_path),
        ensures
            self.0.subtree_satisfies(
                path,
                |e: EntryOwner<C>, _p: TreePath<NR_ENTRIES>|
                    e.is_frame() ==> e.path != removed_path,
            ),
        decreases C::NR_LEVELS + 1 - path.len(),
    {
        broadcast use PageTableOwner::group_lemmas;

        let g = |e: EntryOwner<C>, _p: TreePath<NR_ENTRIES>|
            e.is_frame() ==> e.path != removed_path;

        // Root entry satisfies `g`.
        if self.0.value().is_frame() {
            let frame = self.0.value().frame();
            let pt_level = (C::NR_LEVELS + 1 - path.len()) as PagingLevel;
            let expected = Mapping {
                va_range: Range {
                    start: vaddr_of::<C>(path) as int,
                    end: vaddr_of::<C>(path) + page_size::<C>(pt_level),
                },
                pa_range: Range {
                    start: frame.mapped_pa,
                    end: (frame.mapped_pa + page_size::<C>(pt_level)) as Paddr,
                },
                page_size: page_size::<C>(pt_level),
                property: frame.prop,
            };
            assert(self.view_rec(path).contains(expected));

        }
        if self.0.level() < INC_LEVELS - 1 {
            assert forall|i: int|
                0 <= i < self.0.children().len() && (
                #[trigger] self.0.children()[i]) is Some implies self.0.children()[i].unwrap().subtree_satisfies(
            path.push_tail(i), g) by {
                if self.0.value().is_node() {
                    self.pt_inv_unroll(i);
                    let child = PageTableOwner(self.0.children()[i].unwrap());
                    // child.view_rec ⊆ self.view_rec(path) ⊆ ambient
                    // path-correctness passes to the child.
                    child.lemma_no_frame_with_path_rec(path.push_tail(i), removed_path, ambient);
                } else {
                    PageTableOwner(self.0).pt_inv_non_node(i);
                }
            };
        }
    }

    pub proof fn lemma_view_rec_disjoint_vaddrs(
        self,
        path: TreePath<NR_ENTRIES>,
        m1: Mapping,
        m2: Mapping,
    )
        requires
            self.pt_inv(),
            self.pt_complete(),
            path.inv(),
            path.len() <= C::NR_LEVELS,
            path.len() == self.0.level(),
            self.0.value().parent_level == (C::NR_LEVELS + 1 - self.0.level()) as PagingLevel,
            self.view_rec(path).contains(m1),
            self.view_rec(path).contains(m2),
            m1 != m2,
        ensures
            m1.va_range.end <= m2.va_range.start || m2.va_range.end <= m1.va_range.start,
        decreases C::NR_LEVELS + 1 - path.len(),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        broadcast use PageTableOwner::group_lemmas;
        broadcast use group_set_properties;

        if self.0.value().is_frame() {
        } else if self.0.value().is_node() {
            let i1 = self.view_rec_contains_choose(path, m1);
            let i2 = self.view_rec_contains_choose(path, m2);

            if i1 == i2 {
                self.pt_inv_unroll(i1);
                PageTableOwner(self.0.children()[i1].unwrap()).lemma_view_rec_disjoint_vaddrs(
                    path.push_tail(i1),
                    m1,
                    m2,
                );
            } else {
                self.pt_inv_unroll(i1);
                self.pt_inv_unroll(i2);
                let child_ps = page_size::<C>((C::NR_LEVELS - path.len()) as PagingLevel);
                PageTableOwner(self.0.children()[i1].unwrap()).lemma_view_rec_vaddr_range(
                    path.push_tail(i1),
                    m1,
                );
                PageTableOwner(self.0.children()[i2].unwrap()).lemma_view_rec_vaddr_range(
                    path.push_tail(i2),
                    m2,
                );
                if i1 < i2 {
                    sibling_paths_disjoint::<C>(path, i1, i2, child_ps);
                } else {
                    sibling_paths_disjoint::<C>(path, i2, i1, child_ps);
                }
                // Bridge `vaddr_of == vaddr + LEADING_BITS * 2^48` for both
                // children, then the int-arithmetic shift cancels across
                // the disjointness inequality.
                lemma_vaddr_of_eq_int::<C>(path.push_tail(i1));
                lemma_vaddr_of_eq_int::<C>(path.push_tail(i2));
            }
        }
    }

    /// Every mapping in `view_rec` has `page_size ∈ {4K, 2M, 1G}`.
    pub proof fn lemma_view_rec_mapping_page_size(self, path: TreePath<NR_ENTRIES>)
        requires
            self.pt_inv(),
            self.pt_complete(),
            path.len() <= C::NR_LEVELS,
            path.len() == self.0.level(),
            self.0.value().parent_level == (C::NR_LEVELS + 1 - self.0.level()) as PagingLevel,
        ensures
            forall|m: Mapping| #[trigger]
                self.view_rec(path).contains(m) ==> Mapping::valid_page_size(m.page_size),
        decreases C::NR_LEVELS + 1 - path.len(),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        broadcast use PageTableOwner::group_lemmas;

        if self.0.value().is_frame() {
            lemma_page_size_spec_values::<C>();
        } else if self.0.value().is_node() && path.len() < C::NR_LEVELS {
            assert forall|m: Mapping| #[trigger]
                self.view_rec(path).contains(m) implies Mapping::valid_page_size(m.page_size) by {
                let i = choose|i: int|
                    #![trigger self.0.children()[i]]
                    0 <= i < self.0.children().len() && self.0.children()[i] is Some
                        && PageTableOwner(self.0.children()[i].unwrap()).view_rec(
                        path.push_tail(i),
                    ).contains(m);
                self.pt_inv_unroll(i);
                let child = self.0.children()[i].unwrap();
                PageTableOwner(child).lemma_view_rec_mapping_page_size(path.push_tail(i));
            };
        }
    }

    /// Path-level arithmetic facts consumed by `lemma_view_rec_mapping_inv`:
    /// every `vaddr::<C>(path)` is aligned to `page_size(C::NR_LEVELS + 1 - path.len())`
    /// and `vaddr::<C>(path) + page_size(...)` cannot overflow usize.
    ///
    /// Follows from the divisibility of adjacent architecture-defined page
    /// sizes and the suffix bound used by the VA construction.
    #[verifier::rlimit(200)]
    proof fn lemma_vaddr_path_alignment_and_bound(path: TreePath<NR_ENTRIES>)
        requires
            path.inv(),
            path.len() <= C::NR_LEVELS,
            1 <= C::NR_LEVELS + 1 - path.len() <= C::NR_LEVELS,
        ensures
            vaddr::<C>(path) % page_size::<C>((C::NR_LEVELS + 1 - path.len()) as PagingLevel) == 0,
            vaddr::<C>(path) + page_size::<C>((C::NR_LEVELS + 1 - path.len()) as PagingLevel)
                <= usize::MAX,
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        lemma_rec_vaddr_aligned::<C>(path, 0);
        lemma_rec_vaddr_suffix_bound::<C>(path, 0);
    }

    /// Every mapping in `view_rec` satisfies `Mapping::inv()`.
    #[verifier::spinoff_prover]
    pub proof fn lemma_view_rec_mapping_inv(self, path: TreePath<NR_ENTRIES>)
        requires
            self.pt_inv(),
            self.pt_complete(),
            path.inv(),
            path.len() <= C::NR_LEVELS,
            path.len() == self.0.level(),
            self.0.value().parent_level == (C::NR_LEVELS + 1 - self.0.level()) as PagingLevel,
        ensures
            forall|m: Mapping| #[trigger] self.view_rec(path).contains(m) ==> m.inv(),
        decreases C::NR_LEVELS + 1 - path.len(),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        broadcast use PageTableOwner::group_lemmas;

        if self.0.value().is_frame() {
            lemma_page_size_spec_values::<C>();
            let frame = self.0.value().frame();
            let pt_level = (C::NR_LEVELS + 1 - path.len()) as PagingLevel;
            Self::lemma_vaddr_path_alignment_and_bound(path);
            let m = Mapping {
                va_range: Range {
                    start: vaddr_of::<C>(path) as int,
                    end: vaddr_of::<C>(path) + page_size::<C>(pt_level),
                },
                pa_range: Range {
                    start: frame.mapped_pa,
                    end: (frame.mapped_pa + page_size::<C>(pt_level)) as Paddr,
                },
                page_size: page_size::<C>(pt_level),
                property: frame.prop,
            };

            let ps = page_size::<C>(pt_level) as int;
            lemma_mod_0_add(frame.mapped_pa as int, ps, ps);
            lemma_vaddr_of_eq_int::<C>(path);
            C::lemma_page_table_config_constant_properties();
            C::lemma_paging_consts_properties();
            C::lemma_page_table_config_constant_properties();
            lemma_paging_layout_bits::<C>();
            lemma_leading_bits_properties::<C>();
            lemma_vaddr_strict_bound::<C>(path);
            let lb = leading_bits_spec::<C>() as int;
            lemma2_to64();
            lemma2_to64_rest();
            let limit = page_size::<C>((C::NR_LEVELS + 1) as PagingLevel) as int;
            assert(pow2(nr_page_table_coverage_bits_spec::<C>() as nat) == limit);
            lemma_page_size_divides::<C>(pt_level, (C::NR_LEVELS + 1) as PagingLevel);
            assert(limit % ps == 0);
            lemma_fundamental_div_mod(limit, ps);
            let limit_ratio = limit / ps;
            lemma_mul_is_commutative(limit_ratio, ps);
            assert(limit == limit_ratio * ps);
            lemma_mul_is_associative(lb, limit_ratio, ps);
            lemma_mod_multiples_basic(lb * limit_ratio, ps);
            assert(lb * limit == (lb * limit_ratio) * ps);
            assert((lb * limit) % ps == 0);
            lemma_mod_adds(vaddr::<C>(path) as int, lb * limit, ps);
            let v = vaddr::<C>(path) as int;
            lemma_mod_equivalence(limit, v, ps);
            let diff = limit - v;
            let q = diff / ps;
            lemma_fundamental_div_mod(diff, ps);
            assert(q >= 1) by (nonlinear_arith)
                requires
                    diff > 0,
                    ps > 0,
                    diff == ps * q,
            ;
            lemma_mul_inequality(1, q, ps);
            assert(v + ps <= limit) by (nonlinear_arith)
                requires
                    q >= 1,
                    ps > 0,
                    diff == ps * q,
                    diff == limit - v,
            ;
            assert(lb * limit + limit <= pow2(usize::BITS as nat));
            assert(lb * limit + v + ps <= pow2(usize::BITS as nat));
            lemma_mod_0_add(m.va_range.start, ps, ps);
            assert(Mapping::valid_page_size(m.page_size));
            assert(m.pa_range.start <= m.pa_range.end <= CurrentArch::ARCH_MAX_PADDR);
            assert forall|m2: Mapping| #[trigger]
                self.view_rec(path).contains(m2) implies m2.inv() by {};
        } else if self.0.value().is_node() && path.len() < C::NR_LEVELS {
            assert forall|m: Mapping| #[trigger]
                self.view_rec(path).contains(m) implies m.inv() by {
                let i = choose|i: int|
                    #![trigger self.0.children()[i]]
                    0 <= i < self.0.children().len() && self.0.children()[i] is Some
                        && PageTableOwner(self.0.children()[i].unwrap()).view_rec(
                        path.push_tail(i),
                    ).contains(m);
                self.pt_inv_unroll(i);
                let child = self.0.children()[i].unwrap();
                PageTableOwner(child).lemma_view_rec_mapping_inv(path.push_tail(i));
            };
        }
    }

    /// An absent entry contributes no mappings - view_rec returns the empty set.
    pub proof fn lemma_view_rec_absent_empty(self, path: TreePath<NR_ENTRIES>)
        requires
            self.0.inv(),
            self.0.value().is_absent(),
            path.len() <= C::NR_LEVELS,
        ensures
            self.view_rec(path) == set![],
    {
    }

    /// A node with no present PTEs (e.g. one whose `nr_children` is 0, by
    /// [`NodeOwner::count_consistent`]) has only absent children, so the
    /// subtree contributes no mappings.
    ///
    /// No present PTEs forces every PTE absent. `pt_edge_at` (from
    /// `pt_inv`) then forces each ghost child `is_absent` — its `view_rec` is
    /// `∅` — and `lemma_view_rec_contains` lifts that to the whole node's
    /// `view_rec`. (At the top level the `borrowed` edge disjunct is ruled out:
    /// `borrowed_match_pte` needs a *present* PTE, which `count_present == 0`
    /// denies.)
    pub proof fn lemma_view_rec_nr_children_zero_empty(self, path: TreePath<NR_ENTRIES>)
        requires
            self.pt_inv(),
            self.pt_complete(),
            self.0.value().is_node(),
            crate::specs::mm::page_table::node::owners::count_present(self.0.value().node().ptes())
                == 0,
            path.len() <= C::NR_LEVELS,
            path.len() == self.0.level(),
        ensures
            self.view_rec(path) == set![],
    {
        if path.len() < C::NR_LEVELS {
            let cp = self.0.value().node().ptes();
            // `count_consistent` + `nr_children == 0` ⟹ no present PTEs.
            self.lemma_view_rec_contains(path);
            assert forall|m: Mapping| self.view_rec(path).contains(m) implies false by {
                let i = choose|i: int|
                    #![trigger self.0.children()[i]]
                    0 <= i < self.0.children().len() && self.0.children()[i] is Some
                        && PageTableOwner(self.0.children()[i]->0).view_rec(
                        path.push_tail(i),
                    ).contains(m);
                self.pt_inv_unroll(i);
                // PTE `i` is absent — else `count_present(cp) >= 1`.
                if cp[i].is_present() {
                    lemma_count_present_upto_present(cp, cp.len() as int, i);
                }
                // `pt_edge_at`'s borrowed disjunct needs a present PTE, so it is
                // false here; the `match_pte` disjunct holds, and `match_pte`
                // with an absent PTE forces the child `is_absent`.
                // An absent entry is neither frame nor node ⟹ empty `view_rec`.

            };
        }
    }

    pub open spec fn metaregion_sound_pred(regions: MetaRegionOwners) -> (spec_fn(
        EntryOwner<C>,
        TreePath<NR_ENTRIES>,
    ) -> bool) {
        |entry: EntryOwner<C>, path: TreePath<NR_ENTRIES>| entry.metaregion_sound(regions)
    }

    pub open spec fn metaregion_sound(self, regions: MetaRegionOwners) -> bool
        decreases INC_LEVELS - self.0.level(),
        when self.0.inv()
    {
        self.0.subtree_satisfies(self.0.value().path, Self::metaregion_sound_pred(regions))
    }

    /// `PageTableOwner::metaregion_sound` is preserved across regions changes
    /// that (a) keep `slot_owners` exactly equal and (b) only grow the `slots`
    /// map (existing keys preserved with the same values). Both conditions are
    /// satisfied by `Entry::to_ref` and similar `borrow_paddr` operations.
    pub proof fn lemma_metaregion_sound_preserved_slot_owners_eq(
        self,
        r0: MetaRegionOwners,
        r1: MetaRegionOwners,
    )
        requires
            self.inv(),
            self.metaregion_sound(r0),
            r0.slot_owners == r1.slot_owners,
            forall|k: int| r0.slots.contains_key(k) ==> #[trigger] r1.slots.contains_key(k),
            forall|k: int| r0.slots.contains_key(k) ==> r0.slots[k] == #[trigger] r1.slots[k],
            // Who is whose child did not change either.
            r0.parentage_auth() == r1.parentage_auth(),
            forall|p: Paddr|
                r0.parentage@.contains_key(p) == #[trigger] r1.parentage@.contains_key(p),
        ensures
            self.metaregion_sound(r1),
    {
        Self::lemma_metaregion_sound_preserved_slot_owners_eq_subtree(
            self.0,
            self.0.value().path,
            r0,
            r1,
        );
    }

    /// Recursive helper: same preservation property, applied to an arbitrary subtree.
    pub proof fn lemma_metaregion_sound_preserved_slot_owners_eq_subtree(
        subtree: OwnerSubtree<C>,
        path: TreePath<NR_ENTRIES>,
        r0: MetaRegionOwners,
        r1: MetaRegionOwners,
    )
        requires
            subtree.inv(),
            subtree.subtree_satisfies(path, Self::metaregion_sound_pred(r0)),
            r0.slot_owners == r1.slot_owners,
            forall|k: int| r0.slots.contains_key(k) ==> #[trigger] r1.slots.contains_key(k),
            forall|k: int| r0.slots.contains_key(k) ==> r0.slots[k] == #[trigger] r1.slots[k],
            // Who is whose child did not change either.
            r0.parentage_auth() == r1.parentage_auth(),
            forall|p: Paddr|
                r0.parentage@.contains_key(p) == #[trigger] r1.parentage@.contains_key(p),
        ensures
            subtree.subtree_satisfies(path, Self::metaregion_sound_pred(r1)),
        decreases INC_LEVELS - subtree.level(),
    {
        subtree.value().metaregion_sound_slot_owners_only(r0, r1);
        // Recursively for each Some child.
        if subtree.level() < INC_LEVELS - 1 {
            assert forall|i: int|
                #![trigger subtree.has_child(i)]
                0 <= i < NR_ENTRIES && subtree.has_child(i) implies subtree.child(
                i,
            ).subtree_satisfies(path.push_tail(i), Self::metaregion_sound_pred(r1)) by {
                Self::lemma_metaregion_sound_preserved_slot_owners_eq_subtree(
                    subtree.child(i),
                    path.push_tail(i),
                    r0,
                    r1,
                );
            }
        }
    }

    pub proof fn lemma_metaregion_sound_preserved_one_slot_changed_subtree(
        subtree: OwnerSubtree<C>,
        path: TreePath<NR_ENTRIES>,
        r0: MetaRegionOwners,
        r1: MetaRegionOwners,
        changed_idx: int,
    )
        requires
            subtree.inv(),
            subtree.subtree_satisfies(path, Self::metaregion_sound_pred(r0)),
            forall|i: int|
                #![trigger r1.slot_owners[i]]
                i != changed_idx ==> r0.slot_owners[i] == r1.slot_owners[i],
            r0.slot_owners.dom() == r1.slot_owners.dom(),
            forall|k: int| r0.slots.contains_key(k) ==> #[trigger] r1.slots.contains_key(k),
            forall|k: int| r0.slots.contains_key(k) ==> r0.slots[k] == #[trigger] r1.slots[k],
            subtree.subtree_satisfies(
                path,
                |e: EntryOwner<C>, p: TreePath<NR_ENTRIES>|
                    e.meta_slot_paddr() is Some ==> frame_to_index(e.meta_slot_paddr()->0)
                        != changed_idx,
            ),
            // Parentage may move only at the one slot that changed, which no
            // entry of this subtree references.
            r0.parentage_auth() == r1.parentage_auth(),
            forall|p: Paddr|
                frame_to_index(p) != changed_idx ==> (r0.parentage@.contains_key(p)
                    == #[trigger] r1.parentage@.contains_key(p)),
        ensures
            subtree.subtree_satisfies(path, Self::metaregion_sound_pred(r1)),
        decreases INC_LEVELS - subtree.level(),
    {
        subtree.value().lemma_metaregion_sound_one_slot_changed(r0, r1, changed_idx);
        if subtree.level() < INC_LEVELS - 1 {
            assert forall|i: int|
                #![trigger subtree.has_child(i)]
                0 <= i < NR_ENTRIES && subtree.has_child(i) implies subtree.child(
                i,
            ).subtree_satisfies(path.push_tail(i), Self::metaregion_sound_pred(r1)) by {
                Self::lemma_metaregion_sound_preserved_one_slot_changed_subtree(
                    subtree.child(i),
                    path.push_tail(i),
                    r0,
                    r1,
                    changed_idx,
                );
            }
        }
    }

    /// Predicate: all entries in the tree have their paths correctly tracked in regions.
    /// Strengthened form: `paths_in_pt == set![entry.path]` (not just non-empty).
    pub open spec fn path_tracked_pred(regions: MetaRegionOwners) -> spec_fn(
        EntryOwner<C>,
        TreePath<NR_ENTRIES>,
    ) -> bool {
        |entry: EntryOwner<C>, path: TreePath<NR_ENTRIES>|
            {
                // Only nodes track paths_in_pt as a singleton (frames can be shared).
                entry.is_node() && entry.meta_slot_paddr() is Some ==> {
                    &&& regions.slot_owners.contains_key(frame_to_index(entry.meta_slot_paddr()->0))
                    &&& regions.slot_owner(entry.meta_slot_paddr()->0).paths_in_pt
                        == set![entry.path]
                }
            }
    }

    pub open spec fn path_correct_pred() -> spec_fn(EntryOwner<C>, TreePath<NR_ENTRIES>) -> bool {
        |entry: EntryOwner<C>, path: TreePath<NR_ENTRIES>| { entry.path == path }
    }

    /// All mappings in a subtree's `view_rec` have
    /// `page_size <= page_size(C::NR_LEVELS + 1 - path.len())`.
    pub proof fn lemma_view_rec_page_size_bound(self, path: TreePath<NR_ENTRIES>, m: Mapping)
        requires
            self.0.inv(),
            path.len() <= C::NR_LEVELS,
            self.view_rec(path).contains(m),
        ensures
            m.page_size <= page_size::<C>((C::NR_LEVELS + 1 - path.len()) as PagingLevel),
        decreases C::NR_LEVELS + 1 - path.len(),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        broadcast use PageTableOwner::group_lemmas;

        if self.0.value().is_node() && path.len() < C::NR_LEVELS {
            let i = choose|i: int|
                #![trigger self.0.children()[i]]
                0 <= i < self.0.children().len() && self.0.children()[i] is Some && PageTableOwner(
                    self.0.children()[i].unwrap(),
                ).view_rec(path.push_tail(i)).contains(m);
            PageTableOwner(self.0.children()[i].unwrap()).lemma_view_rec_page_size_bound(
                path.push_tail(i),
                m,
            );
            lemma_page_size_monotone::<C>(
                (C::NR_LEVELS - path.len()) as PagingLevel,
                (C::NR_LEVELS + 1 - path.len()) as PagingLevel,
            );
        }
    }

    /// For a node subtree, all mappings have
    /// `page_size <= page_size(C::NR_LEVELS - path.len())`.
    pub proof fn lemma_view_rec_node_page_size_bound(self, path: TreePath<NR_ENTRIES>, m: Mapping)
        requires
            self.0.inv(),
            self.0.value().is_node(),
            path.len() < C::NR_LEVELS,
            self.view_rec(path).contains(m),
        ensures
            m.page_size <= page_size::<C>((C::NR_LEVELS - path.len()) as PagingLevel),
        decreases C::NR_LEVELS + 1 - path.len(),
    {
        broadcast use PageTableOwner::group_lemmas;

        let i = choose|i: int|
            #![trigger self.0.children()[i]]
            0 <= i < self.0.children().len() && self.0.children()[i] is Some && PageTableOwner(
                self.0.children()[i].unwrap(),
            ).view_rec(path.push_tail(i)).contains(m);
        PageTableOwner(self.0.children()[i].unwrap()).lemma_view_rec_page_size_bound(
            path.push_tail(i),
            m,
        );
    }

    /// Spec function: path1 is a prefix of path2
    pub open spec fn is_prefix_of<const N: usize>(prefix: TreePath<N>, path: TreePath<N>) -> bool {
        &&& prefix.len() <= path.len()
        &&& forall|i: int| 0 <= i < prefix.len() ==> prefix[i] == path[i]
    }

    /// Entries in a subtree whose structural path is disjoint from `old_entry.path`
    /// have different physical addresses from `old_entry`.
    pub proof fn lemma_neq_old_from_path_disjoint(
        subtree: OwnerSubtree<C>,
        path_j: TreePath<NR_ENTRIES>,
        old_entry: EntryOwner<C>,
        regions: MetaRegionOwners,
    )
        requires
            subtree.inv(),
            subtree.value().path == path_j,
            path_j.len() == subtree.level(),
            path_j.inv(),
            path_j.len() <= INC_LEVELS - 1,
            subtree.subtree_satisfies(path_j, Self::metaregion_sound_pred(regions)),
            subtree.subtree_satisfies(path_j, Self::path_correct_pred()),
            old_entry.is_node(),
            old_entry.meta_slot_paddr() is Some,
            regions.slot_owner(old_entry.meta_slot_paddr()->0).paths_in_pt == set![old_entry.path],
            !Self::is_prefix_of(path_j, old_entry.path),
        ensures
            subtree.subtree_satisfies(
                path_j,
                |e: EntryOwner<C>, p: TreePath<NR_ENTRIES>| e.meta_slot_paddr_neq(old_entry),
            ),
        decreases INC_LEVELS - subtree.level(),
    {
        C::lemma_paging_consts_properties();
        C::lemma_page_table_config_constant_properties();
        let f_sound = Self::metaregion_sound_pred(regions);
        let f_path = Self::path_correct_pred();
        let g = |e: EntryOwner<C>, p: TreePath<NR_ENTRIES>| e.meta_slot_paddr_neq(old_entry);

        assert(g(subtree.value(), path_j)) by {
            assert(f_sound(subtree.value(), path_j));
            assert(f_path(subtree.value(), path_j));
            let entry = subtree.value();
            if (entry.is_node() || (entry.is_frame() && entry.frame_is_tracked()))
                && entry.meta_slot_paddr() is Some && entry.meta_slot_paddr()->0
                == old_entry.meta_slot_paddr()->0 {
                let idx = frame_to_index(entry.meta_slot_paddr()->0);
                let old_idx = frame_to_index(old_entry.meta_slot_paddr()->0);
                assert(idx == old_idx);
                if entry.is_node() {
                    assert(regions.slot_owners[idx].paths_in_pt == set![entry.path]);
                    assert(regions.slot_owners[idx].paths_in_pt.contains(entry.path));
                } else {
                    assert(entry.is_frame());
                    assert(regions.slot_owners[idx].paths_in_pt.contains(entry.path));
                }
                assert(set![old_entry.path].contains(entry.path));
                assert(entry.path == old_entry.path);
                assert(Self::is_prefix_of(path_j, old_entry.path));
            }
        };

        if subtree.level() < INC_LEVELS - 1 {
            assert forall|i: int|
                0 <= i < subtree.children().len() && (
                #[trigger] subtree.children()[i]) is Some implies subtree.children()[i].unwrap().subtree_satisfies(
            path_j.push_tail(i), g) by {
                let child = subtree.child(i);
                let child_path = path_j.push_tail(i);
                subtree.lemma_subtree_satisfies_unroll_once(path_j, f_sound, i);
                subtree.lemma_subtree_satisfies_unroll_once(path_j, f_path, i);
                Self::lemma_neq_old_from_path_disjoint(child, child_path, old_entry, regions);
            };
        }
    }

    pub broadcast group group_lemmas {
        PageTableOwner::lemma_view_rec_contains,
        PageTableOwner::lemma_view_rec_contains_intro,
    }
}

impl<C: PageTableConfig> Inv for PageTableOwner<C> {
    open spec fn inv(self) -> bool {
        &&& self.0.inv()
        &&& self.pt_inv_at_depth(
            (INC_LEVELS - self.0.level()) as nat,
        )
        // A whole page table has nothing lent out. A subtree handed to
        // another holder leaves this invariant until it is returned.
        &&& self.pt_complete()
        &&& self.0.value().is_node()
        &&& self.0.value().path.len() <= C::NR_LEVELS
        &&& self.0.value().path.inv()
        &&& self.0.value().path.len() == self.0.level()
        &&& self.0.value().parent_level == (C::NR_LEVELS + 1 - self.0.level()) as PagingLevel
        &&& self.0.value().node().tree_level == self.0.value().path.len()
    }
}

impl<C: PageTableConfig> View for PageTableOwner<C> {
    type V = PageTableView;

    open spec fn view(&self) -> <Self as View>::V {
        let mappings = self.view_rec(self.0.value().path);
        PageTableView { mappings }
    }
}

// Auxiliary proofs for page-table path arithmetic.
/// A path index advances by one page at the corresponding paging level.
proof fn lemma_vaddr_make_eq_page_size<C: PagingConstsTrait>(idx: int, offset: int)
    requires
        0 <= idx < C::NR_LEVELS,
        0 <= offset < NR_ENTRIES,
    ensures
        vaddr_make::<C>(idx, offset as usize) == offset * page_size::<C>(
            (C::NR_LEVELS - idx) as PagingLevel,
        ),
{
    C::lemma_paging_consts_properties();
    let entry_size = page_size::<C>((C::NR_LEVELS - idx) as PagingLevel) as int;
    let parent_size = page_size::<C>((C::NR_LEVELS + 1 - idx) as PagingLevel) as int;
    lemma_page_size_next::<C>((C::NR_LEVELS - idx) as PagingLevel);
    C::lemma_paging_consts_properties();
    lemma_mul_is_commutative(NR_ENTRIES as int, entry_size);
    assert(offset * entry_size <= NR_ENTRIES * entry_size) by (nonlinear_arith)
        requires
            0 <= offset <= NR_ENTRIES,
            0 <= entry_size,
    ;
    assert(NR_ENTRIES * entry_size == parent_size);
    assert(parent_size <= usize::MAX);
    assert(offset as usize == offset);
    assert(page_size::<C>((C::NR_LEVELS - idx) as PagingLevel) == entry_size);
    assert(vaddr_make::<C>(idx, offset as usize) == (entry_size * offset) as usize);
    assert(entry_size * offset == offset * entry_size) by (nonlinear_arith);
}

/// The suffix beginning at `idx`, together with the mapped page at the end of
/// the path, fits in one entry at the parent level.
proof fn lemma_rec_vaddr_suffix_bound<C: PagingConstsTrait>(path: TreePath<NR_ENTRIES>, idx: int)
    requires
        path.inv(),
        0 <= idx <= path.len() <= C::NR_LEVELS,
    ensures
        rec_vaddr::<C>(path, idx) + page_size::<C>((C::NR_LEVELS + 1 - path.len()) as PagingLevel)
            <= page_size::<C>((C::NR_LEVELS + 1 - idx) as PagingLevel),
    decreases path.len() - idx,
{
    C::lemma_paging_consts_properties();
    if idx == path.len() {
        assert(rec_vaddr::<C>(path, idx) == 0);
    } else {
        path.lemma_index_satisfies_elem_inv(idx);
        lemma_rec_vaddr_suffix_bound::<C>(path, idx + 1);
        lemma_page_size_next::<C>((C::NR_LEVELS - idx) as PagingLevel);
        C::lemma_paging_consts_properties();

        let entry_size = page_size::<C>((C::NR_LEVELS - idx) as PagingLevel) as int;
        let mapped_page_size = page_size::<C>(
            (C::NR_LEVELS + 1 - path.len()) as PagingLevel,
        ) as int;
        lemma_vaddr_make_eq_page_size::<C>(idx, path[idx]);
        assert(path[idx] + 1 <= NR_ENTRIES);
        assert((path[idx] + 1) * entry_size <= NR_ENTRIES * entry_size) by (nonlinear_arith)
            requires
                0 <= path[idx] + 1 <= NR_ENTRIES,
                0 <= entry_size,
        ;
        assert(entry_size * path[idx] + rec_vaddr::<C>(path, idx + 1) + mapped_page_size <= (
        path[idx] + 1) * entry_size) by (nonlinear_arith)
            requires
                rec_vaddr::<C>(path, idx + 1) + mapped_page_size <= entry_size,
                0 <= entry_size,
        ;
        assert(entry_size * path[idx] + rec_vaddr::<C>(path, idx + 1) <= usize::MAX);
        assert(rec_vaddr::<C>(path, idx) == entry_size * path[idx] + rec_vaddr::<C>(path, idx + 1));
        assert(rec_vaddr::<C>(path, idx) + mapped_page_size <= (path[idx] + 1) * entry_size);
    }
}

/// Unfold one path entry without a truncating `usize` cast.
proof fn lemma_rec_vaddr_unfold<C: PagingConstsTrait>(path: TreePath<NR_ENTRIES>, idx: int)
    requires
        path.inv(),
        0 <= idx < path.len() <= C::NR_LEVELS,
    ensures
        rec_vaddr::<C>(path, idx) == path[idx] * page_size::<C>((C::NR_LEVELS - idx) as PagingLevel)
            + rec_vaddr::<C>(path, idx + 1),
{
    C::lemma_paging_consts_properties();
    path.lemma_index_satisfies_elem_inv(idx);
    lemma_rec_vaddr_suffix_bound::<C>(path, idx + 1);
    lemma_vaddr_make_eq_page_size::<C>(idx, path[idx]);
    lemma_page_size_next::<C>((C::NR_LEVELS - idx) as PagingLevel);
    C::lemma_paging_consts_properties();

    let entry_size = page_size::<C>((C::NR_LEVELS - idx) as PagingLevel) as int;
    let parent_size = page_size::<C>((C::NR_LEVELS + 1 - idx) as PagingLevel) as int;
    assert(path[idx] + 1 <= NR_ENTRIES);
    assert(path[idx] * entry_size + rec_vaddr::<C>(path, idx + 1) <= (path[idx] + 1) * entry_size)
        by (nonlinear_arith)
        requires
            rec_vaddr::<C>(path, idx + 1) <= entry_size,
            0 <= entry_size,
    ;
    assert((path[idx] + 1) * entry_size <= NR_ENTRIES * entry_size) by (nonlinear_arith)
        requires
            0 <= path[idx] + 1 <= NR_ENTRIES,
            0 <= entry_size,
    ;
    assert(NR_ENTRIES * entry_size == parent_size);
    assert(parent_size <= usize::MAX);
    assert(path[idx] * entry_size + rec_vaddr::<C>(path, idx + 1) <= usize::MAX);
}

/// Every path suffix is aligned to the page size represented by its last
/// entry.
proof fn lemma_rec_vaddr_aligned<C: PagingConstsTrait>(path: TreePath<NR_ENTRIES>, idx: int)
    requires
        path.inv(),
        0 <= idx <= path.len() <= C::NR_LEVELS,
    ensures
        rec_vaddr::<C>(path, idx) % page_size::<C>((C::NR_LEVELS + 1 - path.len()) as PagingLevel)
            == 0,
    decreases path.len() - idx,
{
    C::lemma_paging_consts_properties();
    let mapped_level = (C::NR_LEVELS + 1 - path.len()) as PagingLevel;
    let mapped_page_size = page_size::<C>(mapped_level) as int;
    lemma_page_size_ge_base::<C>(mapped_level);
    assert(0 < mapped_page_size);
    if idx == path.len() {
        assert(rec_vaddr::<C>(path, idx) == 0);
        assert(0usize % page_size::<C>(mapped_level) == 0);
    } else {
        path.lemma_index_satisfies_elem_inv(idx);
        lemma_rec_vaddr_aligned::<C>(path, idx + 1);
        lemma_rec_vaddr_unfold::<C>(path, idx);

        let entry_level = (C::NR_LEVELS - idx) as PagingLevel;
        let entry_size = page_size::<C>(entry_level) as int;
        lemma_page_size_divides::<C>(mapped_level, entry_level);
        assert(entry_size % mapped_page_size == 0);
        lemma_fundamental_div_mod(entry_size, mapped_page_size);
        let entry_ratio = entry_size / mapped_page_size;
        assert(entry_size == entry_ratio * mapped_page_size);
        lemma_mod_multiples_basic(path[idx] * entry_ratio, mapped_page_size);
        lemma_mul_is_associative(path[idx], entry_ratio, mapped_page_size);
        assert(path[idx] * entry_size == (path[idx] * entry_ratio) * mapped_page_size);
        assert((path[idx] * entry_size) % mapped_page_size == 0);
        lemma_mod_0_add(
            path[idx] * entry_size,
            rec_vaddr::<C>(path, idx + 1) as int,
            mapped_page_size,
        );
        assert((path[idx] * entry_size + rec_vaddr::<C>(path, idx + 1)) % mapped_page_size == 0);
        assert((rec_vaddr::<C>(path, idx) as int) % mapped_page_size == 0);
        assert(rec_vaddr::<C>(path, idx) % page_size::<C>(mapped_level) == ((rec_vaddr::<C>(
            path,
            idx,
        ) as int) % mapped_page_size) as usize);
    }
}

/// Appending a path index adds exactly one entry-sized offset.
proof fn lemma_rec_vaddr_push_tail<C: PagingConstsTrait>(
    path: TreePath<NR_ENTRIES>,
    i: int,
    idx: int,
)
    requires
        path.inv(),
        0 <= idx <= path.len() < C::NR_LEVELS,
        0 <= i < NR_ENTRIES,
    ensures
        rec_vaddr::<C>(path.push_tail(i), idx) == rec_vaddr::<C>(path, idx) + i * page_size::<C>(
            (C::NR_LEVELS - path.len()) as PagingLevel,
        ),
    decreases path.len() - idx,
{
    let pt = path.push_tail(i);
    path.lemma_push_tail_len(i);
    path.lemma_push_tail_index(i);
    path.lemma_push_tail_preserves_inv(i);
    if idx == path.len() {
        assert(rec_vaddr::<C>(path, idx) == 0);
        lemma_rec_vaddr_unfold::<C>(pt, idx);
        assert(rec_vaddr::<C>(pt, idx + 1) == 0);
    } else {
        lemma_rec_vaddr_push_tail::<C>(path, i, idx + 1);
        lemma_rec_vaddr_unfold::<C>(path, idx);
        lemma_rec_vaddr_unfold::<C>(pt, idx);
    }
}

} // verus!
