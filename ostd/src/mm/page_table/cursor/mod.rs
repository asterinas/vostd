// SPDX-License-Identifier: MPL-2.0
//! The page table cursor for mapping and querying over the page table.
//!
//! # The page table lock protocol
//!
//! We provide a fine-grained ranged mutual-exclusive lock protocol to allow
//! concurrent accesses to non-overlapping virtual ranges in the page table.
//!
//! [`CursorMut::new`] will lock a range in the virtual space and all the
//! operations on the range with the cursor will be atomic as a transaction.
//!
//! The guarantee of the lock protocol is that, if two cursors' ranges overlap,
//! all of one's operation must be finished before any of the other's
//! operation. The order depends on the scheduling of the threads. If a cursor
//! is ordered after another cursor, it will see all the changes made by the
//! previous cursor.
//!
//! The implementation of the lock protocol resembles two-phase locking (2PL).
//! [`CursorMut::new`] accepts an address range, which indicates the page table
//! entries that may be visited by this cursor. Then, [`CursorMut::new`] finds
//! an intermediate page table (not necessarily the last-level or the top-
//! level) which represents an address range that fully contains the whole
//! specified address range. Then it locks all the nodes in the sub-tree rooted
//! at the intermediate page table node, with a pre-order DFS order. The cursor
//! will only be able to access the page table entries in the locked range.
//! Upon destruction, the cursor will release the locks in the reverse order of
//! acquisition.
use vstd::{arithmetic::power2::pow2, math::abs, prelude::*};
use vstd_extra::{arithmetic::*, drop_tracking::TrackDrop, ghost_tree::*, ownership::*};

use crate::specs::mm::{
    frame::{
        mapping::*,
        meta_owners::{FracMetadataPerm, MetaSlotOwner},
    },
    page_table::{
        cursor::page_size_lemmas::*, mapping_set_lemmas::lemma_extend_empty_mapping_range,
        permissions::PtBundle,
    },
};

use crate::mm::{
    MAX_NR_LEVELS,
    frame::meta::{META_SLOT_SIZE, REF_COUNT_UNIQUE, mapping::frame_to_meta},
    page_size_spec,
    page_table::*,
};

use super::PageTablePageMeta;

mod locking;

use core::{/* fmt::Debug, */ marker::PhantomData, mem::ManuallyDrop /* , ops::Range */};

use align_ext::AlignExt;

// use super::{
//     Child, ChildRef, Entry, PageTable, PageTableConfig, PageTableError, PageTableGuard,
//     PagingConstsTrait, PagingLevel, page_size, pte_index,
// };
use crate::{
    mm::{
        /* PageProperty, Vaddr, */
        frame::{Frame, meta::AnyFrameMeta},
        /* page_table::is_valid_range, */
    },
    task::atomic_mode::InAtomicMode,
};

use crate::specs::mm::frame::frame_specs::FrameRawPerms;

verus! {

broadcast use group_ghost_tree_lemmas;

/// The state of virtual pages represented by a page table.
///
/// This is the return type of the [`Cursor::query`] method.
pub type PagesState<C> = (Range<Vaddr>, Option<<C as PageTableConfig>::Item>);

/// The cursor for traversal over the page table.
///
/// A slot is a PTE at any levels, which correspond to a certain virtual
/// memory range sized by the "page size" of the current level.
///
/// A cursor is able to move to the next slot, to read page properties,
/// and even to jump to a virtual address directly.
pub struct Cursor<'rcu, C: PageTableConfig> {
    /// The current path of the cursor.
    ///
    /// The level 1 page table lock guard is at index 0, and the level N page
    /// table lock guard is at index N - 1.
    pub path: [Option<PageTableGuard<'rcu, C>>; MAX_NR_LEVELS],
    /// The cursor should be used in a RCU read side critical section.
    pub rcu_guard: &'rcu dyn InAtomicMode,
    /// The level of the page table that the cursor currently points to.
    pub level: PagingLevel,
    /// The top-most level that the cursor is allowed to access.
    ///
    /// From `level` to `guard_level`, the nodes are held in `path`.
    pub guard_level: PagingLevel,
    /// The virtual address that the cursor currently points to.
    pub va: Vaddr,
    /// The virtual address range that is locked.
    pub barrier_va: Range<Vaddr>,
    pub _phantom: PhantomData<&'rcu PageTable<C>>,
}

/// The cursor of a page table that is capable of map, unmap or protect pages.
///
/// It has all the capabilities of a [`Cursor`], which can navigate over the
/// page table corresponding to the address range. A virtual address range
/// in a page table can only be accessed by one cursor, regardless of the
/// mutability of the cursor.
pub struct CursorMut<'rcu, C: PageTableConfig>(pub Cursor<'rcu, C>);

impl<C: PageTableConfig> Iterator for Cursor<'_, C> {
    type Item = PagesState<C>;

    #[verifier::external_body]
    fn next(&mut self) -> Option<Self::Item> {
        unimplemented!()
    }
}

/// Reborrow the inner `PageTableGuard` of `path[idx]` (which must be `Some`).
#[verus_spec(res =>
    requires
        idx < MAX_NR_LEVELS,
        old(path)[idx as int] is Some,
    ensures
        *res == old(path)[idx as int]->0,
        final(path)[idx as int] is Some,
        final(path)[idx as int]->0 == *final(res),
        forall |i: int| 0 <= i < MAX_NR_LEVELS && i != idx ==>
            #[trigger] final(path)[i] == old(path)[i],
)]
fn path_slot_as_mut<'a, 'rcu, C: PageTableConfig>(
    path: &'a mut [Option<PageTableGuard<'rcu, C>>; NR_LEVELS],
    idx: usize,
) -> &'a mut PageTableGuard<'rcu, C> {
    path[idx].as_mut().unwrap()
}

/// A fragment of a page table that can be taken out of the page table.
pub enum PageTableFrag<C: PageTableConfig> {
    /// A mapped page table item.
    Mapped { va: Vaddr, item: C::Item },
    /// A sub-tree of a page table that is taken out of the page table.
    ///
    /// The caller is responsible for dropping it after TLB coherence.
    StrayPageTable { pt: Frame<dyn AnyFrameMeta>, va: Vaddr, len: usize, num_frames: usize },
}

impl<C: PageTableConfig> PageTableFrag<C> {
    #[cfg(ktest)]
    pub fn va_range(&self) -> Range<Vaddr> {
        match self {
            PageTableFrag::Mapped { va, item } => {
                let (pa, level, prop) = C::item_into_raw(item.clone());
                // SAFETY: All the arguments match those returned from the previous call
                // to `item_into_raw`, and we are taking ownership of the cloned item.
                drop(unsafe { C::item_from_raw(pa, level, prop) });
                *va..*va + page_size::<C>(level)
            },
            PageTableFrag::StrayPageTable { va, len, .. } => *va..*va + *len,
        }
    }
}

/// Localizes the set arithmetic used when replacing the cursor's current subtree.
#[verifier::spinoff_prover]
proof fn lemma_replace_cur_entry_mapping_sets(
    all: Set<Mapping>,
    current: Set<Mapping>,
    replacement: Set<Mapping>,
    old_subtree: Set<Mapping>,
    new_subtree: Set<Mapping>,
)
    requires
        current.subset_of(all),
        old_subtree.subset_of(current),
        replacement == (current - old_subtree).union(new_subtree),
    ensures
        (all - current).union(replacement) == (all - old_subtree).union(new_subtree),
{
}

#[verus_verify]
impl<'rcu, C: PageTableConfig> Cursor<'rcu, C> {
    #[verus_spec(res =>
        with
            Tracked(regions): Tracked<&mut MetaRegionOwners>,
            Ghost(pa): Ghost<Paddr>,
        requires
            item.clone_requires(*old(regions)),
            C::item_into_raw(*item).0 == pa,
        ensures
            C::item_into_raw(res).0 == C::item_into_raw(*item).0,
            C::item_into_raw(res).1 == C::item_into_raw(*item).1,
            C::item_into_raw(res).2 == C::item_into_raw(*item).2,
            (C::item_into_raw(res).3@ is Some)
                == (C::item_into_raw(*item).3@ is Some),
            item.clone_ensures(*old(regions), *final(regions), res),
            final(regions).inv(),
            final(regions).slots == old(regions).slots,
            final(regions).parentage == old(regions).parentage,
            final(regions).slot_owners.dom() == old(regions).slot_owners.dom(),
            C::item_into_raw(*item).3@ is Some ==> {
                old(regions).inc_frame_reference_region_spec(pa, *final(regions))
            },
            C::item_into_raw(*item).3@ is None ==> *final(regions) == *old(regions),
    )]
    pub fn clone_item(item: &C::Item) -> C::Item {
        let res = item.clone(Tracked(regions));
        proof {
            C::lemma_clone_ensures_concrete(*item, pa, *old(regions), *regions, res);
        }
        res
    }

    /// Creates a cursor claiming exclusive access over the given range.
    ///
    /// The cursor created will only be able to query or jump within the given
    /// range. Out-of-bound accesses will result in panics or errors as return values,
    /// depending on the access method.
    #[verus_spec(r =>
        with Tracked(pt_own): Tracked<PageTableOwner<C>>,
             Ghost(root_guard): Ghost<PageTableGuard<'rcu, C>>,
             Tracked(regions): Tracked<&mut MetaRegionOwners>,
             Tracked(guards): Tracked<&mut Guards>,
        requires
            pt.relates_owner(pt_own, *old(regions)),
            Self::cursor_new_input_valid(*va)
                ==> Self::cursor_new_success_conditions(*va),
            pt_own.0.value().node().relate_guard(root_guard),
            // No node of the page table has a live guard.
            pt_own.0.subtree_satisfies(pt_own.0.value().path, node_unguarded::<C>(*old(guards))),
            old(guards).held.dom() == Set::<usize>::empty(),
        ensures
            final(regions).slots == old(regions).slots,
            final(regions).parentage == old(regions).parentage,
            forall|idx: int| #![trigger final(regions).slot_owners[idx]]
                old(regions).contains(idx) && old(regions).ref_count(idx) != REF_COUNT_UNUSED ==>
                    final(regions).slot_owners[idx] == old(regions).slot_owners[idx],
            Self::cursor_new_success_conditions(*va) ==> {
                &&& r is Ok
                &&& r.unwrap().0.invariants(*r.unwrap().1, *final(regions), *final(guards))
                &&& r.unwrap().1.in_barrier_va()
                &&& r.unwrap().0.level == r.unwrap().0.guard_level
                &&& r.unwrap().0.va < r.unwrap().0.barrier_va.end
                &&& r.unwrap().0.va == va.start
                &&& r.unwrap().0.barrier_va == *va
                &&& r.unwrap().1@.as_page_table_owner() == pt_own
                &&& r.unwrap().1@.continuations[C::NR_LEVELS - 1].path() == pt_own.0.value().path
            },
            !Self::cursor_new_success_conditions(*va) ==> r is Err,
            forall|idx: int| #![trigger final(regions).slot_owners[idx].paths_in_pt]
                old(regions).contains(idx) && old(regions).ref_count(idx) != REF_COUNT_UNUSED
                ==> final(regions).slot_owners[idx].paths_in_pt
                        == old(regions).slot_owners[idx].paths_in_pt,
            forall|idx: int| #![trigger final(regions).slot_owners[idx]]
                old(regions).contains(idx)
                && old(regions).ref_count(idx) != REF_COUNT_UNUSED
                ==> final(regions).ref_count(idx) == old(regions).ref_count(idx)
                    && final(regions).slot_owners[idx].usage
                        == old(regions).slot_owners[idx].usage,
            forall|idx: int| #![trigger final(regions).slot_owners[idx].ref_count()]
                final(regions).ref_count(idx) >= REF_COUNT_MAX
                ==> old(regions).ref_count(idx)
                        == final(regions).ref_count(idx),
            forall|idx: int| #![trigger old(regions).slot_owners[idx].ref_count()]
                old(regions).ref_count(idx)
                    >= REF_COUNT_MAX
                ==> final(regions).ref_count(idx)
                        == old(regions).ref_count(idx),
            forall|item: C::Item| #![trigger CursorMut::<C>::item_not_mapped(item, *old(regions))]
                CursorMut::<C>::item_not_mapped(item, *old(regions)) ==>
                CursorMut::<C>::item_not_mapped(item, *final(regions)),
            // Non-saturation preservation.
            (forall |i: int| #![trigger old(regions).slot_owners[i]]
                old(regions).contains(i)
                && old(regions).ref_count(i)
                    != REF_COUNT_UNUSED
                ==> old(regions).ref_count(i) + 1
                    < REF_COUNT_MAX)
            ==>
            (forall |i: int| #![trigger final(regions).slot_owners[i]]
                final(regions).contains(i)
                && final(regions).ref_count(i)
                    != REF_COUNT_UNUSED
                ==> final(regions).ref_count(i) + 1 < REF_COUNT_MAX),
    )]
    pub fn new(pt: &'rcu PageTable<C>, guard: &'rcu dyn InAtomicMode, va: &Range<Vaddr>) -> Result<
        (Self, Tracked<CursorOwner<'rcu, C>>),
        PageTableError,
    > {
        proof {
            C::lemma_paging_consts_properties();
        }

        let valid = is_valid_range::<C>(va);
        if !valid || va.start >= va.end {
            return Err(PageTableError::InvalidVaddrRange(va.start, va.end));
        }
        if va.start % C::BASE_PAGE_SIZE != 0 || va.end % C::BASE_PAGE_SIZE != 0 {
            return Err(PageTableError::UnalignedVaddr);
        }
        // const { assert!(C::NR_LEVELS as usize <= MAX_NR_LEVELS) };

        proof {
            assert forall|i: int| 0 <= i < NR_ENTRIES implies pt_own.0.has_child(i) by {
                pt_own.pt_inv_unroll(i);
            };
        }

        Ok(
            #[verus_spec(with Tracked(pt_own), Ghost(root_guard), Tracked(regions), Tracked(guards))]
            locking::lock_range(pt, guard, va),
        )
    }

    /// Gets the current virtual address.
    pub fn virt_addr(&self) -> Vaddr
        returns
            self.va,
    {
        self.va
    }

    /// Queries the mapping at the current virtual address.
    ///
    /// If the cursor is pointing to a valid virtual address that is locked,
    /// it will return the virtual address range and the item at that slot.
    ///
    /// # Verified Properties
    /// ## Preconditions
    /// - **Safety Invariants**: the global safety invariants ([Self::invariants])
    /// must hold before the call.
    /// ## Postconditions
    /// - **Safety Invariants**: the global safety invariants hold after the call
    /// - **Correctness**: if the cursor is within `barrier_va`, the result will be `Ok`;
    /// otherwise it will be an error.
    /// - **Correctness**: if there is a mapping present ([Self::query_some_condition]),
    /// then the second field of the result will `Some(item)`, where `item` is the mapping,
    /// and the first field will give its range.
    /// - **Correctness**: if there is no mapping present, then the second field of the result will be
    /// 'None'.
    /// - **Safety**: all frames' relations with the metadata region are preserved.
    /// ## Safety
    /// - The global invariants ensure that the first node we pass through is already locked,
    /// and the loop invariant makes the same guarantee for subsequent nodes.
    /// - This function does not change anything in the metadata region except for incrementing
    /// the reference counts of nodes when it descends into them.
    #[verus_spec(res =>
        with Tracked(owner): Tracked<&mut CursorOwner<'rcu, C>>,
             Tracked(regions): Tracked<&mut MetaRegionOwners>,
             Tracked(guards): Tracked<&mut Guards>,
        requires
            old(self).invariants(*old(owner), *old(regions), *old(guards)),
            !old(self).query_panic_condition(*old(owner), *old(regions)),
        ensures
            final(self).invariants(*final(owner), *final(regions), *final(guards)),
            old(owner).in_barrier_va() ==> res is Ok,
            res matches Ok(state) ==>
                final(self).query_some_condition(*final(owner)) ==>
                final(self).query_some_ensures(*final(owner), state),
            res matches Ok(state) ==>
                !final(self).query_some_condition(*final(owner)) ==>
                final(self).query_none_ensures(*final(owner), state),
            old(owner)@.mappings == final(owner)@.mappings,
            final(self).va == old(self).va,
            // A query only descends, and descending does not move the
            // reassembled tree; see `CursorOwner::restore_to_level`.
            old(owner).held_tree_wf() ==> final(owner).held_tree_wf(),
    )]
    #[verifier::spinoff_prover]
    #[verifier::rlimit(200)]
    pub fn query(&mut self) -> Result<PagesState<C>, PageTableError> {
        hide(MetaSlotOwner::storage_perm);
        hide(MetaSlotOwner::vtable_ptr_perm);
        proof {
            C::lemma_paging_consts_properties();
            C::lemma_page_table_config_constant_properties();
        }
        if self.va >= self.barrier_va.end {
            return Err(PageTableError::InvalidVaddr(self.va));
        }
        proof {
            owner.lemma_barrier_va_bounds(self.va);
        }
        let rcu_guard = self.rcu_guard;

        let ghost initial_va = self.va;

        #[verus_spec(
            invariant
                !old(self).query_panic_condition(*old(owner), *old(regions)),
                self.invariants(*owner, *regions, *guards),
                old(regions).inv(),
                owner.in_barrier_va(),
                self.va == initial_va,
                initial_va == old(self).va,
                // Past the early out-of-range `Err`: the cursor stays in
                // range for the whole descent (it never moves its VA).
                self.va < self.barrier_va.end,
                self.barrier_va == old(self).barrier_va,
                old(owner)@.mappings == owner@.mappings,
                old(owner)@.cur_va == owner@.cur_va,
                PageTableOwner(owner.cur_subtree()).query_leaf(self.va)
                    == PageTableOwner(old(owner).cur_subtree()).query_leaf(old(self).va),
                forall|i: int|
                    #![trigger regions.slot_owners[i]]
                    old(regions).contains(i)
                        ==> regions.ref_count(i) == old(
                        regions,
                    ).ref_count(i),
                regions.slot_owners.dom() == old(regions).slot_owners.dom(),
                // A query installs no edges and retires none.
                regions.parentage == old(regions).parentage,
                forall|idx: int|
                    #![trigger regions.slot_owners[idx]]
                    old(regions).contains(idx) ==> {
                        &&& regions.slot_owners[idx].paths_in_pt == old(
                            regions,
                        ).slot_owners[idx].paths_in_pt
                        &&& regions.slot_owners[idx].slot_vaddr == old(
                            regions,
                        ).slot_owners[idx].slot_vaddr
                        &&& regions.slot_owners[idx].usage == old(regions).slot_owners[idx].usage
                        &&& regions.slot_owners[idx].ref_count_perm.id() == old(
                            regions,
                        ).slot_owners[idx].ref_count_perm.id()
                        &&& regions.ref_count(idx) >= old(regions).ref_count(idx)
                        &&& regions.slot_owners[idx].metadata_perm == old(
                            regions,
                        ).slot_owners[idx].metadata_perm
                        &&& regions.slot_owners[idx].in_list_perm.id() == old(
                            regions,
                        ).slot_owners[idx].in_list_perm.id()
                    },
                forall|k: int|
                    old(regions).slots.contains_key(k) ==> #[trigger] regions.slots.contains_key(k),
                forall|k: int|
                    old(regions).slots.contains_key(k) ==> old(regions).slots[k]
                        == #[trigger] regions.slots[k],
                // The descent carries the held tree unchanged: the bundles it
                // borrows it puts back, and `restore_to_level` undoes the
                // frame split that `push_level` performs.
                owner.guard_level == old(owner).guard_level,
                owner.held_bundles == old(owner).held_bundles,
                owner.restore_to_level(owner.guard_level) == old(owner).restore_to_level(
                    old(owner).guard_level,
                ),
            decreases self.level,
        )]
        loop {
            proof {
                C::lemma_paging_consts_properties();
                C::lemma_page_table_config_constant_properties();
            }
            let cur_va = self.va;
            let level = self.level;
            proof {
                owner.lemma_cur_node_locked(*guards);
            }

            #[verus_spec(with Tracked(owner), Tracked(regions))]
            let entry = self.cur_entry();

            proof {
                owner.lemma_cont_entry_metaregion_at(*regions, owner.level - 1);
                let cont = owner.continuations[owner.level - 1];
                cont.lemma_map_children_unroll(
                    PageTableOwner::<C>::metaregion_sound_pred(*regions),
                    cont.idx as int,
                );
            }
            let ghost owner_snap = *owner;
            let tracked mut continuation = owner.continuations.tracked_remove(owner.level - 1);
            let ghost cont0 = continuation;
            let tracked child_owner = continuation.tracked_take_child();
            let ghost regions_before_ref = *regions;

            let cur_child = {
                let tracked child_value = child_owner.tracked_borrow_value();
                #[verus_spec(with Tracked(child_value), Tracked(regions.tracked_borrow_slot_owner(entry.node.inner.start_paddr_spec()).metadata_perm.tracked_borrow()), Tracked(&*regions))]
                entry.to_ref()
            };

            proof {
                continuation.tracked_put_child(child_owner);
                cont0.take_put_child();
                owner.continuations.tracked_insert(owner.level - 1, continuation);
                assert(owner.metaregion_sound(regions_before_ref)) by {
                    reveal(CursorOwner::path_metaregion_sound);
                };
                owner.lemma_metaregion_slot_owners_preserved(regions_before_ref, *regions);
                assert(owner.continuations == owner_snap.continuations);
            }

            let item = match cur_child {
                ChildRef::PageTable(pt) => {
                    proof {
                        let cont = owner.continuations[owner.level - 1];
                        cont.lemma_map_children_unroll(
                            CursorOwner::node_unlocked(*guards, owner.barrier_va),
                            cont.idx as int,
                        );
                    }
                    let ghost owner_before_push = *owner;
                    let tracked mut continuation = owner.continuations.tracked_remove(
                        owner.level - 1,
                    );
                    let tracked mut child_owner = continuation.tracked_take_child();
                    let tracked mut child_node = {
                        let tracked child_value = child_owner.tracked_borrow_mut_value();
                        child_value.tracked_take_node()
                    };

                    let ghost guards0 = *guards;

                    // SAFETY: The `pt` must be locked and no other guards exist.

                    let guard = unsafe {
                        #[verus_spec(with Tracked(guards))]
                        pt.make_guard_unchecked(rcu_guard)
                    };

                    proof {
                        {
                            let tracked child_value = child_owner.tracked_borrow_mut_value();
                            child_value.tracked_put_node(child_node);
                        }
                        continuation.tracked_put_child(child_owner);
                        owner.continuations.tracked_insert(owner.level - 1, continuation);

                        owner.lemma_map_children_implies(
                            CursorOwner::node_unlocked(guards0, owner.barrier_va),
                            CursorOwner::node_unlocked_except(
                                *guards,
                                child_node.slot_vaddr(),
                                owner.barrier_va,
                            ),
                        );
                    }
                    #[verus_spec(with Tracked(owner), Tracked(regions), Tracked(guards))]
                    self.push_level(guard);

                    proof {
                        assert(PageTableOwner(owner_before_push.cur_subtree()).query_leaf(cur_va)
                            == PageTableOwner(owner.cur_subtree()).query_leaf(cur_va)) by {
                            reveal(PageTableOwner::query_leaf);
                            owner_before_push.lemma_cur_subtree_inv();
                        };
                        // Reassembling undoes the frame split.
                        owner_before_push.push_level_owner_restores(
                            guard,
                            owner_before_push.guard_level,
                        );
                    }
                    continue;
                },
                ChildRef::None => {
                    proof {
                        owner.lemma_cur_entry_absent_not_present();
                        reveal(PageTableOwner::query_leaf);
                    }
                    None
                },
                ChildRef::Frame(pa, ch_level, prop) => {
                    proof {
                        owner.lemma_cur_entry_frame_present();
                        assert(PageTableOwner(owner.cur_subtree()).query_leaf(cur_va) == Some(
                            owner.cur_entry_owner(),
                        )) by {
                            reveal(PageTableOwner::query_leaf);
                        };
                    }
                    let ghost owner_before_permission_take = *owner;
                    let tracked mut continuation = owner.continuations.tracked_remove(
                        owner.level - 1,
                    );
                    let tracked mut child_owner = continuation.tracked_take_child();
                    // The frame's item permission is in the node's lock bundle,
                    // which the cursor holds: borrow it out of the bundle for the
                    // clone, and put it back unchanged.
                    let ghost query_parent_addr = continuation.entry_own.node().slot_vaddr();
                    let ghost query_idx = continuation.idx as int;
                    let tracked query_bundle = owner.held_bundles.tracked_borrow_mut(
                        query_parent_addr,
                    );
                    let ghost query_bundle0 = *query_bundle;
                    proof {
                        owner_before_permission_take.lemma_cur_node_locked(*guards);
                        continuation.entry_own.tracked_borrow_node().tracked_lemma_holds(
                            &query_bundle,
                        );
                        let ghost lvl = owner_before_permission_take.level - 1;
                        owner_before_permission_take.lemma_inv_continuation(lvl);
                        owner_before_permission_take.continuations[lvl].lemma_inv_children_rel_unroll(
                        query_idx);
                    }
                    let tracked raw_permission = {
                        let tracked frame_perms = query_bundle.tracked_borrow_mut_frame_perms();
                        if frame_perms.contains_key(query_idx) {
                            Some(frame_perms.tracked_remove(query_idx))
                        } else {
                            None
                        }
                    };
                    proof {
                        // The bundle's permission is the one the tree's entry records.
                        let ghost node = continuation.entry_own.node();
                        assert(node.holds(query_bundle0));
                        assert(query_bundle0.value().slot_auth@ == node.slot_view@);
                        assert(child_owner.value().slot_snapshot() == node.slot_view@[query_idx]);
                        assert(raw_permission == child_owner.value().frame_permission());
                    }

                    // debug_assert_eq!(ch_level, level);
                    // SAFETY:
                    // This is part of (if `split_huge` happens) a page table item mapped
                    // with a previous call to `C::item_into_raw`, where:
                    //  - The physical address and the paging level match it;
                    //  - The item part is still mapped so we don't take its ownership.
                    //
                    // For page table configs that require the `AVAIL1` flag to be kept
                    // (currently, only kernel page tables), the callers of the unsafe
                    // `protect_next` method uphold this invariant.
                    let item = unsafe { C::item_from_raw(pa, level, prop, Tracked(raw_permission))
                    };

                    proof {
                        C::lemma_item_into_raw_roundtrip(pa, level, prop, Tracked(raw_permission));
                    }

                    let ghost old_regions = *regions;

                    proof {
                        let idx = frame_to_index(pa);
                        if raw_permission is Some {
                            old(regions).lemma_contains_valid_frame_paddr(pa);
                        }
                        if C::item_into_raw(item).3@ is Some && regions.ref_count(idx)
                            >= REF_COUNT_MAX {
                            assert(regions.contains(idx));
                            assert(old(regions).contains(idx));
                        }
                        owner_before_permission_take.lemma_cur_frame_clone_requires(
                            item,
                            pa,
                            level,
                            prop,
                            *regions,
                        );
                    }

                    #[verus_spec(with Tracked(regions), Ghost(pa))]
                    let cloned = Self::clone_item(&item);

                    let (_pa, _level, _prop, Tracked(restored_permission)) = C::item_into_raw(item);
                    proof {
                        let ghost query_bundle1 = query_bundle;
                        {
                            let tracked frame_perms = query_bundle.tracked_borrow_mut_frame_perms();
                            if restored_permission is Some {
                                frame_perms.tracked_insert(
                                    query_idx,
                                    restored_permission.tracked_unwrap(),
                                );
                            }
                            assert(*frame_perms =~= query_bundle0.value().frame_perms);
                        }
                        query_bundle0.lemma_with_value(query_bundle1.value(), query_bundle.value());
                        assert(query_bundle.value() == query_bundle0.value());
                        assert(*query_bundle == query_bundle0);
                        // Borrow ends here; the write put back what it took,
                        // so the map is the one we started with.
                        assert(owner.held_bundles =~= owner_before_permission_take.held_bundles);
                        continuation.tracked_put_child(child_owner);
                        owner.continuations.tracked_insert(owner.level - 1, continuation);
                        let idx = frame_to_index(pa);

                        if C::item_into_raw(item).3@ is Some {
                            owner.lemma_clone_item_preserves_invariants(old_regions, *regions, idx);
                        }
                    }

                    Some(cloned)
                },
            };

            proof {
                C::lemma_paging_consts_properties();
                C::lemma_page_table_config_constant_properties();
            }
            let size = page_size::<C>(level);

            proof {
                assert forall|e: EntryOwner<C>| #[trigger]
                    e.inv() && e.metaregion_sound(*old(regions)) implies e.metaregion_sound(
                    *regions,
                ) by {
                    if e.is_node() || (e.is_frame() && e.frame_is_tracked()) {
                        regions.lemma_contains_valid_frame_paddr(e.meta_slot_paddr().unwrap());
                    }
                    if e.is_frame() && !e.frame_is_tracked() {
                        e.lemma_untracked_frame_metaregion_sound(*regions);
                    } else if e.is_frame() {
                        let paddr = e.frame().mapped_pa;
                        let idx = frame_to_index(paddr);
                        C::lemma_perm_well_formed_with_region_preserved(
                            paddr,
                            Tracked(e.frame_permission()),
                            *old(regions),
                            *regions,
                        );
                    }
                    if e.is_frame() && e.parent_level > 1 {
                        C::lemma_huge_raw_item_untracked(
                            e.frame().mapped_pa,
                            e.parent_level,
                            e.frame().prop,
                            Tracked(e.frame_permission()),
                        );
                    }
                };

            }

            return Ok(
                (#[verus_spec(with Tracked(owner))]
                self.cur_va_range(), item),
            );
        }
    }

    /// Moves the cursor forward to the next mapped virtual address.
    ///
    /// Scans forward from the cursor's current position through up to `len`
    /// bytes looking for a mapped (non-absent) leaf entry. If one is found,
    /// returns `Some(va)` where `va` is that entry's address and the cursor
    /// stops there. Otherwise returns `None` and the cursor advances past
    /// the search window.
    ///
    /// This is equivalent to [`find_next_impl`](Self::find_next_impl) with
    /// `find_unmap_subtree = false` and `split_huge = false`: the cursor only
    /// stops at leaf (frame) entries and never splits huge pages.
    ///
    /// # Panics
    ///
    /// Panics if:
    ///  - the length is longer than the remaining range of the cursor;
    ///  - the length is not page-aligned.
    ///
    /// # Verified Properties
    /// ## Preconditions
    /// - **Safety Invariants**: the global safety invariants ([Self::invariants]) must hold.
    /// - **Liveness**: the function will panic if `len` is not page aligned or exceeds
    ///   the remaining locked range ([Self::find_next_panic_condition]).
    /// ## Postconditions
    /// - **Safety Invariants**: the global safety invariants hold after the call.
    /// - **Correctness**: if a frame is found, the returned address equals the cursor's
    ///   current position, the owner is within the locked range, and the cursor level
    ///   is below the guard level.
    /// - **Correctness**: the found entry is always a frame (never a node or absent).
    ///   If the old entry at the same VA was also a frame, its `prop` field is preserved.
    /// - **Correctness**: if no entry is found, the cursor advances at least `len` bytes
    ///   past its starting position.
    #[verus_spec(res =>
        with Tracked(owner): Tracked<&mut CursorOwner<'rcu, C>>,
             Tracked(regions): Tracked<&mut MetaRegionOwners>,
             Tracked(guards): Tracked<&mut Guards>,
        requires
            old(self).invariants(*old(owner), *old(regions), *old(guards)),
            // Delegates to `find_next_impl`, which diverges on the find-next
            // panic condition.
            !old(self).find_next_panic_condition(len),
        ensures
            final(self).invariants(*final(owner), *final(regions), *final(guards)),
            res is Some ==> {
                &&& res->0 == final(self).va
                &&& final(owner).level <= final(owner).guard_level
                &&& final(owner).in_barrier_va()
            },
            res is Some ==> Self::find_not_unmap_subtree_ensures(*old(owner), *final(owner)),
            res is None ==> {
                &&& final(self).va >= old(self).va + len
            },
            // `find_next` never splits, so the scan is pure navigation.
            old(owner).held_tree_wf() ==> final(owner).held_tree_wf(),
    )]
    pub fn find_next(&mut self, len: usize) -> Option<Vaddr> {
        #[verus_spec(with Tracked(owner), Tracked(regions), Tracked(guards))]
        self.find_next_impl(len, false, false)
    }

    pub open spec fn find_not_unmap_subtree_ensures(
        old_owner: CursorOwner<C>,
        new_owner: CursorOwner<C>,
    ) -> bool {
        let old_cur_entry = old_owner.cur_entry_owner();
        let new_cur_entry = new_owner.cur_entry_owner();
        {
            &&& new_cur_entry.is_frame()
            &&& old_cur_entry.is_frame() ==> new_cur_entry.frame().prop
                == old_cur_entry.frame().prop
        }
    }

    /// Moves the cursor forward to the next fragment in the range.
    ///
    /// See [`Self::find_next`] for more details. Other than the semantics
    /// provided by [`Self::find_next`], this method also supports finding non-
    /// leaf entries and splitting huge pages if necessary.
    ///
    /// `find_unmap_subtree` specifies whether the cursor should stop at the
    /// highest possible level for unmapping. If `false`, the cursor will only
    /// stop at leaf entries.
    ///
    /// `split_huge` specifies whether the cursor should split huge pages when
    /// it finds a huge page that is mapped over the required range (`len`).
    ///
    /// # Verified Properties
    /// ## Preconditions
    /// - **Safety Invariants**: the global safety invariants ([Self::invariants]) must hold.
    /// - **Liveness**: the function will panic if `len` is not page aligned or exceeds
    /// the remaining locked range ([Self::find_next_panic_condition]).
    /// ## Postconditions
    /// - **Safety Invariants**: the global safety invariants hold after the call.
    /// - **Safety**: the cursor's VA never decreases.
    /// - **Correctness**: the returned address reflects the cursor's position after the call.
    /// - **Correctness**: if the result is `Some`, then the current entry is not absent.
    /// - **Correctness**: the `split_huge` flag ensures that the current entry fits the remaining
    /// range, and the cursor position is aligned to `page_size(level)`.
    /// - **Correctness**: if the `split_huge` flag was used, the mappings in the page table
    /// are updated by splitting the next frame to the appropriate size.
    /// - **Correctness**: if the `find_unmap_subtree` flag is false, the found entry is a frame
    /// - **Correctness**: if the `find_unmap_subtree` flag is false, the found frame has the same
    /// `prop` field as the previous frame in that va (even if it is the result of a split).
    /// - **Correctness**: mappings in the page table are preserved except for the possible split.
    /// - **Correctness**: if no entry is found, the cursor advances at least `len` bytes past its starting position.
    /// - **Correctness**: no mappings exist prior to the found entry within the search range. If no
    /// entry is found, then no mappings exist in the search range at all.
    /// - **Liveness**: The cursor is within the locked range, at a safe level, and properly aligned,
    /// ready to map or protect a new frame.
    /// ## Safety
    /// - This function never accesses nodes outside the locked range, because it is impossible to
    /// create a cursor below the range, and if the cursor is above the range this function will always panic.
    #[verifier::rlimit(200)]
    #[verus_spec(res =>
        with Tracked(owner): Tracked<&mut CursorOwner<'rcu, C>>,
             Tracked(regions): Tracked<&mut MetaRegionOwners>,
             Tracked(guards): Tracked<&mut Guards>,
        requires
            old(self).invariants(*old(owner), *old(regions), *old(guards)),
            // The runtime `assert!`s diverge unless `len` is page-aligned and
            // the scan stays within the cursor's barrier.
            !old(self).find_next_panic_condition(len),
        ensures
            final(self).invariants(*final(owner), *final(regions), *final(guards)),
            final(self).barrier_va == old(self).barrier_va,
            final(self).guard_level == old(self).guard_level,
            final(self).va >= old(self).va,
            res is Some ==> {
                &&& res->0 == final(self).va
                &&& final(owner).level <= final(owner).guard_level
                &&& final(owner).in_barrier_va()
                &&& final(self).va < old(self).va + len
            },
            res is Some ==> !final(owner).cur_entry_owner().is_absent(),
            !split_huge ==> final(owner)@.mappings == old(owner)@.mappings,
            res is Some && split_huge ==> {
                &&& final(owner)@.mappings == (CursorView { cur_va: final(self).va, ..old(owner)@ }).split_while_huge(page_size::<C>(final(self).level)).mappings
                &&& final(self).va + page_size::<C>(final(self).level) <= old(self).va + len
                &&& nat_align_down(final(self).va as nat, page_size::<C>(final(self).level) as nat) as usize == final(self).va
            },
            res is Some && !find_unmap_subtree ==> Self::find_not_unmap_subtree_ensures(*old(owner), *final(owner)),
            res is Some && final(owner).cur_entry_owner().is_node() ==>
                final(owner)@.mappings == old(owner)@.mappings,
            res is Some && find_unmap_subtree && final(owner).cur_entry_owner().is_node()
                ==> C::TOP_LEVEL_CAN_UNMAP || final(self).level < C::NR_LEVELS,
            old(owner)@.mappings.filter(|m: Mapping|
                old(self).va <= m.va_range.start < final(self).va) == Set::<Mapping>::empty(),
            res is None ==> {
                &&& final(self).va >= old(self).va + len
                &&& final(owner)@.mappings == old(owner)@.mappings
            },
            res is Some && final(self).va > old(self).va ==> !old(owner)@.present(),
            // Navigating does not move the reassembled tree; splitting grafts
            // a fresh node into it, on a new edge of the cursor's own node.
            // Either way the held tree survives.
            old(owner).held_tree_wf() ==> final(owner).held_tree_wf(),
    )]
    #[verifier::spinoff_prover]
    fn find_next_impl(&mut self, len: usize, find_unmap_subtree: bool, split_huge: bool) -> Option<
        Vaddr,
    > {
        hide(page_table_managed_start_spec);
        hide(page_table_managed_end_spec);
        hide(page_table_coverage_end_spec);
        hide(page_size_spec);
        hide(<CursorOwner as Inv>::inv);
        hide(MetaSlotOwner::storage_perm);
        hide(MetaSlotOwner::vtable_ptr_perm);
        hide(<MetaRegionOwners as Inv>::inv);
        hide(CursorContinuation::inv_children);
        // Keep solver tuning for this scan proof local to the function.
        hide(CursorContinuation::inv_children_rel);
        hide(CursorContinuation::pt_inv_children);
        hide(CursorContinuation::view_mappings);
        hide(CursorOwner::view_mappings);
        hide(CursorView::split_while_huge);
        proof {
            C::lemma_paging_consts_properties();
            C::lemma_page_table_config_constant_properties();
        }
        assert_eq!(len % C::BASE_PAGE_SIZE, 0);
        proof {
            // Connects the configured page size to the global `PAGE_SIZE` used below.
            assert(C::BASE_PAGE_SIZE == PAGE_SIZE);
            assert(len % PAGE_SIZE == 0);
        }

        assert!(
            len <= self.barrier_va.end - self.va,
            "len exceeds remaining cursor range"
        );

        let end = self.va + len;

        let rcu_guard = self.rcu_guard;

        proof {
            owner.view_preserves_inv();
        }

        // Track whether a split occurred during the loop.
        let ghost mut split_happened: bool = false;

        while self.va < end
            invariant
                1 <= C::NR_LEVELS <= MAX_NR_LEVELS,
                C::BASE_PAGE_SIZE == 4096,
                C::PTE_SIZE == 8,
                owner.inv(),
                self.inv(),
                self.wf(*owner),
                regions.inv(),
                old(owner)@.inv(),
                self.va >= old(self).va,
                end == old(self).va + len,
                end % PAGE_SIZE == 0,
                end <= self.barrier_va.end,
                !old(self).find_next_panic_condition(len),
                self.barrier_va == old(self).barrier_va,
                self.guard_level == old(self).guard_level,
                self.va > self.barrier_va.end ==> owner.set_va_in_node(self.barrier_va.end).inv(),
                owner.children_not_locked(*guards),
                owner.nodes_locked(*guards),
                guards.held_bundles_wf(owner.held_bundles),
                owner.metaregion_sound(*regions),
                !owner.popped_too_high,
                old(owner)@.cur_va == old(self).va,
                !split_huge ==> !split_happened,
                !split_happened ==> owner@.mappings == old(owner)@.mappings,
                old(owner)@.mappings.filter(|m: Mapping| old(self).va <= m.va_range.start < self.va)
                    == Set::<Mapping>::empty(),
                split_happened ==> owner.cur_entry_owner().is_frame(),
                split_happened ==> self.va < end,
                split_happened && old(owner).cur_entry_owner().is_frame()
                    ==> owner.cur_entry_owner().frame().prop == old(
                    owner,
                ).cur_entry_owner().frame().prop,
                split_happened ==> owner@.mappings == (CursorView {
                    cur_va: self.va,
                    ..old(owner)@
                }).split_while_huge(page_size::<C>(self.level)).mappings,
                !split_happened && old(owner).cur_entry_owner().is_frame()
                    ==> owner.cur_entry_owner().is_frame() && owner.cur_entry_owner().frame().prop
                    == old(owner).cur_entry_owner().frame().prop,
                self.va > old(self).va ==> !old(owner)@.present(),
                owner.guard_level == old(owner).guard_level,
                // Descending, advancing and ascending leave the reassembled
                // tree where it is; splitting grafts a node into it. Both keep
                // it well formed.
                owner.level <= owner.guard_level,
                owner.held_tree_wf(),
            decreases owner.max_steps(),
        {
            let ghost owner0 = *owner;
            proof {
                C::lemma_paging_consts_properties();
                C::lemma_page_table_config_constant_properties();
                owner.lemma_barrier_va_bounds(self.va);
                owner.lemma_cur_pte_index();
                owner.lemma_in_barrier_va_level_le_guard_level();
                owner.lemma_inv_continuation(owner.level - 1);
                assert(owner.continuations[owner.level - 1].all_some()
                    && owner.continuations[owner.level - 1].level() == owner.level) by {
                    reveal(<CursorOwner as Inv>::inv);
                };
            }
            let ghost cursor0 = *self;
            let ghost baseline_view = CursorView { cur_va: owner0.va, ..old(owner)@ };
            proof {
                lemma_page_size_ge_base::<C>(owner0.level);
                baseline_view.lemma_split_while_huge_preserves_cur_va(page_size::<C>(owner0.level));
            }

            let cur_va = self.va;
            #[verus_spec(with Tracked(owner))]
            let cur_va_range = self.cur_va_range();
            let cur_entry_fits_range = cur_va == cur_va_range.start && cur_va_range.end <= end;

            proof {
                owner.lemma_cont_entry_metaregion_at(*regions, owner.level - 1);
                owner.lemma_children_not_locked_unroll(*guards);
                let cont = owner.continuations[owner.level - 1];
                cont.lemma_inv_children_unroll(cont.idx as int);
                cont.lemma_inv_children_rel_unroll(cont.idx as int);
                cont.lemma_pt_inv_children_unroll(cont.idx as int);
                cont.lemma_map_children_unroll(
                    PageTableOwner::<C>::metaregion_sound_pred(*regions),
                    cont.idx as int,
                );
                cont.lemma_map_children_unroll(
                    CursorOwner::node_unlocked(*guards, owner.barrier_va),
                    cont.idx as int,
                );
            }
            proof {
                owner.lemma_cur_node_locked(*guards);
            }
            #[verus_spec(with Tracked(owner), Tracked(regions))]
            let mut cur_entry = self.cur_entry();

            let tracked mut continuation = owner.continuations.tracked_remove(owner.level - 1);
            let ghost cont0 = continuation;
            let tracked child_owner = continuation.tracked_take_child();

            let ghost regions_before_ref = *regions;

            let cur_child = {
                proof {
                    assert(!regions.slot_owner(
                        cur_entry.node.inner.start_paddr_spec(),
                    ).metadata_perm.is_resource_vacant()) by {
                        reveal(<MetaRegionOwners as Inv>::inv);
                    };
                }
                #[verus_spec(with Tracked(child_owner.tracked_borrow_value()), Tracked(regions.tracked_borrow_slot_owner(cur_entry.node.inner.start_paddr_spec()).metadata_perm.tracked_borrow()), Tracked(&*regions))]
                cur_entry.to_ref()
            };

            proof {
                continuation.tracked_put_child(child_owner);
                assert(continuation.children == cont0.children);
                owner.continuations.tracked_insert(owner.level - 1, continuation);
                assert(owner.continuations == owner0.continuations);
                owner.lemma_metaregion_slot_owners_preserved(regions_before_ref, *regions);
            }

            match cur_child {
                ChildRef::PageTable(pt) => {
                    if find_unmap_subtree && cur_entry_fits_range && (C::TOP_LEVEL_CAN_UNMAP
                        || self.level != C::NR_LEVELS) {
                        proof {
                            if split_huge {
                                if !split_happened {
                                    owner.lemma_split_while_huge_at_level_noop();
                                }
                            }
                            if !C::TOP_LEVEL_CAN_UNMAP {
                                C::lemma_paging_consts_properties();
                                C::lemma_page_table_config_constant_properties();
                            }
                        }
                        return Some(cur_va);
                    }
                    proof {
                        owner.lemma_children_not_locked_unroll(*guards);
                        // The child node overlaps the barrier range, so the
                        // cursor holds its lock bundle.
                        assert(owner.in_barrier_va());
                        owner.lemma_cur_entry_overlaps_barrier();
                        let cont = owner.continuations[owner.level - 1];
                        cont.lemma_map_children_unroll(
                            CursorOwner::node_unlocked(*guards, owner.barrier_va),
                            owner.index() as int,
                        );
                        assert(owner.cur_entry_owner().node().held_in(*guards));
                    }

                    let tracked mut continuation = owner.continuations.tracked_remove(
                        owner.level - 1,
                    );
                    let ghost cont0 = continuation;
                    let tracked mut child_owner = continuation.tracked_take_child();

                    let tracked mut parent_node_owner = continuation.entry_own.tracked_take_node();
                    let tracked mut child_node_owner = {
                        let tracked child_value = child_owner.tracked_borrow_mut_value();
                        child_value.tracked_take_node()
                    };
                    proof {
                        // The cursor holds the child's lock bundle.
                        child_node_owner.lemma_held_bundle(*guards, owner.held_bundles);
                        child_node_owner.tracked_lemma_holds(
                            owner.held_bundles.tracked_borrow(child_node_owner.slot_vaddr()),
                        );
                    }

                    let ghost guards0 = *guards;

                    // SAFETY: The `pt` must be locked and no other guards exist.
                    let mut pt_guard = unsafe {
                        #[verus_spec(with Tracked(guards))]
                        pt.make_guard_unchecked(rcu_guard)
                    };

                    proof {
                        assert(!regions.slot_owner(
                            pt_guard.inner.start_paddr_spec(),
                        ).metadata_perm.is_resource_vacant()) by {
                            reveal(<MetaRegionOwners as Inv>::inv);
                        };
                    }
                    #[verus_spec(with Tracked(&child_node_owner),
                        Tracked(owner.held_bundles.tracked_borrow(child_node_owner.slot_vaddr())),
                        Tracked(regions.tracked_borrow_slot_owner(pt_guard.inner.start_paddr_spec()).metadata_perm.tracked_borrow()))]
                    let nr_children = pt_guard.nr_children();

                    proof {
                        {
                            let tracked child_value = child_owner.tracked_borrow_mut_value();
                            child_value.tracked_put_node(child_node_owner);
                        }
                        OwnerSubtree::<C>::lemma_ext_equal(child_owner, cont0.take_child().0);
                        continuation.tracked_put_child(child_owner);
                        cont0.take_put_child();
                        continuation.entry_own.tracked_put_node(parent_node_owner);

                        owner.continuations.tracked_insert(self.level - 1, continuation);

                        owner.lemma_map_children_implies(
                            CursorOwner::node_unlocked(guards0, owner.barrier_va),
                            CursorOwner::node_unlocked_except(
                                *guards,
                                child_node_owner.slot_vaddr(),
                                owner.barrier_va,
                            ),
                        );
                    }

                    if (nr_children != 0) {
                        proof {
                            owner.lemma_cur_entry_node_implies_level_gt_1();
                        }

                        let ghost owner_before_push = *owner;
                        #[verus_spec(with Tracked(owner), Tracked(regions), Tracked(guards))]
                        self.push_level(pt_guard);
                        proof {
                            owner_before_push.push_level_owner_restores(
                                pt_guard,
                                owner_before_push.guard_level,
                            );
                            assert(owner.held_tree_wf() == owner_before_push.held_tree_wf());
                        }
                    } else {
                        let ghost guards_before_drop = *guards;
                        let ghost locked_addr = child_node_owner.slot_vaddr();

                        proof_decl! {
                            let tracked guard_obl = pt_guard.tracked_redeem(guards);
                        }
                        proof_with!(Tracked(guard_obl));
                        let _ = vstd_extra::drop_tracking::ManuallyDrop::new(pt_guard);

                        proof {
                            owner.lemma_map_children_implies(
                                CursorOwner::node_unlocked_except(
                                    guards_before_drop,
                                    locked_addr,
                                    owner.barrier_va,
                                ),
                                CursorOwner::node_unlocked(*guards, owner.barrier_va),
                            );
                            owner.lemma_move_forward_increases_va();
                            owner.lemma_move_forward_not_popped_too_high();
                            let ghost subtree = owner.cur_subtree();
                            owner.lemma_inv_continuation(owner.level - 1);
                            owner.continuations[owner.level - 1].lemma_pt_inv_children_unroll(
                                owner.index() as int,
                            );
                            PageTableOwner(subtree).lemma_view_rec_nr_children_zero_empty(
                                subtree.value().path,
                            );
                            owner.lemma_cur_subtree_eq_filtered_mappings();
                        }

                        let ghost cur_slot_size = page_size::<C>(self.level);
                        let ghost owner_before_move = *owner;
                        let ghost va_before_move = self.va;
                        #[verus_spec(with Tracked(owner), Tracked(regions), Tracked(guards))]
                        self.move_forward();

                        proof {
                            owner_before_move.lemma_frame_indices_bounded();
                            owner_before_move.move_forward_owner_restores();
                            assert(owner.held_tree_wf() == owner_before_move.held_tree_wf());
                            owner_before_move.lemma_move_forward_owner_preserves_mappings();
                            if !split_happened {
                                assert(owner@.mappings == old(owner)@.mappings);
                                let ghost aligned_start = nat_align_down(
                                    va_before_move as nat,
                                    cur_slot_size as nat,
                                ) as Vaddr;
                                lemma_nat_align_down_sound(
                                    va_before_move as nat,
                                    cur_slot_size as nat,
                                );
                                owner_before_move.lemma_va_plus_page_size_no_overflow(
                                    owner_before_move.level,
                                );
                                lemma_extend_empty_mapping_range(
                                    old(owner)@.mappings,
                                    old(self).va,
                                    va_before_move,
                                    aligned_start,
                                    aligned_start + cur_slot_size as usize,
                                    self.va,
                                );
                                if va_before_move == old(self).va {
                                    owner_before_move.lemma_cur_subtree_empty_not_present();
                                }
                            }
                        }
                    }

                    continue;
                },
                ChildRef::None => {
                    let ghost cur_slot_size = page_size::<C>(self.level);
                    proof {
                        owner.lemma_move_forward_increases_va();
                        owner.lemma_move_forward_not_popped_too_high();
                        let ghost subtree = owner.cur_subtree();
                        PageTableOwner(subtree).lemma_view_rec_absent_empty(subtree.value().path);
                        owner.lemma_cur_subtree_eq_filtered_mappings();
                    }

                    let ghost owner_before_move = *owner;
                    let ghost va_before_move = self.va;
                    #[verus_spec(with Tracked(owner), Tracked(regions), Tracked(guards))]
                    self.move_forward();

                    proof {
                        owner_before_move.lemma_frame_indices_bounded();
                        owner_before_move.move_forward_owner_restores();
                        assert(owner.held_tree_wf() == owner_before_move.held_tree_wf());
                        owner_before_move.lemma_move_forward_owner_preserves_mappings();
                        if !split_happened {
                            assert(owner@.mappings == old(owner)@.mappings);
                            let ghost aligned_start = nat_align_down(
                                va_before_move as nat,
                                cur_slot_size as nat,
                            ) as Vaddr;
                            lemma_nat_align_down_sound(va_before_move as nat, cur_slot_size as nat);
                            owner_before_move.lemma_va_plus_page_size_no_overflow(
                                owner_before_move.level,
                            );

                            lemma_extend_empty_mapping_range(
                                old(owner)@.mappings,
                                old(self).va,
                                va_before_move,
                                aligned_start,
                                aligned_start + cur_slot_size as usize,
                                self.va,
                            );
                            if va_before_move == old(self).va {
                                owner_before_move.lemma_cur_entry_absent_not_present();
                            }
                        }
                    }
                    continue;
                },
                ChildRef::Frame(_, _, _) => {
                    if cur_entry_fits_range || !split_huge {
                        proof {
                            if split_huge {
                                if !split_happened {
                                    owner.lemma_split_while_huge_at_level_noop();
                                }
                            }
                        }
                        return Some(cur_va);
                    }
                    proof {
                        owner.lemma_cur_node_locked(*guards);
                        // The spine's held-ness, taken while the owner is whole.
                        owner.tracked_lemma_spine_held(*guards, *regions);
                    }
                    let ghost cells_pre_split = owner.held_bundles;
                    let ghost parent_addr = owner.cur_node_addr();
                    let tracked mut continuation = owner.continuations.tracked_remove(
                        owner.level - 1,
                    );
                    let ghost regions_pre_split = *regions;
                    let ghost guards_pre_split = *guards;
                    let ghost cont_pre_split = continuation;
                    let ghost parent_pre_split = continuation.entry_own.node();
                    let tracked mut child_owner = continuation.tracked_take_child();
                    // Mutated in place: the bundle never leaves `bundles`.
                    let tracked mut parent_bundle = owner.held_bundles.tracked_borrow_mut(
                        parent_addr,
                    );
                    proof {
                        continuation.entry_own.tracked_borrow_node().tracked_lemma_holds(
                            &parent_bundle,
                        );
                    }
                    proof_decl! {
                        let tracked split_bundle: Option<PtBundle>;
                    }

                    proof {
                        assert(continuation.entry_own.node().level() > 1) by {
                            owner0.frame_not_fits_implies_level_gt_1(
                                cur_entry_fits_range,
                                cur_va,
                                end,
                            );
                        };
                    }
                    let split_child = {
                        #[verus_spec(with Tracked(&mut child_owner), Tracked(continuation.entry_own.tracked_borrow_mut_node()),
                            Tracked(&mut parent_bundle), Tracked(regions), Tracked(guards) => Tracked(split_bundle))]
                        cur_entry.split_if_mapped_huge(rcu_guard)
                    };
                    let split_child = split_child.expect("The entry must be a huge page");
                    proof {
                        continuation.entry_own.node().lemma_holds_inv_bundle(*parent_bundle);
                    }
                    proof {
                        // Borrow ended; the parent's bundle is already in place,
                        // so only the new node's has to be added.
                        let ghost new_addr = child_owner.value().node().slot_vaddr();
                        let tracked new_bundle = split_bundle.tracked_unwrap();
                        guards_pre_split.lemma_held_bundles_wf_replace(
                            cells_pre_split,
                            parent_addr,
                            owner.held_bundles[parent_addr],
                        );
                        guards_pre_split.lemma_held_bundles_wf_insert(
                            *guards,
                            owner.held_bundles,
                            new_addr,
                            new_bundle,
                        );
                        owner.held_bundles.tracked_insert(new_addr, new_bundle);
                    }
                    proof {
                        let ghost reconstructed_entry_own = EntryOwner {
                            kind: EntryOwnerKind::Node(continuation.entry_own.node()),
                            ..cont0.entry_own
                        };
                        CursorContinuation::<'rcu, C>::lemma_rel_children_from_node_matching(
                            &cur_entry,
                            child_owner.value(),
                            continuation.entry_own.node(),
                            continuation.guard,
                            reconstructed_entry_own,
                            cont0.idx,
                        );

                        continuation.tracked_put_child(child_owner);
                        continuation.lemma_continuation_inv_holds_after_child_restore(
                            cont_pre_split,
                            parent_pre_split,
                        );
                        owner.continuations.tracked_insert(owner.level - 1, continuation);

                        owner0.lemma_metaregion_preserved(owner0, regions_pre_split, *regions);
                        owner0.lemma_replace_preserves_cursor_inv_metaregion(*owner, *regions);
                        owner.lemma_replaced_child_preserves_map_full_tree(
                            owner0,
                            CursorOwner::node_unlocked(guards_pre_split, owner.barrier_va),
                            CursorOwner::node_unlocked_except(
                                *guards,
                                owner.cur_entry_owner().node().slot_vaddr(),
                                owner.barrier_va,
                            ),
                        );
                        assert(owner.continuations[owner.level - 1].level() == owner.level) by {
                            reveal(<CursorOwner as Inv>::inv);
                        };
                        owner.lemma_split_current_mappings(owner0);
                        assert forall|i: int| 0 <= i < C::NR_LEVELS implies (
                        #[trigger] self.path[i]) == cursor0.path[i] by {
                            if i == owner0.level - 1 {
                                assert(self.path[i] == Some(cursor0.path[i]->0));
                            }
                        };
                        owner0.lemma_max_steps_partial_eq(*owner, owner.level as usize);
                        owner.lemma_cur_entry_node_implies_level_gt_1();
                    }

                    proof {
                        // **The held tree, across the split.** The parent's
                        // bundle gained one edge and moved nothing else; the node
                        // hung on it is one the thread now holds, under the
                        // same parentage authority, and all of its own children
                        // are frames, so there is nothing below it to hold.
                        if owner0.held_tree_wf() {
                            let cont_new = owner.continuations[owner.level - 1];
                            let fresh =
                                cont_new.children[cont_pre_split.idx as int]->0.value().node();
                            reveal(CursorOwner::nodes_locked);
                            assert(owner0.continuations[owner0.level - 1].node_locked(
                                guards_pre_split,
                            ));
                            assert(guards_pre_split.lock_held(parent_addr));
                            // The cursor's own node is live, the fresh one's
                            // slot was not, so they are different addresses.
                            owner0.lemma_cont_entry_metaregion_at(
                                regions_pre_split,
                                owner0.level - 1,
                            );
                            assert(parent_addr != fresh.slot_vaddr());
                            assert(owner.held_bundles =~= cells_pre_split.insert(
                                parent_addr,
                                owner.held_bundles[parent_addr],
                            ).insert(fresh.slot_vaddr(), owner.held_bundles[fresh.slot_vaddr()]));
                            cont_new.entry_own.node().lemma_held_node_auth(
                                owner.held_bundles[parent_addr],
                                *regions,
                            );
                            fresh.lemma_held_node_auth(
                                owner.held_bundles[fresh.slot_vaddr()],
                                *regions,
                            );
                            assert(held_nodes_wf_rec(
                                cont_new.children[cont_pre_split.idx as int]->0,
                                owner.held_bundles,
                                (owner0.level - 1) as nat,
                            ));
                            lemma_graft_preserves_held_tree_wf(
                                owner0,
                                *owner,
                                guards_pre_split,
                                regions_pre_split,
                                fresh,
                            );
                        }
                    }

                    let ghost owner_before_push = *owner;
                    #[verus_spec(with Tracked(owner), Tracked(regions), Tracked(guards))]
                    self.push_level(split_child);

                    proof {
                        // Descending into the node just grafted does not move
                        // the tree it was grafted into.
                        owner_before_push.push_level_owner_restores(
                            split_child,
                            owner_before_push.guard_level,
                        );
                        assert(owner.held_tree_wf() == owner_before_push.held_tree_wf());
                        lemma_page_size_next::<C>(self.level);
                        C::lemma_paging_consts_properties();
                        C::lemma_page_table_config_constant_properties();
                        lemma_page_size_ge_base::<C>(owner0.level);
                        lemma_page_size_ge_base::<C>(self.level);
                        lemma_page_size_divides::<C>(self.level, owner0.level);
                        assert(owner.cur_entry_owner().is_frame()) by {
                            reveal(<CursorOwner as Inv>::inv);
                        };
                        owner.find_next_split_push_equals_split_while_huge(owner0@);
                        let baseline = CursorView { cur_va: self.va, ..old(owner)@ };
                        baseline.lemma_split_while_huge_compose(
                            page_size::<C>(owner0.level),
                            page_size::<C>(self.level),
                        );
                        assert(old(owner).cur_entry_owner().is_frame()
                            ==> owner.cur_entry_owner().frame().prop == old(
                            owner,
                        ).cur_entry_owner().frame().prop) by {
                            reveal(<CursorOwner as Inv>::inv);
                        };
                        split_happened = true;
                    }

                    continue;
                },
            }
        }

        // If the last entry is absent or empty, but `barrier_va.end` sits in
        // the middle, `self.move_forward()` will set `self.va` to exceed
        // `barrier_va.end`. We fix it and ensure `self.va <= barrier_va.end`.
        if self.va > self.barrier_va.end {
            self.va = self.barrier_va.end;
            proof {
                reveal(<CursorOwner as Inv>::inv);
                let ghost before_clamp = *owner;
                let tracked mut cont = owner.continuations.tracked_remove(owner.level - 1);
                cont.idx = pte_index_spec::<C>(self.va, owner.level);
                owner.continuations.tracked_insert(owner.level - 1, cont);
                assert(owner.continuations == before_clamp.continuations.insert(
                    owner.level - 1,
                    cont,
                ));
                owner.va = self.va;
                owner.popped_too_high = false;
                assert(*owner == before_clamp.set_va_in_node(self.va));
                reveal(CursorContinuation::map_children);
                reveal(CursorOwner::path_metaregion_sound);
                reveal(CursorOwner::view_mappings);
                reveal(CursorContinuation::view_mappings);
                assert(cont.view_mappings() == before_clamp.continuations[owner.level
                    - 1].view_mappings());
                let views = owner.continuations.filter_keys(
                    |i| owner.level - 1 <= i < C::NR_LEVELS,
                ).map_values(|c: CursorContinuation<'rcu, C>| c.view_mappings());
                let old_views = before_clamp.continuations.filter_keys(
                    |i| before_clamp.level - 1 <= i < C::NR_LEVELS,
                ).map_values(|c: CursorContinuation<'rcu, C>| c.view_mappings());
                assert(views =~= old_views);
                assert(owner@.mappings == before_clamp@.mappings);
                before_clamp.set_va_in_node_restores(self.va, before_clamp.guard_level);
                assert(owner.held_tree_wf() == before_clamp.held_tree_wf());
            }
        }
        None
    }

    /// Jumps to the given virtual address.
    /// If the target address is out of the range, this method will return `Err`.
    ///
    /// # Panics
    ///
    /// This method panics if the address has bad alignment.
    ///
    /// # Verified Properties
    /// ## Preconditions
    /// - **Safety Invariants**: the global safety invariants ([Self::invariants]) must hold.
    /// - **Safety**: the function will panic if `va` is not page aligned ([Self::jump_panic_condition]).
    /// ## Postconditions
    /// - **Safety Invariants**: the global safety invariants hold after the call.
    /// - **Correctness**: if `va` is within the barrier range, the result is `Ok` and the
    ///   cursor's VA is set to exactly `va`.
    /// - **Correctness**: if `va` is outside the barrier range, the result is `Err`.
    /// ## Safety
    /// - The mappings in the page table are unchanged; `jump` only repositions the cursor
    ///   by ascending to a common ancestor and updating the slot index within a node.
    /// - On a successful jump the cursor is guaranteed to be within the locked range, so
    ///   it will be safe to use.
    #[verifier::rlimit(200)]
    #[verus_spec(res =>
        with Tracked(owner): Tracked<&mut CursorOwner<'rcu, C>>,
             Tracked(regions): Tracked<&mut MetaRegionOwners>,
             Tracked(guards): Tracked<&mut Guards>,
        requires
            old(self).invariants(*old(owner), *old(regions), *old(guards)),
            !old(self).jump_panic_condition(va),
        ensures
            final(self).invariants(*final(owner), *final(regions), *final(guards)),
            final(self).barrier_va.start <= va < final(self).barrier_va.end ==> {
                &&& res is Ok
                &&& final(self).va == va
            },
            !(final(self).barrier_va.start <= va < final(self).barrier_va.end) ==> res is Err,
            // A jump only ascends, and the reassembled tree does not move
            // while it does. Conditional on starting at or below the guard:
            // above it `held_tree_wf` is already false (the tree it names is
            // rooted at a node the cursor does not hold), so there is nothing
            // there to preserve.
            old(self).level <= old(self).guard_level && old(owner).held_tree_wf()
                ==> final(owner).held_tree_wf(),
    )]
    #[verifier::spinoff_prover]
    pub fn jump(&mut self, va: Vaddr) -> Result<(), PageTableError> {
        hide(CursorContinuation::inv_children_rel);
        hide(CursorContinuation::inv_children);
        hide(CursorContinuation::pt_inv_children);
        proof {
            C::lemma_paging_consts_properties();
            C::lemma_page_table_config_constant_properties();
        }
        assert_eq!(va % PAGE_SIZE, 0);

        if !self.barrier_va.contains(&va) {
            return Err(PageTableError::InvalidVaddr(va));
        }
        #[verus_spec(
            invariant
                owner.inv(),
                self.inv(),
                self.wf(*owner),
                regions.inv(),
                owner.children_not_locked(*guards),
                owner.nodes_locked(*guards),
                guards.held_bundles_wf(owner.held_bundles),
                owner.metaregion_sound(*regions),
                self.barrier_va.start <= va < self.barrier_va.end,
                va % PAGE_SIZE == 0,
                !old(self).jump_panic_condition(va),
                self.va == old(self).va,
                self.barrier_va == old(self).barrier_va,
                self.guard_level == old(self).guard_level,
                old(self).level <= self.level,
                // Structural accumulator: every guard-level node already
                // popped past failed to contain `va`.
                forall|k: PagingLevel|
                    #![trigger old(self).jump_node_holds(k, va)]
                    old(self).level <= k < self.level && k <= self.guard_level ==> !old(
                        self,
                    ).jump_node_holds(k, va),
                // The reassembled tree does not move while the cursor stays
                // at or below the guard: `pop_level` restores the child into
                // the parent that `restore_to_level` would have restored it
                // into anyway.
                //
                // One pop past the guard is reachable -- the loop takes it
                // and then panics in the next `pop_level` -- so the bound is
                // `guard_level + 1` and the tree clause is conditional. The
                // `Ok` exit is below the guard, which is what the
                // postcondition needs.
                // One pop past the guard is reachable -- the loop takes it
                // and then panics in the next `pop_level` -- so the bound is
                // `guard_level + 1` and the tree clause is conditional. The
                // `Ok` exit is at or below the guard, which is what
                // `Cursor::invariants` needs.
                self.level <= self.guard_level + 1,
                // Carried explicitly: under loop isolation the body does not
                // see the function's precondition.
                old(owner).held_tree_wf(),
                owner.guard_level == old(owner).guard_level,
                owner.held_bundles == old(owner).held_bundles,
                self.level <= self.guard_level ==> owner.restore_to_level(
                    owner.guard_level,
                ).as_subtree() == old(owner).restore_to_level(
                    old(owner).guard_level,
                ).as_subtree(),
            decreases C::NR_LEVELS - self.level,
        )]
        loop {
            proof {
                C::lemma_paging_consts_properties();
                C::lemma_page_table_config_constant_properties();
            }
            let node_size = page_size::<C>(self.level + 1);
            let node_start = self.va.align_down(node_size);

            if self.level <= self.guard_level && node_start <= va && va - node_start < node_size {
                proof {
                    assert(old(self).jump_node_holds(self.level, va));
                    owner.lemma_barrier_va_bounds(va);
                    owner.lemma_locked_range_span();
                    lemma_page_size_ge_base::<C>((self.level + 1) as PagingLevel);
                    lemma_page_size_divides::<C>(
                        (self.level + 1) as PagingLevel,
                        (self.guard_level + 1) as PagingLevel,
                    );
                    lemma_nat_align_down_monotone(
                        owner.prefix as nat,
                        node_size as nat,
                        page_size::<C>((self.guard_level + 1) as PagingLevel) as nat,
                    );
                    lemma_mod_0_add(
                        owner.prefix as int,
                        page_size::<C>((self.guard_level + 1) as PagingLevel) as int,
                        node_size as int,
                    );
                    lemma_nat_align_down_sound(self.va as nat, node_size as nat);
                }
                let ghost old_va = self.va;
                self.va = va;
                proof {
                    C::lemma_paging_consts_properties();
                    C::lemma_page_table_config_constant_properties();
                    // At level == C::NR_LEVELS the quantifier in set_va_in_node is vacuous.
                    if self.level < C::NR_LEVELS as PagingLevel {
                        lemma_same_node_pte_indices_match::<C>(va, old_va, node_start, self.level);
                    }
                    lemma_same_node_vaddr_leading_part_match::<C>(
                        va,
                        old_va,
                        node_start,
                        self.level,
                    );

                    let ghost owner_before_set = *owner;
                    owner.tracked_set_vaddr_in_node(va);
                    assert(owner.children_not_locked(*guards) && owner.metaregion_sound(*regions))
                        by {
                        reveal(CursorContinuation::map_children);
                        reveal(CursorOwner::path_metaregion_sound);
                    };
                    // Repositioning within the node moves `idx`, which the
                    // subtree does not depend on.
                    owner_before_set.set_va_in_node_restores(va, owner_before_set.guard_level);
                    // The reassembled tree never moved, so the held tree the
                    // cursor came in with is the one it leaves with.
                    assert(owner_before_set.restore_to_level(
                        owner_before_set.guard_level,
                    ).as_subtree() == old(owner).restore_to_level(
                        old(owner).guard_level,
                    ).as_subtree());
                    assert(owner_before_set.held_bundles == old(owner).held_bundles);
                    assert(old(owner).held_tree_wf());
                    assert(owner_before_set.held_tree_wf());
                    assert(owner.held_tree_wf());
                }

                return Ok(());
            }
            proof {
                if self.level <= self.guard_level && self.level >= C::NR_LEVELS as PagingLevel {
                    owner.lemma_in_node_holds_at_top(self.va, va, node_size);
                }
            }
            let ghost owner_before_pop = *owner;
            #[verus_spec(with Tracked(owner), Tracked(regions), Tracked(guards))]
            self.pop_level();
            proof {
                // Only the pops strictly below the guard have a tree to carry;
                // the one at the guard level loses it, and the loop then
                // panics rather than returning `Ok`.
                if owner_before_pop.level < owner_before_pop.guard_level {
                    owner_before_pop.pop_level_owner_restores(owner_before_pop.guard_level);
                }
            }
        }
    }

    /// Traverses forward to the end of [`Self::cur_va_range`].
    ///
    /// Advances the cursor past the current slot. If the current slot is the
    /// last entry in its page-table node, the cursor pops up one or more
    /// levels (via [`Self::pop_level`]) until it reaches a node with a
    /// subsequent entry, then positions itself at that entry.
    ///
    /// # Verified Properties
    /// ## Preconditions
    /// - **Safety Invariants**: the object invariants for the cursor and metadata regions
    ///   must hold.
    /// - **Correctness**: the cursor must be within the locked range before the call.
    /// ## Postconditions
    /// - **Safety Invariants**: all safety invariants are preserved.
    /// - **Correctness**: cursor advances forward a slot, and pops levels if necessary.
    /// ## Safety
    /// - This function is safe because it only manipulates the cursor, it does not modify
    ///   any of the entries. It can advance the cursor outside of the locked range, however.
    #[verifier::rlimit(200)]
    #[verus_spec(
        with Tracked(owner): Tracked<&mut CursorOwner<'rcu, C>>,
             Tracked(regions): Tracked<&mut MetaRegionOwners>,
             Tracked(guards): Tracked<&mut Guards>,
        requires
            old(owner).inv(),
            old(self).wf(*old(owner)),
            old(self).inv(),
            old(regions).inv(),
            old(owner).children_not_locked(*old(guards)),
            old(owner).nodes_locked(*old(guards)),
            old(guards).held_bundles_wf(old(owner).held_bundles),
            old(owner).metaregion_sound(*old(regions)),
            old(owner).in_barrier_va(),
            !old(owner).popped_too_high,
        ensures
            final(owner).inv(),
            final(self).wf(*final(owner)),
            final(self).inv(),
            final(regions).inv(),
            *final(owner) == old(owner).move_forward_owner_spec(),
            final(owner).max_steps() < old(owner).max_steps(),
            final(self).barrier_va == old(self).barrier_va,
            final(self).guard_level == old(self).guard_level,
            !final(owner).popped_too_high,
            final(owner).in_barrier_va() || final(owner).at_or_past_barrier_end(),
            final(owner).children_not_locked(*final(guards)),
            final(owner).nodes_locked(*final(guards)),
            final(guards).held_bundles_wf(final(owner).held_bundles),
            final(owner).metaregion_sound(*final(regions)),
            final(owner).va == old(owner)@.align_up_spec(page_size::<C>(old(self).level)),
            final(self).va <= old(self).va + page_size::<C>(old(self).level),
            final(self).va > final(self).barrier_va.end ==>
                final(owner).set_va_in_node(final(self).barrier_va.end).inv(),
            // Slots and slot_owners fully unchanged (pop_level is purely cursor manipulation).
            final(regions).slots == old(regions).slots,
            final(regions).parentage == old(regions).parentage,
            forall|idx: int|
                #![trigger final(regions).slot_owners[idx]]
                final(regions).slot_owners[idx] == old(regions).slot_owners[idx],
    )]
    #[verifier::spinoff_prover]
    fn move_forward(&mut self) {
        hide(<CursorOwner as Inv>::inv);
        hide(<MetaRegionOwners as Inv>::inv);
        hide(CursorOwner::nodes_locked);
        hide(CursorContinuation::view_mappings);
        hide(CursorOwner::view_mappings);
        hide(CursorContinuation::inv_children_rel);
        hide(CursorContinuation::inv_children);
        hide(CursorContinuation::pt_inv_children);
        proof {
            C::lemma_paging_consts_properties();
            C::lemma_page_table_config_constant_properties();
        }
        assert(1 <= owner.level <= owner.guard_level <= C::NR_LEVELS) by {
            reveal(<CursorOwner as Inv>::inv);
        };
        let ghost owner0 = *owner;
        let ghost regions0 = *regions;
        proof {
            owner.lemma_move_forward_owner_decreases_steps();
            old(owner).lemma_move_forward_not_popped_too_high();
        }

        let ghost start_level = self.level;
        let ghost guard_level = self.guard_level;
        let ghost barrier_va = self.barrier_va;
        let ghost va = self.va;

        let next_va = (#[verus_spec(with Tracked(owner))]
        self.cur_va_range()).end;

        proof {
            C::lemma_paging_consts_properties();
            C::lemma_page_table_config_constant_properties();
            owner0.lemma_va_plus_page_size_no_overflow(start_level);
            lemma_page_size_ge_base::<C>(start_level);
            lemma_nat_align_down_sound(va as nat, page_size::<C>(start_level) as nat);
            vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(
                nat_align_down(va as nat, page_size::<C>(start_level) as nat) as int,
                page_size::<C>(start_level) as int,
            );
        }

        #[verus_spec(
            invariant
                owner.inv(),
                self.wf(*owner),
                self.inv(),
                regions.inv(),
                self.guard_level == guard_level,
                self.barrier_va == barrier_va,
                owner.move_forward_owner_spec() == owner0.move_forward_owner_spec(),
                1 <= start_level <= self.level <= self.guard_level <= C::NR_LEVELS,
                owner.va == va,
                owner0.va == va,
                va < next_va <= va + page_size::<C>(self.level),
                next_va % page_size::<C>(self.level) == 0,
                owner.in_barrier_va(),
                !owner.popped_too_high,
                owner.children_not_locked(*guards),
                owner.nodes_locked(*guards),
                guards.held_bundles_wf(owner.held_bundles),
                owner.metaregion_sound(*regions),
                *regions == regions0,
            decreases self.guard_level - self.level,
        )]
        while self.level < self.guard_level && pte_index::<C>(next_va, self.level) == 0 {
            proof {
                C::lemma_paging_consts_properties();
                C::lemma_page_table_config_constant_properties();
                lemma_next_slot_pte_index::<C>(va, next_va, self.level);
                lemma_page_size_next::<C>(self.level);
                owner.lemma_cur_pte_index();
                owner.pop_level_owner_preserves_invs(*guards, *regions);
            }

            #[verus_spec(with Tracked(owner), Tracked(regions), Tracked(guards))]
            self.pop_level();
        }

        proof {
            lemma_next_slot_pte_index::<C>(va, next_va, self.level);
            owner.lemma_cur_pte_index();
        }

        let ghost owner_before_move = *owner;
        self.va = next_va;

        proof {
            owner0.lemma_move_forward_va_is_align_up();
            if owner.level == C::NR_LEVELS {
                owner0.lemma_in_barrier_va_top_index_bounds();
                lemma_pte_index_bound::<C>(va, C::NR_LEVELS as PagingLevel);
            }
            if owner.index() + 1 == NR_ENTRIES {
                owner.lemma_move_forward_guard_end();
                owner.va = next_va;
                owner.popped_too_high = false;
            } else {
                owner.do_inc_index_and_zero();
            }
            owner0.lemma_move_forward_va_is_align_up();
            assert(owner.children_not_locked(*guards) && owner.metaregion_sound(*regions)) by {
                reveal(CursorContinuation::map_children);
                reveal(CursorOwner::path_metaregion_sound);
            };
            assert(owner.nodes_locked(*guards)) by {
                reveal(CursorOwner::nodes_locked);
            };
            if self.va > self.barrier_va.end {
                lemma_page_size_ge_base::<C>(self.level);
                let stop = self.barrier_va.end;
                let size = page_size::<C>(self.level);
                lemma_nat_align_down_sound(va as nat, size as nat);
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(next_va as int, size as int);
                if next_va < size {
                    vstd::arithmetic::div_mod::lemma_small_mod(next_va as nat, size as nat);
                }
                let start = (next_va - size) as Vaddr;
                vstd::arithmetic::div_mod::lemma_mod_sub_multiples_vanish(
                    next_va as int,
                    size as int,
                );
                lemma_same_node_pte_indices_match::<C>(
                    stop,
                    va,
                    start,
                    (self.level - 1) as PagingLevel,
                );
                lemma_same_node_vaddr_leading_part_match::<C>(
                    stop,
                    va,
                    start,
                    (self.level - 1) as PagingLevel,
                );
                let stopped = owner.set_va_in_node(stop);
                // The barrier end remains in the slot preceding the increment.
                assert(stopped.continuations =~= owner_before_move.continuations);
                assert forall|i: PagingLevel|
                    owner_before_move.level <= i
                        <= C::NR_LEVELS implies #[trigger] pte_index_spec::<C>(stop, i)
                    == pte_index_spec::<C>(owner_before_move.va, i) by {
                    let higher = i as int - 1;
                    assert((higher + 1) as PagingLevel == i);
                };
                owner_before_move.lemma_set_va_same_indices_preserves_inv(stop);
                assert(stopped == (CursorOwner { va: stop, ..owner_before_move }));
            }
            assert(self.inv()) by {
                C::lemma_paging_consts_properties();
                reveal(<CursorOwner as Inv>::inv);
            };
        }
    }

    /// Ascends one level in the page table by restoring the parent
    /// continuation and releasing the child node's lock.
    ///
    /// # Verified Properties
    /// ## Preconditions
    /// - **Safety Invariants**: the object invariants for the cursor and metadata regions
    ///   must hold.
    /// - The cursor must be below the guard level (`level < guard_level`).
    /// ## Postconditions
    /// - **Safety Invariants**: all safety invariants are preserved; the metadata region is
    ///   completely unchanged.
    /// - **Correctness**: the ghost owner state restores the continuation of the current page
    ///   table node.
    /// ## Safety
    /// - It is safe to pop the cursor as long as it is not already at the top level,
    ///   but if it pops above the guard level, it is not safe to access the page table.
    ///   This is represented by the "popped too high" flag which must be cleared by the caller.
    #[verus_spec(
        with Tracked(owner): Tracked<&mut CursorOwner<'rcu, C>>,
             Tracked(regions): Tracked<&mut MetaRegionOwners>,
             Tracked(guards): Tracked<&mut Guards>,
        requires
            old(self).inv(),
            old(owner).inv(),
            old(regions).inv(),
            old(self).wf(*old(owner)),
            old(owner).children_not_locked(*old(guards)),
            old(owner).nodes_locked(*old(guards)),
            old(guards).held_bundles_wf(old(owner).held_bundles),
            old(owner).metaregion_sound(*old(regions)),
            old(self).level <= old(self).guard_level,
            old(self).level < C::NR_LEVELS,
        ensures
            final(self).inv(),
            final(self).wf(*final(owner)),
            final(owner).inv(),
            final(owner).children_not_locked(*final(guards)),
            final(owner).nodes_locked(*final(guards)),
            final(guards).held_bundles_wf(final(owner).held_bundles),
            final(owner).metaregion_sound(*final(regions)),
            final(self).level == old(self).level + 1,
            final(self).guard_level == old(self).guard_level,
            final(self).barrier_va == old(self).barrier_va,
            // `pop_level` only ascends a level; it never repositions the
            // cursor's own VA across the ascent.
            final(self).va == old(self).va,
            *final(owner) == old(owner).pop_level_owner().0,
            final(owner).va == old(owner).va,
            final(owner).prefix == old(owner).prefix,
            final(owner).guard_level == old(owner).guard_level,
            old(owner).in_barrier_va() ==> final(owner).in_barrier_va(),
            *final(regions) == *old(regions),
            // Popping forgets the child's guard; nothing else changes.
            final(guards).held == old(guards).held,
            forall|a: usize| #[trigger] final(guards).lock_held(a) ==> old(guards).lock_held(a),
    )]
    #[verifier::spinoff_prover]
    fn pop_level(&mut self) {
        proof {
            C::lemma_paging_consts_properties();
            C::lemma_page_table_config_constant_properties();
        }
        let taken = self.path[self.level as usize - 1].take().expect(
            "Popping a level without a lock",
        );
        proof {
            owner.pop_level_owner_preserves_invs(*guards, *regions);
        }
        let ghost guard = {
            let ghost owner_before_pop = *owner;
            let tracked mut parent = owner.continuations.tracked_remove(owner.level as int);
            let tracked child = owner.continuations.tracked_remove(owner.level - 1);
            let ghost guard = parent.tracked_restore(child);
            owner.continuations.tracked_insert(owner.level as int, parent);
            assert(owner.continuations == owner_before_pop.continuations.insert(
                owner.level as int,
                parent,
            ).remove(owner.level - 1));
            owner.level = (owner.level + 1) as u8;
            if owner.level > owner.guard_level {
                owner.popped_too_high = true;
            }
            guard
        };

        let ghost guards0 = *guards;

        proof_decl! {
            let tracked guard_obl = taken.tracked_redeem(guards);
        }
        proof_with!(Tracked(guard_obl));
        let md = vstd_extra::drop_tracking::ManuallyDrop::new(taken);

        proof {
            // `ManuallyDrop` is single-field now; the consumed obligation
            // matched `taken.key()` (the locked node's address).
            owner.lemma_never_drop_restores_children_not_locked(guard, guards0, *guards);
        }

        self.level = self.level + 1;

    }

    /// Descends one level into a child page-table node, acquiring its lock.
    ///
    /// # Verified Properties
    /// ## Preconditions
    /// - **Safety Invariants**: the object invariants for the cursor and metadata regions
    ///   must hold.
    /// - **Correctness**: The current entry must be a node (`cur_entry_owner().is_node()`).
    /// - **Safety**: The caller must provide a guard permission with which to lock the child.
    /// ## Postconditions
    /// - **Safety Invariants**: all safety invariants are preserved.
    /// - **Correctness**: `self.level` decreases by 1, `self.va` is unchanged,
    ///   and abstract mappings are preserved.
    /// - **Correctness**: the ghost owner state creates a new continuation out of the pushed child node.
    /// - **Liveness**: the `popped_too_high` flag is cleared.
    /// ## Safety
    /// - This function locks the node that it descends to, ensuring that it is free from data races
    ///   until popped.
    /// - It otherwise does not change the page table or metadata regions.
    #[verus_spec(
        with Tracked(owner): Tracked<&mut CursorOwner<'rcu, C>>,
             Tracked(regions): Tracked<&MetaRegionOwners>,
             Tracked(guards): Tracked<&Guards>,
        requires
            old(owner).inv(),
            regions.inv(),
            old(self).inv(),
            old(self).wf(*old(owner)),
            old(owner).cur_entry_owner().is_node(),
            old(owner).cur_entry_owner().node().relate_guard(child_pt),
            old(owner).level > 1,
            old(owner).only_current_locked(*guards),
            old(owner).nodes_locked(*guards),
            guards.held_bundles_wf(old(owner).held_bundles),
            old(owner).metaregion_sound(*regions),
            !old(owner).popped_too_high,
            old(owner).in_barrier_va(),
            guards.lock_held(child_pt.inner.slot_vaddr()),
        ensures
            final(owner).inv(),
            final(owner).children_not_locked(*guards),
            final(owner).nodes_locked(*guards),
            guards.held_bundles_wf(final(owner).held_bundles),
            final(owner).metaregion_sound(*regions),
            final(self).inv(),
            final(self).wf(*final(owner)),
            final(self).guard_level == old(self).guard_level,
            final(self).barrier_va == old(self).barrier_va,
            final(self).level == old(self).level - 1,
            final(self).va == old(self).va,
            *final(owner) == old(owner).push_level_owner(child_pt),
            final(owner).max_steps() < old(owner).max_steps(),
            old(owner)@.mappings == final(owner)@.mappings,
    )]
    #[verifier::spinoff_prover]
    fn push_level(&mut self, child_pt: PageTableGuard<'rcu, C>) {
        proof {
            C::lemma_paging_consts_properties();
            C::lemma_page_table_config_constant_properties();
        }
        proof {
            C::lemma_paging_consts_properties();
            C::lemma_page_table_config_constant_properties();
        }
        self.level = self.level - 1;
        // debug_assert_eq!(self.level, child_pt.level());

        // let old = self.path[self.level as usize - 1].replace(child_pt);
        self.path[self.level as usize - 1] = Some(child_pt);

        proof {
            owner.push_level_owner_preserves_invs(child_pt, *regions, *guards);
            owner.push_level_owner_decreases_steps(child_pt);
            owner.push_level_owner_preserves_mappings(child_pt);
            owner.tracked_push_level_owner(child_pt);
        }
        // debug_assert!(old.is_none());
    }

    #[verus_spec(res =>
        with Tracked(owner): Tracked<&mut CursorOwner<'rcu, C>>,
             Tracked(regions): Tracked<&MetaRegionOwners>,
        requires
            old(self).inv(),
            old(owner).inv(),
            old(owner).in_barrier_va(),
            old(self).wf(*old(owner)),
            1 <= old(self).level <= C::NR_LEVELS,
            old(self).path[old(self).level - 1] is Some,
            old(owner).metaregion_sound(*regions),
            regions.inv(),
            // The cursor holds the current node's lock bundle.
            old(owner).cur_node_bundle_ok(),
        ensures
            final(owner).inv(),
            final(self).inv(),
            res.wf(final(owner).cur_entry_owner()),
            final(self).level == old(self).level,
            final(self).guard_level == old(self).guard_level,
            final(self).va == old(self).va,
            final(self).barrier_va == old(self).barrier_va,
            *res.node == old(self).path[old(self).level - 1]->0,
            final(self).path[old(self).level - 1] is Some,
            final(self).path[old(self).level - 1]->0 == *final(res.node),
            *final(res.node) == old(self).path[old(self).level - 1]->0
                ==> final(self).wf(*final(owner)),
            forall|i: int|
                0 <= i < C::NR_LEVELS && i != old(self).level - 1 ==> #[trigger] final(self).path[i]
                    == old(self).path[i],
            *final(owner) == *old(owner),
            final(owner).metaregion_sound(*regions),
            res.idx == final(owner).continuations[final(owner).level - 1].idx,
            final(owner).continuations[final(owner).level - 1].entry_own.node().relate_guard(
                *res.node,
            ),
    )]
    #[verifier::spinoff_prover]
    fn cur_entry(&mut self) -> Entry<'_, 'rcu, C> {
        proof {
            C::lemma_paging_consts_properties();
            C::lemma_page_table_config_constant_properties();
        }
        let ghost owner0 = *owner;
        proof {
            self.lemma_pte_index_matches_owner(owner0);
        }

        let node = path_slot_as_mut(&mut self.path, self.level as usize - 1);
        let tracked mut parent_continuation = owner.continuations.tracked_remove(owner.level - 1);

        let ghost cont0 = parent_continuation;
        let tracked child = parent_continuation.tracked_take_child();
        let tracked parent_own = parent_continuation.entry_own.tracked_take_node();

        proof {
            owner0.lemma_cont_entry_metaregion_at(*regions, owner0.level - 1);
        }
        let tracked parent_bundle = owner.held_bundles.tracked_borrow(parent_own.slot_vaddr());
        proof {
            parent_own.tracked_lemma_holds(parent_bundle);
        }
        let res = {
            let tracked child_value = child.tracked_borrow_value();
            #[verus_spec(with Tracked(&parent_own),
                Tracked(child_value), Tracked(&*regions),
                Tracked(&parent_bundle.tracked_borrow_value().ptes))]
            node.entry(pte_index::<C>(self.va, self.level))
        };

        proof {
            parent_continuation.entry_own.tracked_put_node(parent_own);
            parent_continuation.tracked_put_child(child);
            assert(parent_continuation.children == cont0.children);
            owner.continuations.tracked_insert(owner.level - 1, parent_continuation);
            assert(owner.continuations == owner0.continuations);
        }

        res
    }

    /// Gets the virtual address range that the current entry covers.
    ///
    /// Returns `[align_down(va, page_size(level)) .. align_down(va, page_size(level)) + page_size(level))`,
    /// i.e. the slot at the cursor's current level that contains the cursor's VA.
    ///
    /// # Verified Properties
    /// ## Preconditions
    /// - **Safety Invariants**: the cursor owner must be valid (`owner.inv()`) and
    ///   the cursor must be well-formed w.r.t. the owner (`self.wf(*owner)`).
    /// ## Postconditions
    /// - **Correctness**: the returned range corresponds to the abstract `owner.cur_va_range()`.
    /// - **Correctness**: the range contains the cursor's va.
    /// - **Correctness**: when the cursor is at the start of the slot (`res.start == self.va`),
    ///   the range is exactly `[self.va .. self.va + page_size(level))`.
    /// ## Safety
    /// - This function does not modify any relevant structures, so it is perfectly safe.
    #[verus_spec(res =>
        with
            Tracked(owner): Tracked<&CursorOwner<C>>,
        requires
            owner.inv(),
            self.wf(*owner),
            owner.in_barrier_va(),
            1 <= self.level <= owner.guard_level,
        ensures
            res.start <= self.va,
            res.end <= self.va + page_size::<C>(self.level),
            res.start == self.va ==> res.end == self.va + page_size::<C>(self.level),
        returns
            owner.cur_va_range(),
    )]
    fn cur_va_range(&self) -> Range<Vaddr> {
        proof {
            C::lemma_paging_consts_properties();
            C::lemma_page_table_config_constant_properties();
        }
        let page_size = page_size::<C>(self.level);
        let start = self.va.align_down(page_size);

        proof {
            // Bound the returned range end.
            owner.lemma_va_plus_page_size_no_overflow(self.level);
        }

        start..start + page_size
    }
}

/*
impl<C: PageTableConfig> Drop for Cursor<'_, C> {
    fn drop(&mut self) {
        locking::unlock_range(self);
    }
}
*/

#[verus_verify]
impl<'rcu, C: PageTableConfig> CursorMut<'rcu, C> {
    #[verifier::rlimit(200)]
    #[verus_spec(
        with Tracked(owner): Tracked<&mut CursorOwner<'rcu, C>>,
             Tracked(regions): Tracked<&mut MetaRegionOwners>,
             Tracked(guards): Tracked<&mut Guards>,
        requires
            old(self).0.invariants(*old(owner), *old(regions), *old(guards)),
            old(owner).in_barrier_va(),
            !old(owner).popped_too_high,
            old(owner).cur_entry_owner().is_frame(),
            forall |p: PageProperty| op.requires((p,)),
            forall |pa: Paddr, level: PagingLevel, p_in: PageProperty, p_out: PageProperty,
                perm: Tracked<Option<FrameRawPerms>>| #![auto]
                op.ensures((p_in,), p_out)
                    && C::raw_item_well_formed((pa, level, p_in, perm)) ==> (
                    C::item_into_raw(C::item_from_raw(pa, level, p_out, perm)).3@
                        is Some
                ) == (perm@ is Some),
            forall |pa: Paddr, level: PagingLevel, p_in: PageProperty, p_out: PageProperty| #![auto]
                op.ensures((p_in,), p_out) && C::E::new_page_req(pa, level, p_in) ==>
                    C::E::new_page_req(pa, level, p_out),
        ensures
            final(self).0.invariants(*final(owner), *final(regions), *final(guards)),
            final(self).0.barrier_va == old(self).0.barrier_va,
            final(self).0.va == old(self).0.va,
            final(self).0.level == old(self).0.level,
            final(owner).va == old(owner).va,
            final(owner).in_barrier_va(),
            !final(owner).popped_too_high,
            *final(regions) == *old(regions),
            *final(guards) == *old(guards),
            // The held tree survives the rewrite. Stated as preservation
            // rather than asserted outright because `held_tree_wf` is not yet
            // a conjunct of `Cursor::invariants`; see there.
            old(owner).held_tree_wf() ==> final(owner).held_tree_wf(),
    )]
    #[verifier::spinoff_prover]
    fn protect_cur_entry(&mut self, op: impl FnOnce(PageProperty) -> PageProperty) {
        proof {
            C::lemma_paging_consts_properties();
            C::lemma_page_table_config_constant_properties();
        }
        proof {
            owner.lemma_cont_entry_metaregion_at(*regions, owner.level - 1);
            self.0.lemma_pte_index_matches_owner(*owner);
            let cont = owner.continuations[owner.level - 1];
            cont.lemma_map_children_unroll(
                PageTableOwner::<C>::metaregion_sound_pred(*regions),
                cont.idx as int,
            );
        }
        let entry_idx = pte_index::<C>(self.0.va, self.0.level);

        let ghost owner0 = *owner;

        let tracked mut continuation = owner.continuations.tracked_remove(owner.level - 1);
        let ghost cont0 = continuation;
        let tracked mut child_owner = continuation.tracked_take_child();
        let ghost child_owner0 = child_owner;
        let tracked mut parent_owner = continuation.entry_own.tracked_take_node();
        let ghost parent_addr = parent_owner.slot_vaddr();
        proof {
            owner0.lemma_cur_node_locked(*guards);
        }
        // Mutated in place: the bundle never leaves `bundles`, so the map's domain
        // is stable across the write.
        let tracked parent_bundle = owner.held_bundles.tracked_borrow_mut(parent_addr);
        proof {
            parent_owner.tracked_lemma_holds(&*parent_bundle);
        }

        {
            let node = path_slot_as_mut(&mut self.0.path, self.0.level as usize - 1);

            let _pte = {
                let tracked child_value = child_owner.tracked_borrow_mut_value();
                #[verus_spec(with Tracked(child_value), Tracked(&mut parent_owner),
                    Tracked(parent_bundle), Tracked(&*regions))]
                node.protect_child(entry_idx, op)
            };
        }

        proof {
            parent_owner.lemma_holds_inv_bundle(*parent_bundle);
        }
        proof {
            // The borrow has ended, so `owner.held_bundles` is readable again: it is
            // the old map with this one bundle replaced, and the write kept the
            // bundle's lock constant.
            guards.lemma_held_bundles_wf_replace(
                owner0.held_bundles,
                parent_addr,
                owner.held_bundles[parent_addr],
            );
        }

        proof {
            cont0.lemma_pt_inv_children_unroll(cont0.idx as int);
            assert forall|i: int| 0 <= i < NR_ENTRIES implies !#[trigger] child_owner.has_child(
                i,
            ) by {
                PageTableOwner(child_owner0).pt_inv_non_node(i);
            };
            PageTableOwner(child_owner).lemma_non_node_pt_inv_at_depth(
                (INC_LEVELS - child_owner.level()) as nat,
            );
            child_owner0.value().metaregion_sound_frame_prop_changed(child_owner.value(), *regions);
            continuation.tracked_put_child(child_owner);
            continuation.entry_own.tracked_put_node(parent_owner);
            cont0.take_put_child();
            owner.continuations.tracked_insert(owner.level - 1, continuation);
            assert(owner.continuations[owner.level - 1].all_some()) by {
                let cont_new = owner.continuations[owner.level - 1];
            };
            assert(owner.continuations[owner.level - 1].inv()) by {
                let cont_new = owner.continuations[owner.level - 1];
                cont_new.lemma_continuation_inv_holds_after_child_restore(
                    cont0,
                    cont0.entry_own.node(),
                );
            };
            owner0.lemma_replace_preserves_cursor_inv_metaregion(*owner, *regions);
            assert(owner.children_not_locked(*guards)) by {
                reveal(CursorContinuation::map_children);
            };
        }

        proof {
            // Preservation of the held tree. The rewrite is in place -- one
            // bundle, one node owner, one frame child -- so the only question is
            // whether the rewritten address could be some *other* node of the
            // tree, and the cursor's own invariant answers it: the frames
            // above are pairwise distinct from this one, and everything
            // hanging off them is unguarded while this one is guarded.
            if owner0.held_tree_wf() {
                assert(owner.held_bundles =~= owner0.held_bundles.insert(
                    parent_addr,
                    owner.held_bundles[parent_addr],
                ));
                lemma_entry_rewrite_preserves_held_tree_wf(owner0, *owner, *guards);
            }
        }
    }

    /// Creates a cursor claiming exclusive access over the given range.
    ///
    /// The cursor created will only be able to map, query or jump within the given
    /// range. Out-of-bound accesses will result in panics or errors as return values,
    /// depending on the access method.
    #[verus_spec(r =>
        with Tracked(pt_own): Tracked<PageTableOwner<C>>,
             Ghost(root_guard): Ghost<PageTableGuard<'rcu, C>>,
             Tracked(regions): Tracked<&mut MetaRegionOwners>,
             Tracked(guards): Tracked<&mut Guards>,
        requires
            pt.relates_owner(pt_own, *old(regions)),
            Cursor::<C>::cursor_new_input_valid(*va)
                ==> Cursor::<C>::cursor_new_success_conditions(*va),
            pt_own.0.value().node().relate_guard(root_guard),
            // No node of the page table has a live guard.
            pt_own.0.subtree_satisfies(pt_own.0.value().path, node_unguarded::<C>(*old(guards))),
            old(guards).held.dom() == Set::<usize>::empty(),
        ensures
            final(regions).slots == old(regions).slots,
            final(regions).parentage == old(regions).parentage,
            forall|idx: int| #![trigger final(regions).slot_owners[idx]]
                old(regions).contains(idx) && old(regions).ref_count(idx) != REF_COUNT_UNUSED ==>
                    final(regions).slot_owners[idx] == old(regions).slot_owners[idx],
            Cursor::<C>::cursor_new_success_conditions(*va) ==> {
                &&& r is Ok
                &&& r.unwrap().0.0.invariants(*r.unwrap().1, *final(regions), *final(guards))
                &&& r.unwrap().1.in_barrier_va()
                &&& r.unwrap().0.0.level == r.unwrap().0.0.guard_level
                &&& r.unwrap().0.0.va < r.unwrap().0.0.barrier_va.end
                &&& r.unwrap().0.0.va == va.start
                &&& r.unwrap().0.0.barrier_va == *va
            },
            !Cursor::<C>::cursor_new_success_conditions(*va) ==> r is Err,
            forall |item: C::Item| #![trigger Self::item_not_mapped(item, *old(regions))]
                Self::item_not_mapped(item, *old(regions)) ==>
                Self::item_not_mapped(item, *final(regions)),
            forall |idx: int| #![trigger final(regions).slot_owners[idx].paths_in_pt]
                old(regions).contains(idx) && old(regions).ref_count(idx)
                    != REF_COUNT_UNUSED
                ==> final(regions).slot_owners[idx].paths_in_pt
                        == old(regions).slot_owners[idx].paths_in_pt,
            forall|idx: int| #![trigger final(regions).slot_owners[idx]]
                old(regions).contains(idx)
                && old(regions).ref_count(idx)
                    != REF_COUNT_UNUSED
                ==> final(regions).ref_count(idx)
                        == old(regions).ref_count(idx)
                    && final(regions).slot_owners[idx].usage
                        == old(regions).slot_owners[idx].usage,
    )]
    pub fn new(pt: &'rcu PageTable<C>, guard: &'rcu dyn InAtomicMode, va: &Range<Vaddr>) -> Result<
        (Self, Tracked<CursorOwner<'rcu, C>>),
        PageTableError,
    > {
        let res =
            #[verus_spec(with Tracked(pt_own), Ghost(root_guard), Tracked(regions), Tracked(guards))]
        Cursor::new(pt, guard, va);
        match res {
            Ok((inner_cursor, tracked_owner)) => { Ok((Self(inner_cursor), tracked_owner)) },
            Err(e) => Err(e),
        }
    }

    /// Moves the cursor forward to the next mapped virtual address.
    ///
    /// Scans forward from the cursor's current position through up to `len`
    /// bytes looking for a mapped (non-absent) leaf entry. If one is found,
    /// returns `Some(va)` where `va` is that entry's address and the cursor
    /// stops there. Otherwise returns `None` and the cursor advances past
    /// the search window.
    ///
    /// This is the same as [`Cursor::find_next`]. The cursor only stops at
    /// leaf (frame) entries and never splits huge pages.
    ///
    /// # Panics
    ///
    /// Panics if:
    ///  - the length is longer than the remaining range of the cursor;
    ///  - the length is not page-aligned.
    ///
    /// # Verified Properties
    /// ## Preconditions
    /// - **Safety Invariants**: the global safety invariants ([`Cursor::invariants`]) must hold.
    /// - **Liveness**: the function will panic if `len` is not page aligned or exceeds
    ///   the remaining locked range ([`Cursor::find_next_panic_condition`]).
    /// ## Postconditions
    /// - **Safety Invariants**: the global safety invariants hold after the call.
    /// - **Correctness**: if a frame is found, the returned address equals the cursor's
    ///   current position, the owner is within the locked range, and the cursor level
    ///   is below the guard level.
    /// - **Correctness**: the found entry is always a frame (never a node or absent).
    ///   If the old entry at the same VA was also a frame, its `prop` field is preserved.
    /// - **Correctness**: if no entry is found, the cursor advances at least `len` bytes
    ///   past its starting position.
    #[verus_spec(res =>
        with Tracked(owner): Tracked<&mut CursorOwner<'rcu, C>>,
             Tracked(regions): Tracked<&mut MetaRegionOwners>,
             Tracked(guards): Tracked<&mut Guards>,
        requires
            old(self).0.invariants(*old(owner), *old(regions), *old(guards)),
            !old(self).0.find_next_panic_condition(len),
        ensures
            final(self).0.invariants(*final(owner), *final(regions), *final(guards)),
            res is Some ==> {
                &&& res->0 == final(self).0.va
                &&& final(owner).level <= final(owner).guard_level
                &&& final(owner).in_barrier_va()
            },
            old(owner).held_tree_wf() ==> final(owner).held_tree_wf(),
    )]
    pub fn find_next(&mut self, len: usize) -> Option<Vaddr> {
        #[verus_spec(with Tracked(owner), Tracked(regions), Tracked(guards))]
        self.0.find_next(len)
    }

    /// Jumps to the given virtual address.
    ///
    /// This is the same as [`Cursor::jump`].
    ///
    /// # Panics
    ///
    /// This method panics if the address is out of the range where the cursor is required to operate,
    /// or has bad alignment.
    ///
    /// # Verified Properties
    /// ## Preconditions
    /// - **Safety Invariants**: the global safety invariants ([`Cursor::invariants`]) must hold.
    /// - **Correctness**: the function will panic if `va` is not page aligned
    ///   ([`Cursor::jump_panic_condition`]).
    /// ## Postconditions
    /// - **Safety Invariants**: the global safety invariants hold after the call.
    /// - **Correctness**: if `va` is within the barrier range, the result is `Ok` and the
    ///   cursor's VA is set to exactly `va`.
    /// - **Correctness**: if `va` is outside the barrier range, the result is `Err`.
    #[verus_spec(res =>
        with Tracked(owner): Tracked<&mut CursorOwner<'rcu, C>>,
             Tracked(regions): Tracked<&mut MetaRegionOwners>,
             Tracked(guards): Tracked<&mut Guards>,
        requires
            old(self).0.invariants(*old(owner), *old(regions), *old(guards)),
            !old(self).0.jump_panic_condition(va),
        ensures
            final(self).0.invariants(*final(owner), *final(regions), *final(guards)),
            final(self).0.barrier_va.start <= va < final(self).0.barrier_va.end ==> {
                &&& res is Ok
                &&& final(self).0.va == va
            },
            !(final(self).0.barrier_va.start <= va < final(self).0.barrier_va.end) ==> res is Err,
            old(self).0.level <= old(self).0.guard_level && old(owner).held_tree_wf()
                ==> final(owner).held_tree_wf(),
    )]
    #[verifier::spinoff_prover]
    pub fn jump(&mut self, va: Vaddr) -> Result<(), PageTableError> {
        proof {
            C::lemma_paging_consts_properties();
            C::lemma_page_table_config_constant_properties();
        }
        #[verus_spec(with Tracked(owner), Tracked(regions), Tracked(guards))]
        self.0.jump(va)
    }

    /// Gets the current virtual address.
    pub fn virt_addr(&self) -> Vaddr
        returns
            self.0.va,
    {
        self.0.virt_addr()
    }

    /// Queries the mapping at the current virtual address.
    ///
    /// If the cursor is pointing to a valid virtual address that is locked,
    /// it will return the virtual address range and the item at that slot.
    ///
    /// # Verified Properties
    /// ## Preconditions
    /// - **Safety Invariants**: the global safety invariants ([Self::invariants])
    /// must hold before the call.
    /// ## Postconditions
    /// - **Safety Invariants**: the global safety invariants hold after the call
    /// - **Correctness**: if the cursor is within `barrier_va`, the result will be `Ok`;
    /// otherwise it will be an error.
    /// - **Correctness**: if there is a mapping present ([Self::query_some_condition]),
    /// then the second field of the result will `Some(item)`, where `item` is the mapping,
    /// and the first field will give its range.
    /// - **Correctness**: if there is no mapping present, then the second field of the result will be
    /// 'None'.
    /// - **Safety**: all frames' relations with the metadata region are preserved.
    /// ## Safety
    /// - The global invariants ensure that the first node we pass through is already locked,
    /// and the loop invariant makes the same guarantee for subsequent nodes.
    /// - This function does not change anything in the metadata region except for incrementing
    /// the reference counts of nodes when it descends into them.
    #[verus_spec(res =>
        with Tracked(owner): Tracked<&mut CursorOwner<'rcu, C>>,
             Tracked(regions): Tracked<&mut MetaRegionOwners>,
             Tracked(guards): Tracked<&mut Guards>,
        requires
            old(self).0.invariants(*old(owner), *old(regions), *old(guards)),
            !old(self).0.query_panic_condition(*old(owner), *old(regions)),
        ensures
            final(self).0.invariants(*final(owner), *final(regions), *final(guards)),
            old(owner).in_barrier_va() ==> res is Ok,
            res matches Ok(state) ==>
                final(self).0.query_some_condition(*final(owner)) ==>
                final(self).0.query_some_ensures(*final(owner), state),
            res matches Ok(state) ==>
                !final(self).0.query_some_condition(*final(owner)) ==>
                final(self).0.query_none_ensures(*final(owner), state),
            old(owner)@.mappings == final(owner)@.mappings,
            old(owner).held_tree_wf() ==> final(owner).held_tree_wf(),
    )]
    pub fn query(&mut self) -> (res: Result<PagesState<C>, PageTableError>) {
        proof {
            C::lemma_paging_consts_properties();
            C::lemma_page_table_config_constant_properties();
        }
        #[verus_spec(with Tracked(owner), Tracked(regions), Tracked(guards))]
        self.0.query()
    }

    #[verus_spec(
        with Tracked(owner): Tracked<&mut CursorOwner<'rcu, C>>,
             Tracked(regions): Tracked<&mut MetaRegionOwners>,
             Tracked(guards): Tracked<&mut Guards>,
        requires
            old(self).0.invariants(*old(owner), *old(regions), *old(guards)),
            old(owner).in_barrier_va(),
            ChildRef::PageTable(pt).wf(old(owner).cur_entry_owner())
        ensures
            final(self).0.invariants(*final(owner), *final(regions), *final(guards)),
            final(owner).in_barrier_va(),
            final(owner).va == old(owner).va,
            final(self).0.level == old(self).0.level - 1,
            final(self).0.guard_level == old(self).0.guard_level,
            final(self).0.barrier_va == old(self).0.barrier_va,
            final(owner)@ == old(owner)@,
            *final(regions) == *old(regions),
            // Branching into a child the cursor already holds is navigation:
            // the guard is new, the bundle is not, and the tree does not move.
            old(owner).held_tree_wf() ==> final(owner).held_tree_wf(),
    )]
    #[verifier::spinoff_prover]
    fn map_branch_pt(&mut self, pt: PageTableNodeRef<'rcu, C>, rcu_guard: &'rcu dyn InAtomicMode) {
        proof {
            C::lemma_paging_consts_properties();
            C::lemma_page_table_config_constant_properties();
        }
        proof {
            let cont = owner.continuations[owner.level - 1];
            cont.lemma_map_children_unroll(
                CursorOwner::node_unlocked(*guards, owner.barrier_va),
                cont.idx as int,
            );
        }
        let ghost guards0 = *guards;

        let ghost level_key = owner.level - 1;
        let ghost cont_orig = owner.continuations[level_key];

        let tracked mut continuation = owner.continuations.tracked_remove(owner.level - 1);
        let tracked mut child_owner = continuation.tracked_take_child();
        let tracked mut child_node = {
            let tracked child_value = child_owner.tracked_borrow_mut_value();
            child_value.tracked_take_node()
        };

        // SAFETY: The `pt` must be locked and no other guards exist.
        let pt_guard = unsafe {
            #[verus_spec(with Tracked(guards))]
            pt.make_guard_unchecked(rcu_guard)
        };

        proof {
            {
                let tracked child_value = child_owner.tracked_borrow_mut_value();
                child_value.tracked_put_node(child_node);
            }
            continuation.tracked_put_child(child_owner);
            cont_orig.take_put_child();
            owner.continuations.tracked_insert(owner.level - 1, continuation);
            assert(owner.continuations == old(owner).continuations);

            owner.lemma_map_children_implies(
                CursorOwner::node_unlocked(guards0, owner.barrier_va),
                CursorOwner::node_unlocked_except(
                    *guards,
                    child_node.slot_vaddr(),
                    owner.barrier_va,
                ),
            );

        }
        let ghost owner_before_push = *owner;
        #[verus_spec(with Tracked(owner), Tracked(regions), Tracked(guards))]
        self.0.push_level(pt_guard);
        proof {
            owner_before_push.push_level_owner_restores(pt_guard, owner_before_push.guard_level);
        }
    }

    #[verifier::rlimit(300)]
    #[verus_spec(
        with Tracked(owner): Tracked<&mut CursorOwner<'rcu, C>>,
             Tracked(regions): Tracked<&mut MetaRegionOwners>,
             Tracked(guards): Tracked<&mut Guards>,
        requires
            old(self).0.invariants(*old(owner), *old(regions), *old(guards)),
            old(owner).in_barrier_va(),
            level <= old(self).0.guard_level,
            level >= 1,
        ensures
            final(regions).slots == old(regions).slots,
            // A descent may graft new nodes in, but detaches nothing.
            final(regions).parentage_grown_from(*old(regions)),
            final(self).0.invariants(*final(owner), *final(regions), *final(guards)),
            final(owner).va == old(owner).va,
            final(self).0.guard_level == old(self).0.guard_level,
            final(self).0.barrier_va == old(self).0.barrier_va,
            final(self).0.level == level,
            final(owner).in_barrier_va(),
            final(owner)@ == old(owner)@.split_while_huge(page_size::<C>(level)),
            forall |item: C::Item| #![trigger Self::item_slot_in_regions(item, *old(regions))]
                Self::item_slot_in_regions(item, *old(regions)) ==>
                Self::item_slot_in_regions(item, *final(regions)),
            (level <= old(self).0.level && old(owner).cur_entry_owner().is_absent()) ==> final(owner).cur_entry_owner().is_absent(),
            forall|idx: int|
                old(regions).ref_count(idx) != REF_COUNT_UNUSED ==>
                {
                    &&& (#[trigger] final(regions).slot_owners[idx]).same_permissions(old(regions).slot_owners[idx])
                    &&& final(regions).slot_owners[idx].usage == old(regions).slot_owners[idx].usage
                    &&& final(regions).slot_owners[idx].slot_vaddr == old(regions).slot_owners[idx].slot_vaddr
                    &&& old(regions).slot_owners[idx].paths_in_pt.subset_of(final(regions).slot_owners[idx].paths_in_pt)
                    &&& old(regions).slot_owners[idx].usage is PageTable
                        ==> final(regions).slot_owners[idx].paths_in_pt == old(regions).slot_owners[idx].paths_in_pt
                },
            forall|idx: int| #![trigger final(regions).slots.contains_key(idx)]
                old(regions).slots.contains_key(idx) ==> final(regions).slots.contains_key(idx),
            // The descent branches into nodes it already holds and grafts the
            // ones it allocates; both keep the held tree.
            old(owner).held_tree_wf() ==> final(owner).held_tree_wf(),
    )]
    #[verifier::spinoff_prover]
    // Raised from 50: the loop now carries `held_tree_wf`, which it must,
    // because `map_branch_pt` is called from inside it and takes
    // `Cursor::invariants`. Still within the project's cap of 200.
    #[verifier::rlimit(200)]
    pub fn map_loop(&mut self, level: PagingLevel, rcu_guard: &'rcu dyn InAtomicMode) {
        // Keep quantified continuation and region predicates local to this loop proof.
        hide(page_size_spec);
        hide(CursorView::split_while_huge);
        hide(CursorContinuation::view_mappings);
        hide(CursorOwner::view_mappings);
        hide(CursorContinuation::inv_children_rel);
        hide(CursorContinuation::inv_children);
        hide(CursorContinuation::pt_inv_children);
        hide(CursorOwner::nodes_locked);
        hide(<MetaRegionOwners as Inv>::inv);
        hide(<CursorOwner as Inv>::inv);
        proof {
            C::lemma_paging_consts_properties();
            C::lemma_page_table_config_constant_properties();
        }
        let ghost guard_level = self.0.guard_level;
        let ghost barrier_va = self.0.barrier_va;
        let ghost owner0 = *owner;
        proof {
            owner0.lemma_split_while_huge_at_level_noop();
        }

        #[verus_spec(
            invariant
                regions.slots == old(regions).slots,
                regions.parentage_grown_from(*old(regions)),
                owner.inv(),
                owner0.inv(),
                owner.va == owner0.va,
                self.0.wf(*owner),
                regions.inv(),
                self.0.inv(),
                self.0.guard_level == guard_level,
                self.0.barrier_va == barrier_va,
                level <= self.0.guard_level,
                level >= 1,
                owner.in_barrier_va(),
                owner.children_not_locked(*guards),
                owner.nodes_locked(*guards),
                guards.held_bundles_wf(owner.held_bundles),
                owner.metaregion_sound(*regions),
                !owner.popped_too_high,
                owner@ == owner0@.split_while_huge(page_size::<C>(self.0.level)),
                forall|item: C::Item|
                    #![trigger Self::item_slot_in_regions(item, *old(regions))]
                    Self::item_slot_in_regions(item, *old(regions)) ==> Self::item_slot_in_regions(
                        item,
                        *regions,
                    ),
                (self.0.level <= owner0.level && owner0.cur_entry_owner().is_absent())
                    ==> owner.cur_entry_owner().is_absent(),
                self.0.level <= owner0.level || self.0.level <= level,
                self.0.level < level ==> self.0.level >= owner0.level,
                self.0.level < level ==> owner@ == owner0@,
                forall|idx: int|
                    #![trigger regions.slot_owners[idx], old(regions).ref_count(idx)]
                    old(regions).ref_count(idx) != REF_COUNT_UNUSED
                        ==> {
                            &&& regions.slot_owners[idx].same_permissions(old(regions).slot_owners[idx])
                            &&& regions.slot_owners[idx].usage == old(regions).slot_owners[idx].usage
                            &&& regions.slot_owners[idx].slot_vaddr == old(regions).slot_owners[idx].slot_vaddr
                            &&& old(regions).slot_owners[idx].paths_in_pt.subset_of(regions.slot_owners[idx].paths_in_pt)
                            &&& old(regions).slot_owners[idx].usage is PageTable
                                ==> regions.slot_owners[idx].paths_in_pt == old(regions).slot_owners[idx].paths_in_pt
                        },
                forall|idx: int|
                    #![trigger regions.slots.contains_key(idx)]
                    old(regions).slots.contains_key(idx) ==> regions.slots.contains_key(idx),
                owner.guard_level == owner0.guard_level,
                owner.level <= owner.guard_level,
                owner0.held_tree_wf(),
                owner.held_tree_wf(),
            decreases abs(level - self.0.level),
        )]
        while self.0.level != level {
            proof {
                C::lemma_paging_consts_properties();
                C::lemma_page_table_config_constant_properties();
            }
            if self.0.level < level {
                let ghost owner_pre_pop = *owner;

                #[verus_spec(with Tracked(owner), Tracked(regions), Tracked(guards))]
                self.0.pop_level();

                proof {
                    owner_pre_pop.lemma_pop_level_owner_preserves_mappings();
                    owner.lemma_split_while_huge_at_level_noop();
                    // The ascent stays below the guard, so the tree is where
                    // it was.
                    owner_pre_pop.pop_level_owner_restores(owner_pre_pop.guard_level);
                    assert(owner.held_tree_wf() == owner_pre_pop.held_tree_wf());
                }
                continue;
            }
            // We are at a higher level, go down.

            let ghost cur_level = self.0.level;
            let ghost regions0 = *regions;
            let cur_child = {
                proof {
                    assert(1 <= owner.level <= C::NR_LEVELS && owner.continuations[owner.level
                        - 1].all_some() && owner.continuations[owner.level - 1].level()
                        == owner.level && self.0.path[self.0.level - 1] is Some) by {
                        reveal(<CursorOwner as Inv>::inv);
                    };
                    owner.lemma_inv_continuation(owner.level - 1);
                    owner.lemma_cont_entry_metaregion_at(*regions, owner.level - 1);
                    let cont = owner.continuations[owner.level - 1];
                    cont.lemma_inv_children_unroll(cont.idx as int);
                    cont.lemma_inv_children_rel_unroll(cont.idx as int);
                    cont.lemma_map_children_unroll(
                        PageTableOwner::<C>::metaregion_sound_pred(*regions),
                        cont.idx as int,
                    );
                }
                proof {
                    owner.lemma_cur_node_locked(*guards);
                }
                #[verus_spec(with Tracked(owner), Tracked(regions))]
                let cur_entry = self.0.cur_entry();

                let ghost owner_entry = *owner;
                let ghost cont0 = owner.continuations[owner.level - 1];

                let tracked mut continuation = owner.continuations.tracked_remove(owner.level - 1);
                let tracked child_owner = continuation.tracked_take_child();

                let ghost regions_before_ref = *regions;

                let cur_child = {
                    proof {
                        reveal(<MetaRegionOwners as Inv>::inv);
                    }
                    let tracked child_value = child_owner.tracked_borrow_value();
                    #[verus_spec(with Tracked(child_value), Tracked(regions.tracked_borrow_slot_owner(cur_entry.node.inner.start_paddr_spec()).metadata_perm.tracked_borrow()),
                        Tracked(&*regions))]
                    cur_entry.to_ref()
                };

                proof {
                    cont0.take_put_child();
                    continuation.tracked_put_child(child_owner);
                    owner.continuations.tracked_insert(owner.level - 1, continuation);

                    assert(owner.continuations == owner_entry.continuations);
                    owner_entry.lemma_metaregion_slot_owners_preserved(
                        regions_before_ref,
                        *regions,
                    );
                }

                cur_child
            };
            let ghost regions_after_ref = *regions;

            match cur_child {
                ChildRef::PageTable(pt) => {
                    let ghost owner_pre_pt = *owner;
                    let ghost level_pre_pt = self.0.level;

                    #[verus_spec(with Tracked(owner), Tracked(regions), Tracked(guards))]
                    self.map_branch_pt(pt, rcu_guard);

                    proof {
                        lemma_page_size_monotone::<C>(self.0.level, level_pre_pt);
                        lemma_page_size_ge_base::<C>(level_pre_pt);
                        owner0.view_preserves_inv();
                        owner0@.lemma_split_while_huge_compose(
                            page_size::<C>(level_pre_pt),
                            page_size::<C>(self.0.level),
                        );
                        owner_pre_pt.split_while_huge_node_noop();
                        Self::lemma_all_item_slots_preserved(regions0, *regions);
                    }

                    continue;
                },
                ChildRef::None => {
                    let ghost owner_pre_none = *owner;
                    let ghost level_pre_none = cur_level;
                    let ghost guards_pre_none = *guards;
                    proof {
                        self.0.lemma_pte_index_matches_owner(owner_pre_none);
                        // The spine's held-ness, taken while the owner is
                        // still whole -- the continuation comes out below.
                        owner.tracked_lemma_spine_held(*guards, *regions);
                    }
                    let entry_idx = pte_index::<C>(self.0.va, self.0.level);

                    proof {
                        owner.lemma_cur_node_locked(*guards);
                    }
                    let tracked mut continuation = owner.continuations.tracked_remove(
                        owner.level - 1,
                    );
                    let ghost cont_pre_alloc = continuation;
                    let tracked mut child_owner = continuation.tracked_take_child();
                    let ghost old_child_value = child_owner.value();
                    let tracked mut parent_owner = continuation.entry_own.tracked_take_node();
                    let ghost parent_addr = parent_owner.slot_vaddr();
                    let ghost cells_pre = owner.held_bundles;
                    // Mutated in place: the bundle never leaves `bundles`.
                    let tracked mut parent_bundle = owner.held_bundles.tracked_borrow_mut(
                        parent_addr,
                    );
                    proof {
                        parent_owner.tracked_lemma_holds(&parent_bundle);
                    }
                    proof_decl! {
                        let tracked new_bundle: PtBundle;
                    }

                    let child_guard = {
                        let node = path_slot_as_mut(&mut self.0.path, self.0.level as usize - 1);

                        #[verus_spec(with Tracked(&mut child_owner), Tracked(&mut parent_owner),
                            Tracked(&mut parent_bundle), Tracked(regions), Tracked(guards) => Tracked(new_bundle))]
                        node.alloc_absent_child(entry_idx, rcu_guard)
                    };

                    let ghost new_node_addr = child_owner.value().node().slot_vaddr();
                    let ghost new_child_value = child_owner.value();
                    proof {
                        parent_owner.lemma_holds_inv_bundle(*parent_bundle);
                    }
                    proof {
                        // Borrow ended; only the new node's bundle to add.
                        guards_pre_none.lemma_held_bundles_wf_replace(
                            cells_pre,
                            parent_addr,
                            owner.held_bundles[parent_addr],
                        );
                        guards_pre_none.lemma_held_bundles_wf_insert(
                            *guards,
                            owner.held_bundles,
                            new_node_addr,
                            new_bundle,
                        );
                        owner.held_bundles.tracked_insert(new_node_addr, new_bundle);
                    }

                    let ghost new_pt_idx = frame_to_index(
                        new_child_value.meta_slot_paddr().unwrap(),
                    );

                    proof {
                        continuation.entry_own.tracked_put_node(parent_owner);
                        continuation.tracked_put_child(child_owner);
                        owner.continuations.tracked_insert(owner.level - 1, continuation);

                        let f_unlocked = CursorOwner::<'rcu, C>::node_unlocked(
                            guards_pre_none,
                            owner.barrier_va,
                        );
                        let g_unlocked = CursorOwner::<'rcu, C>::node_unlocked_except(
                            *guards,
                            new_node_addr,
                            owner.barrier_va,
                        );
                        let f_sound = PageTableOwner::<C>::metaregion_sound_pred(regions_after_ref);
                        let g_sound = PageTableOwner::<C>::metaregion_sound_pred(*regions);

                        assert(regions_after_ref.contains(new_pt_idx)) by {
                            reveal(<MetaRegionOwners as Inv>::inv);
                        };
                        Entry::<C>::alloc_if_none_metaregion_sound_preserved(
                            old_child_value,
                            new_child_value,
                            regions_after_ref,
                            *regions,
                        );

                        let idx = cont_pre_alloc.idx as int;
                        let cont_final = owner.continuations[owner.level - 1];

                        assert forall|i: int|
                            #![auto]
                            owner.level <= i
                                < C::NR_LEVELS implies owner.continuations[i].map_children(
                            g_unlocked,
                        ) && owner.continuations[i].map_children(g_sound) by {
                            owner_pre_none.lemma_inv_continuation(i);
                            owner_pre_none.continuations[i].map_children_lift(
                                f_unlocked,
                                g_unlocked,
                            );
                            owner_pre_none.continuations[i].map_children_lift(f_sound, g_sound);
                        };

                        cont_final.lemma_map_children_lift_skip_idx(
                            cont_pre_alloc,
                            idx,
                            f_unlocked,
                            g_unlocked,
                        );
                        cont_final.lemma_map_children_lift_skip_idx(
                            cont_pre_alloc,
                            idx,
                            f_sound,
                            g_sound,
                        );

                        assert(owner.path_metaregion_sound(*regions)) by {
                            reveal(CursorOwner::path_metaregion_sound);
                            assert forall|i: int|
                                #![trigger owner.continuations[i]]
                                owner.level - 1 <= i
                                    < C::NR_LEVELS implies owner.continuations[i].entry_own.metaregion_sound(
                            *regions) by {
                                owner_pre_none.lemma_inv_continuation(i);
                                owner_pre_none.lemma_cont_entry_metaregion_at(regions_after_ref, i);
                                reveal(<MetaRegionOwners as Inv>::inv);
                                let eo = owner_pre_none.continuations[i].entry_own;
                            };
                        };
                        assert(owner.continuations[owner.level - 1].inv()) by {
                            let cont_new = owner.continuations[owner.level - 1];
                            PageTableOwner::<C>::lemma_fresh_node_pt_inv(
                                cont_new.children[cont_new.idx as int].unwrap(),
                            );
                            cont_new.lemma_continuation_inv_holds_after_child_restore(
                                cont_pre_alloc,
                                cont_pre_alloc.entry_own.node(),
                            );
                        };
                        owner_pre_none.lemma_cur_pte_index();
                        owner.lemma_map_branch_none_inv_holds(owner_pre_none);
                    }

                    let ghost owner_pre_push = *owner;
                    proof {
                        assert(owner.nodes_locked(*guards)) by {
                            reveal(CursorOwner::nodes_locked);
                        };
                    }
                    proof {
                        // **The held tree, across the allocation.** Same shape
                        // as the split: one edge minted on the cursor's own
                        // node, one freshly held node hung on it, and its own
                        // children all absent.
                        if owner0.held_tree_wf() {
                            let cont_new = owner.continuations[owner.level - 1];
                            let fresh =
                                cont_new.children[cont_pre_alloc.idx as int]->0.value().node();
                            reveal(CursorOwner::nodes_locked);
                            assert(owner_pre_none.continuations[owner_pre_none.level
                                - 1].node_locked(guards_pre_none));
                            assert(guards_pre_none.lock_held(parent_addr));
                            owner_pre_none.lemma_cont_entry_metaregion_at(
                                regions0,
                                owner_pre_none.level - 1,
                            );
                            assert(parent_addr != fresh.slot_vaddr());
                            assert(owner.held_bundles =~= cells_pre.insert(
                                parent_addr,
                                owner.held_bundles[parent_addr],
                            ).insert(fresh.slot_vaddr(), owner.held_bundles[fresh.slot_vaddr()]));
                            cont_new.entry_own.node().lemma_held_node_auth(
                                owner.held_bundles[parent_addr],
                                *regions,
                            );
                            fresh.lemma_held_node_auth(
                                owner.held_bundles[fresh.slot_vaddr()],
                                *regions,
                            );
                            assert(held_nodes_wf_rec(
                                cont_new.children[cont_pre_alloc.idx as int]->0,
                                owner.held_bundles,
                                (owner_pre_none.level - 1) as nat,
                            ));
                            lemma_graft_preserves_held_tree_wf(
                                owner_pre_none,
                                *owner,
                                guards_pre_none,
                                regions0,
                                fresh,
                            );
                        }
                    }

                    #[verus_spec(with Tracked(owner), Tracked(regions), Tracked(guards))]
                    self.0.push_level(child_guard);

                    proof {
                        owner_pre_push.push_level_owner_restores(
                            child_guard,
                            owner_pre_push.guard_level,
                        );
                        assert(owner.held_tree_wf() == owner_pre_push.held_tree_wf());
                        owner_pre_push.map_branch_none_no_new_mappings(owner_pre_none);
                        assert(owner.cur_entry_owner().is_absent()) by {
                            reveal(<CursorOwner as Inv>::inv);
                        };

                        lemma_page_size_monotone::<C>(self.0.level, level_pre_none);
                        lemma_page_size_ge_base::<C>(level_pre_none);
                        owner0.view_preserves_inv();
                        owner0@.lemma_split_while_huge_compose(
                            page_size::<C>(level_pre_none),
                            page_size::<C>(self.0.level),
                        );
                        owner_pre_none.split_while_huge_absent_noop(page_size::<C>(self.0.level));
                        assert forall|idx: int|
                            regions0.contains(idx) implies #[trigger] regions.contains(idx) by {
                            reveal(<MetaRegionOwners as Inv>::inv);
                        };
                        Self::lemma_all_item_slots_preserved(regions0, *regions);
                    }

                    continue;
                },
                ChildRef::Frame(_, _, _) => {
                    let ghost owner_before_frame = *owner;
                    let ghost regions_before_split = *regions;
                    let ghost guards_before_split = *guards;
                    let ghost level_before_frame = cur_level;
                    proof {
                        owner.lemma_cur_node_locked(*guards);
                    }

                    #[verus_spec(with Tracked(owner), Tracked(regions))]
                    let mut cur_entry = self.0.cur_entry();

                    proof {
                        owner.lemma_cur_node_locked(*guards);
                        // The spine's held-ness, taken while the owner is whole.
                        owner.tracked_lemma_spine_held(*guards, *regions);
                    }
                    let ghost cells_pre_split = owner.held_bundles;
                    let ghost parent_addr = owner.cur_node_addr();
                    let tracked mut continuation = owner.continuations.tracked_remove(
                        owner.level - 1,
                    );
                    let ghost cont_pre_split = continuation;
                    let ghost parent_pre_split = continuation.entry_own.node();
                    let tracked mut child_owner = continuation.tracked_take_child();
                    let tracked mut parent_owner = continuation.entry_own.tracked_take_node();
                    // Mutated in place: the bundle never leaves `bundles`.
                    let tracked mut parent_bundle = owner.held_bundles.tracked_borrow_mut(
                        parent_addr,
                    );
                    proof {
                        parent_owner.tracked_lemma_holds(&parent_bundle);
                    }
                    proof_decl! {
                        let tracked split_bundle: Option<PtBundle>;
                    }

                    let split_child = {
                        #[verus_spec(with Tracked(&mut child_owner), Tracked(&mut parent_owner),
                            Tracked(&mut parent_bundle), Tracked(regions), Tracked(guards) => Tracked(split_bundle))]
                        cur_entry.split_if_mapped_huge(rcu_guard)
                    };
                    let split_child = split_child.unwrap();

                    proof {
                        parent_owner.lemma_holds_inv_bundle(*parent_bundle);
                    }
                    proof {
                        // Borrow ended; only the new node's bundle to add.
                        let ghost new_addr = child_owner.value().node().slot_vaddr();
                        let tracked new_bundle = split_bundle.tracked_unwrap();
                        guards_before_split.lemma_held_bundles_wf_replace(
                            cells_pre_split,
                            parent_addr,
                            owner.held_bundles[parent_addr],
                        );
                        guards_before_split.lemma_held_bundles_wf_insert(
                            *guards,
                            owner.held_bundles,
                            new_addr,
                            new_bundle,
                        );
                        owner.held_bundles.tracked_insert(new_addr, new_bundle);
                    }

                    proof {
                        continuation.entry_own.tracked_put_node(parent_owner);
                        CursorContinuation::<'rcu, C>::lemma_rel_children_from_node_matching(
                            &cur_entry,
                            child_owner.value(),
                            continuation.entry_own.node(),
                            continuation.guard,
                            continuation.entry_own,
                            continuation.idx,
                        );
                        continuation.tracked_put_child(child_owner);
                        continuation.lemma_continuation_inv_holds_after_child_restore(
                            cont_pre_split,
                            parent_pre_split,
                        );
                        owner.continuations.tracked_insert(owner.level - 1, continuation);
                        owner_before_frame.lemma_cur_pte_index();
                        owner_before_frame.lemma_metaregion_preserved(
                            owner_before_frame,
                            regions_before_split,
                            *regions,
                        );
                        owner_before_frame.lemma_replace_preserves_cursor_inv_metaregion(
                            *owner,
                            *regions,
                        );
                        owner.lemma_replaced_child_preserves_map_full_tree(
                            owner_before_frame,
                            CursorOwner::node_unlocked(guards_before_split, owner.barrier_va),
                            CursorOwner::node_unlocked_except(
                                *guards,
                                owner.cur_entry_owner().node().slot_vaddr(),
                                owner.barrier_va,
                            ),
                        );
                        assert(owner.nodes_locked(*guards)) by {
                            reveal(CursorOwner::nodes_locked);
                        };
                        owner.lemma_split_current_mappings(owner_before_frame);
                    }
                    proof {
                        // **The held tree, across the split.** As in
                        // `find_next_impl`: one edge minted, one freshly held
                        // node hung on it, its own children all frames.
                        if owner0.held_tree_wf() {
                            let cont_new = owner.continuations[owner.level - 1];
                            let fresh =
                                cont_new.children[cont_pre_split.idx as int]->0.value().node();
                            reveal(CursorOwner::nodes_locked);
                            assert(owner_before_frame.continuations[owner_before_frame.level
                                - 1].node_locked(guards_before_split));
                            assert(guards_before_split.lock_held(parent_addr));
                            owner_before_frame.lemma_cont_entry_metaregion_at(
                                regions_before_split,
                                owner_before_frame.level - 1,
                            );
                            assert(parent_addr != fresh.slot_vaddr());
                            assert(owner.held_bundles =~= cells_pre_split.insert(
                                parent_addr,
                                owner.held_bundles[parent_addr],
                            ).insert(fresh.slot_vaddr(), owner.held_bundles[fresh.slot_vaddr()]));
                            cont_new.entry_own.node().lemma_held_node_auth(
                                owner.held_bundles[parent_addr],
                                *regions,
                            );
                            fresh.lemma_held_node_auth(
                                owner.held_bundles[fresh.slot_vaddr()],
                                *regions,
                            );
                            assert(held_nodes_wf_rec(
                                cont_new.children[cont_pre_split.idx as int]->0,
                                owner.held_bundles,
                                (owner_before_frame.level - 1) as nat,
                            ));
                            lemma_graft_preserves_held_tree_wf(
                                owner_before_frame,
                                *owner,
                                guards_before_split,
                                regions_before_split,
                                fresh,
                            );
                        }
                    }

                    let ghost owner_pre_split_push = *owner;
                    #[verus_spec(with Tracked(owner), Tracked(regions), Tracked(guards))]
                    self.0.push_level(split_child);

                    proof {
                        owner_pre_split_push.push_level_owner_restores(
                            split_child,
                            owner_pre_split_push.guard_level,
                        );
                        assert(owner.held_tree_wf() == owner_pre_split_push.held_tree_wf());
                    }
                    proof {
                        lemma_page_size_next::<C>(self.0.level);
                        C::lemma_paging_consts_properties();
                        C::lemma_page_table_config_constant_properties();
                        lemma_page_size_divides::<C>(self.0.level, owner_before_frame.level);
                        assert(owner.cur_entry_owner().is_frame()) by {
                            reveal(<CursorOwner as Inv>::inv);
                        };
                        owner.find_next_split_push_equals_split_while_huge(owner_before_frame@);
                        owner0.view_preserves_inv();
                        lemma_page_size_ge_base::<C>(level_before_frame);
                        lemma_page_size_ge_base::<C>(self.0.level);
                        owner0@.lemma_split_while_huge_compose(
                            page_size::<C>(level_before_frame),
                            page_size::<C>(self.0.level),
                        );
                        assert forall|idx: int|
                            regions0.contains(idx) implies #[trigger] regions.contains(idx) by {
                            reveal(<MetaRegionOwners as Inv>::inv);
                        };
                        Self::lemma_all_item_slots_preserved(regions0, *regions);
                    }

                    continue;
                },
            }
        }
    }

    /// Maps the item starting from the current address to a physical address range.
    ///
    /// Writes a page-table entry for `item` at the cursor's current slot,
    /// descending through intermediate levels as needed. If the slot already
    /// contains a mapping, the old entry is replaced and returned as
    /// `Err(PageTableFrag)` for the caller to drop after TLB coherence.
    /// If the slot was absent, returns `Ok(())`.
    ///
    /// After the call the cursor has advanced past the mapped region.
    ///
    /// # Panics
    ///
    /// This function will panic if
    ///  - the virtual address range to be mapped is out of the locked range;
    ///  - the current virtual address is not aligned to the page size of the
    ///    item to be mapped;
    ///  - the item's level is above the cursor's guard level.
    ///
    /// # Safety
    ///
    /// The caller should ensure that
    ///  - the range being mapped does not affect kernel's memory safety;
    ///  - the physical address to be mapped is valid and safe to use.
    ///
    /// # Verified Properties
    /// ## Preconditions
    /// - **Safety Invariants**: the global safety invariants ([`Cursor::invariants`]) must hold.
    /// - **Safety**: the mapped range must stay within the locked range and
    ///   end no later than the barrier end ([`Self::map_panic_conditions`]).
    /// - **Correctness**: the entry owner must be valid and the item's level must
    ///   fit within the guard level ([`Self::item_wf`]).
    /// - **Safety**: the item's metadata slot must exist in the region
    ///   tracking structure ([`Self::item_slot_in_regions`]).
    /// - **Safety**: the function will panic if the VA is out of range or
    ///   misaligned for the item's page size ([`Self::map_panic_conditions`]).
    /// ## Postconditions
    /// - **Safety Invariants**: the global safety invariants hold after the call.
    /// - **Correctness**: the abstract cursor view is updated by exactly the
    ///   `map_spec` operation — a single mapping is inserted at the current VA.
    /// - **Correctness**: if the old entry was absent, the result is `Ok(())`.
    /// - **Correctness**: existing paths in other live slots are preserved;
    ///   splitting a huge mapping may add child paths to data-frame slots.
    #[verus_spec(res =>
        with Tracked(owner): Tracked<&mut CursorOwner<'rcu, C>>,
             Tracked(entry_owner): Tracked<EntryOwner<C>>,
             Tracked(regions): Tracked<&mut MetaRegionOwners>,
             Tracked(guards): Tracked<&mut Guards>,
        requires
            // Base-page operations never clone a replaced subtree root.
            C::item_into_raw(item).1 <= 1,
            old(self).0.invariants(*old(owner), *old(regions), *old(guards)),
            old(self).item_wf(item, entry_owner),
            Self::item_slot_in_regions(item, *old(regions)),
            !old(self).map_panic_conditions(item),
        ensures
            final(regions).slots == old(regions).slots,
            // `map` both grafts nodes in on the way down and retires the
            // displaced child's edge, and the displaced entry is only
            // identified after the descent, so there is no name here for
            // the keys that moved. Only the authority is claimed; callers
            // that need a node's parentage state read it from `regions`.
            final(regions).parentage_auth() == old(regions).parentage_auth(),
            forall|idx: int| #![trigger final(regions).slot_owners[idx]]
                old(regions).contains(idx) && old(regions).ref_count(idx) != REF_COUNT_UNUSED ==> {
                    &&& final(regions).slot_owners[idx].metadata_perm.id()
                        == old(regions).slot_owners[idx].metadata_perm.id()
                    &&& final(regions).slot_owners[idx].usage == old(regions).slot_owners[idx].usage
                },
            !old(self).map_panic_conditions(item),
            final(self).0.invariants(*final(owner), *final(regions), *final(guards)),
            old(self).map_item_ensures(
                item,
                old(owner)@,
                final(owner)@,
            ),
            (C::item_into_raw(item).1 <= old(self).0.level
                && old(owner).cur_entry_owner().is_absent()) ==> res.is_ok(),
            res matches Err(PageTableFrag::StrayPageTable { .. }) ==> {
                &&& C::item_into_raw(item).1 > 1
                &&& !C::TOP_LEVEL_CAN_UNMAP ==> C::item_into_raw(item).1 < C::NR_LEVELS
            },
            forall|idx: int| #![trigger final(regions).slot_owners[idx].paths_in_pt]
                old(regions).contains(idx) &&
                idx != frame_to_index(C::item_into_raw(item).0) &&
                old(regions).ref_count(idx) != REF_COUNT_UNUSED ==>
                {
                    &&& old(regions).slot_owners[idx].paths_in_pt.subset_of(final(regions).slot_owners[idx].paths_in_pt)
                    &&& old(regions).slot_owners[idx].usage is PageTable
                        ==> final(regions).slot_owners[idx].paths_in_pt == old(regions).slot_owners[idx].paths_in_pt
                },
            forall|idx: int| #![trigger final(regions).slot_owners[idx].ref_count()]
                old(regions).contains(idx) &&
                old(regions).ref_count(idx) != REF_COUNT_UNUSED ==>
                final(regions).ref_count(idx) != REF_COUNT_UNUSED,
            forall|idx: int| #![trigger final(regions).slot_owners[idx].ref_count()]
                old(regions).contains(idx) &&
                idx != frame_to_index(C::item_into_raw(item).0) &&
                old(regions).ref_count(idx) != REF_COUNT_UNUSED ==>
                final(regions).ref_count(idx) == old(regions).ref_count(idx)
                    || (old(regions).slot_owners[idx].usage is PageTable
                        && final(regions).ref_count(idx) == old(regions).ref_count(idx) + 1),
            (C::item_into_raw(item).3@ is Some
                && old(regions).contains(frame_to_index(C::item_into_raw(item).0))
                && old(regions).ref_count(frame_to_index(C::item_into_raw(item).0)) > 0)
                ==>
                final(regions).ref_count(
                    frame_to_index(C::item_into_raw(item).0)) > 0,
            (C::item_into_raw(item).3@ is Some
                && old(regions).ref_count(
                    frame_to_index(C::item_into_raw(item).0))
                    <= REF_COUNT_MAX)
                ==>
                final(regions).ref_count(
                    frame_to_index(C::item_into_raw(item).0))
                    <= REF_COUNT_MAX,
            forall|idx: int| #![trigger final(regions).contains(idx)]
                old(regions).contains(idx) ==> final(regions).contains(idx),
            final(self).0.guard_level == old(self).0.guard_level,
            final(self).0.barrier_va == old(self).0.barrier_va,
            // Composed from its three steps: the descent (which allocates and
            // may split), the replacement, and the advance.
            old(owner).held_tree_wf() ==> final(owner).held_tree_wf(),
    )]
    #[verifier::spinoff_prover]
    #[verifier::rlimit(300)]
    pub unsafe fn map(&mut self, item: C::Item) -> (res: Result<(), PageTableFrag<C>>) {
        hide(<MetaRegionOwners as Inv>::inv);
        hide(page_size_spec);
        hide(CursorContinuation::view_mappings);
        hide(CursorOwner::view_mappings);
        hide(CursorContinuation::inv_children_rel);
        hide(CursorContinuation::inv_children);
        hide(CursorContinuation::pt_inv_children);
        hide(MetaSlotOwner::storage_perm);
        hide(MetaSlotOwner::vtable_ptr_perm);

        assert!(self.0.va < self.0.barrier_va.end);
        let (pa, level, prop, Tracked(raw_permission)) = C::item_into_raw(item);
        proof {
            C::lemma_paging_consts_properties();
            C::lemma_page_table_config_constant_properties();
            C::lemma_item_from_raw_roundtrip(item, pa, level, prop, Tracked(raw_permission));
        }
        assert!(
            level <= C::HIGHEST_TRANSLATION_LEVEL && level <= self.0.guard_level,
            "cursor level not suitable for mapping"
        );
        let size = page_size::<C>(level);
        assert_eq!(self.0.va % size, 0);

        proof {
            owner.lemma_barrier_va_bounds(self.0.va);
            assert(owner.in_barrier_va());
            owner.lemma_locked_range_vaddr_prefix_match(owner.va);
            owner.lemma_va_plus_page_size_no_overflow(level);
            owner.lemma_in_barrier_va_level_le_guard_level();
            lemma_page_size_monotone::<C>(level, C::NR_LEVELS as PagingLevel);
        }
        assert!(
            size <= self.0.barrier_va.end - self.0.va,
            "cursor virtual address out-of-bound for mapping"
        );

        let ghost target = Mapping {
            va_range: owner@.cur_slot_range(size),
            pa_range: pa..(pa + size) as usize,
            page_size: size,
            property: prop,
        };

        let rcu_guard = self.0.rcu_guard;

        #[verus_spec(with Tracked(owner), Tracked(regions), Tracked(guards))]
        self.map_loop(level, rcu_guard);

        let ghost owner1 = *owner;
        let ghost regions_before_new_child = *regions;

        proof {
            Self::lemma_item_slot_in_regions_facts(item, regions_before_new_child);
        }

        let tracked new_owner = owner.continuations.tracked_borrow(
            owner.level - 1,
        ).tracked_new_child(pa, prop, raw_permission);

        proof {
            let cont = owner1.continuations[owner1.level - 1];

            assert(PageTableOwner(new_owner)@.mappings == set![target]) by {
                owner1.lemma_new_child_mappings_eq_target(new_owner, pa, level, prop);

            };

            let ghost pa_idx_install = frame_to_index(pa);
            let ghost new_frame_path = new_owner.value().path;
            if raw_permission is Some {
                let tracked pa_slot_install = regions.tracked_borrow_mut_slot_owner(pa);
                pa_slot_install.paths_in_pt = pa_slot_install.paths_in_pt.insert(new_frame_path);

                owner1.no_node_at_idx_from_slot_key(regions_before_new_child, pa_idx_install);
                owner1.metaregion_preserved_under_path_insert(
                    regions_before_new_child,
                    *regions,
                    pa_idx_install,
                    new_frame_path,
                );

            }
            C::lemma_perm_well_formed_with_region_preserved(
                pa,
                Tracked(raw_permission),
                regions_before_new_child,
                *regions,
            );

            assert(regions.inv()) by {
                reveal(<MetaRegionOwners as Inv>::inv);
                assert forall|i: int| #[trigger] regions.slots.contains_key(i) implies {
                    &&& regions.slot_owners.contains_key(i)
                    &&& regions.slot_owners[i].inv()
                    &&& regions.slots[i].is_init()
                    &&& regions.slots[i].addr() == index_to_meta(i)
                    &&& regions.slots[i].value().wf(regions.slot_owners[i])
                    &&& regions.slot_owners[i].slot_vaddr == regions.slots[i].addr()
                } by {
                    reveal(MetaSlotOwner::storage_perm);
                    reveal(MetaSlotOwner::vtable_ptr_perm);
                };
            };
            if raw_permission is Some {
                regions.lemma_contains_valid_frame_paddr(pa);
            } else {
                new_owner.value().lemma_untracked_frame_metaregion_sound(*regions);
            }
            assert(new_owner.value().metaregion_sound(*regions)) by {
                reveal(<MetaRegionOwners as Inv>::inv);
            };
            let cont = owner.continuations[owner.level - 1];
            cont.lemma_inv_children_unroll(cont.idx as int);
            cont.lemma_inv_children_rel_unroll(cont.idx as int);
            cont.lemma_pt_inv_children_unroll(cont.idx as int);
            cont.lemma_map_children_unroll(
                PageTableOwner::<C>::metaregion_sound_pred(*regions),
                cont.idx as int,
            );
        }

        #[verus_spec(with Tracked(owner), Tracked(new_owner), Tracked(regions), Tracked(guards), Tracked(raw_permission))]
        let frag = self.replace_cur_entry(Child::Frame(pa, level, prop));

        let ghost owner2 = *owner;

        proof {
            owner1.lemma_cur_subtree_eq_filtered_mappings();
            owner.lemma_move_forward_owner_preserves_mappings();
        }

        #[verus_spec(with Tracked(owner), Tracked(regions), Tracked(guards))]
        self.0.move_forward();

        proof {
            owner2.lemma_frame_indices_bounded();
            owner2.move_forward_owner_restores();
            assert(owner.held_tree_wf() == owner2.held_tree_wf());
        }

        reveal(<MetaRegionOwners as Inv>::inv);

        proof {
            lemma_page_size_ge_base::<C>(level);
            lemma_nat_align_down_sound(owner2.va as nat, page_size::<C>(level) as nat);

            assert forall|idx: int| old(regions).contains(idx) implies #[trigger] regions.contains(
                idx,
            ) by {
                reveal(<MetaRegionOwners as Inv>::inv);
                assert(old(regions).slot_owners.contains_key(idx));
                assert(regions.slot_owners.contains_key(idx));
                assert(regions.slots.contains_key(idx));
            };
        }

        if let Some(frag) = frag {
            Err(frag)
        } else {
            Ok(())
        }
    }

    /// Finds and removes the first page table entry in the following range.
    ///
    /// Scans forward from the cursor's current position through up to `len`
    /// bytes. If a mapped entry is found (frame or page-table subtree), it is
    /// removed and returned as a [`PageTableFrag`]. The cursor advances past
    /// the removed entry. If no mapped entries exist in the range, returns
    /// `None` and the cursor advances past the search window.
    ///
    /// The returned fragment is either `Mapped` (a single frame was removed)
    /// or `StrayPageTable` (an entire subtree was removed). The caller should
    /// handle TLB coherence before dropping the fragment.
    ///
    /// Internally calls `find_next_impl(len, true, true)`: it stops at the
    /// highest possible level for unmapping and splits huge pages as needed.
    ///
    /// # Safety
    ///
    /// The caller should ensure that the range being unmapped does not affect
    /// kernel's memory safety.
    ///
    /// # Panics
    ///
    /// Panics if:
    ///  - the length is longer than the remaining range of the cursor;
    ///  - the length is not page-aligned.
    ///
    /// # Verified Properties
    /// ## Preconditions
    /// - **Safety Invariants**: the global safety invariants ([`Cursor::invariants`]) must hold.
    /// - **Safety**: the function will panic if `len` is not page aligned or exceeds
    ///   the remaining locked range ([`Cursor::find_next_panic_condition`]).
    /// ## Postconditions
    /// - **Safety Invariants**: the global safety invariants hold after the call.
    /// - **Correctness**: the cursor's VA never decreases, stays page-aligned, and
    ///   the barrier range is preserved.
    /// - **Correctness**: if an entry is found within `[old_va, old_va + len]`,
    ///   it is replaced by an absent entry, and the original entry is returned.
    /// - **Correctness**: if the entry represents a huge page whose size exceeds `len`,
    ///   it is split into pages at the next level and the first of those is replaced instead.
    /// - **Correctness**: the returned `StrayPageYable` has a `num_frames` field equal to
    ///   the number of removed mappings.
    /// - **Correctness**: if the result is `None`, there must have been no frames mapped in the range.
    /// - **Correctness**: if the result is `None`, the page table's abstract mappings are unchanged.
    /// ## Safety
    /// - It is always safe to unmap frames, but it is important to flush the TLB before mapping any
    ///   new frames in that range.
    /// - TODO: If this function is going to be called in a context where the stray page table will be
    ///   re-mapped or otherwise used for a purpose except flushing the TLB, we should also return
    ///   an owner object for that sub-tree.
    #[verus_spec(res =>
        with Tracked(owner): Tracked<&mut CursorOwner<'rcu, C>>,
             Tracked(regions): Tracked<&mut MetaRegionOwners>,
             Tracked(guards): Tracked<&mut Guards>,
        requires
            len < page_size::<C>(2),
            old(self).0.invariants(*old(owner), *old(regions), *old(guards)),
            !old(self).0.find_next_panic_condition(len),
        ensures
            final(self).0.invariants(*final(owner), *final(regions), *final(guards)),
            final(self).0.va >= old(self).0.va,
            final(self).0.va % PAGE_SIZE == 0,
            final(self).0.barrier_va == old(self).0.barrier_va,
            res is Some ==> final(self).0.va <= old(self).0.va + len,
            res is Some ==> final(self).0.va > old(self).0.va,
            res is Some ==> final(owner).in_barrier_va() || final(owner).at_or_past_barrier_end(),
            res is None ==> {
                &&& final(owner)@.cur_va >= (old(owner)@.cur_va + len) as Vaddr
                &&& final(owner)@.mappings == old(owner)@.mappings
                &&& old(owner)@.mappings.filter(|m: Mapping|
                    old(owner)@.cur_va <= m.va_range.start < (old(owner)@.cur_va + len) as Vaddr) == Set::<Mapping>::empty()
            },
            res matches Some(PageTableFrag::Mapped { va, item }) ==> {
                let m = CursorView::<C>::item_into_mapping(va, item);
                let view = CursorView::<C> {
                    cur_va: va as Vaddr,
                    mappings: old(owner)@.mappings,
                    phantom: PhantomData,
                };
                &&& old(owner)@.mappings.filter(|m: Mapping|
                    old(self).0.va <= m.va_range.start < va) == Set::<Mapping>::empty()
                &&& final(owner)@.mappings.filter(|m2: Mapping|
                    va <= m2.va_range.start < final(self).0.va) == Set::<Mapping>::empty()
                // Splits only affect the entry at va; entries before it are untouched.
                &&& forall |m2: Mapping|
                    #![auto] final(owner)@.mappings.contains(m2) && old(self).0.va <= m2.va_range.start
                    && m2.va_range.start < va ==> old(owner)@.mappings.contains(m2)
                &&& old(self).0.va <= va && (va as usize) < old(self).0.va + len
                &&& final(owner)@.mappings == view.split_while_huge(m.page_size).mappings - set![m]
                &&& view.split_while_huge(m.page_size).mappings.contains(m)
                &&& m.page_size >= PAGE_SIZE
            },
            res matches Some(PageTableFrag::StrayPageTable { va, len: len_frag, num_frames, .. }) ==> {
                let subtree = old(owner)@.mappings.filter(
                    |m: Mapping| va <= m.va_range.start < va + len_frag);
                &&& old(owner)@.mappings.filter(|m: Mapping|
                    old(self).0.va <= m.va_range.start < va) == Set::<Mapping>::empty()
                &&& final(owner)@.mappings.filter(|m2: Mapping|
                    va <= m2.va_range.start < final(self).0.va) == Set::<Mapping>::empty()
                // Entries before the removed subtree are untouched.
                &&& forall |m2: Mapping|
                    #![auto] final(owner)@.mappings.contains(m2) && old(self).0.va <= m2.va_range.start
                    && m2.va_range.start < va ==> old(owner)@.mappings.contains(m2)
                &&& va >= old(self).0.va
                &&& va + len_frag <= old(self).0.va + len
                &&& final(owner)@.mappings == old(owner)@.mappings.difference(subtree)
                &&& subtree.len() == num_frames as nat
            },
    )]
    #[verifier::spinoff_prover]
    #[verifier::rlimit(300)]
    pub unsafe fn take_next(&mut self, len: usize) -> (r: Option<PageTableFrag<C>>) {
        hide(<CursorOwner as Inv>::inv);
        hide(<MetaRegionOwners as Inv>::inv);
        hide(CursorContinuation::inv_children);
        hide(CursorOwner::map_full_tree);
        hide(CursorOwner::nodes_locked);
        hide(TreeNode::inv);
        proof {
            C::lemma_paging_consts_properties();
            C::lemma_page_table_config_constant_properties();
        }
        let find_result = #[verus_spec(with Tracked(owner), Tracked(regions), Tracked(guards))]
        self.0.find_next_impl(len, true, true);

        if find_result.is_none() {
            return None;
        }
        let tracked subtree = owner.tracked_new_absent_subtree();

        proof {
            assert(subtree.value().inv()) by {
                reveal(TreeNode::inv);
            };
        }

        let ghost owner_before_replace = *owner;
        let ghost regions_before_replace = *regions;
        let ghost level_after_find = self.0.level;
        proof {
            if owner.cur_entry_owner().is_node() {
                reveal(<CursorOwner as Inv>::inv);
                owner.lemma_inv_continuation(owner.level - 1);
                let cont = owner.continuations[owner.level - 1];
                cont.lemma_inv_children_rel_unroll(cont.idx as int);
                cont.lemma_inv_children_unroll(cont.idx as int);
                reveal(TreeNode::inv);
                assert(owner.cur_entry_owner().inv());
                assert(2 <= self.0.level);
                lemma_page_size_monotone::<C>(2, self.0.level);
                assert(len >= page_size::<C>(2));
            }
        }

        #[verus_spec(with Tracked(owner), Tracked(subtree), Tracked(regions), Tracked(guards), Tracked(None))]
        let frag = self.replace_cur_entry(Child::None);

        proof {
            owner.lemma_move_forward_increases_va();
        }
        let ghost owner_before_move = *owner;

        #[verus_spec(with Tracked(owner), Tracked(regions), Tracked(guards))]
        self.0.move_forward();

        proof {
            old(owner).view_preserves_inv();

            // The scan may split and the replacement detaches; the advance
            // moves neither.
            owner_before_move.lemma_frame_indices_bounded();
            owner_before_move.move_forward_owner_restores();
            assert(owner.held_tree_wf() == owner_before_move.held_tree_wf());

            owner_before_move.lemma_move_forward_owner_preserves_mappings();

            if frag.unwrap() is Mapped {
                let va = frag.unwrap()->Mapped_va;
                let item = frag.unwrap()->Mapped_item;
                let m = CursorView::<C>::item_into_mapping(va, item);

                let ghost cur_st = owner_before_replace.cur_subtree();
                owner_before_replace.view_preserves_inv();
                owner_before_replace.lemma_cur_subtree_inv();
                owner_before_replace.lemma_cur_entry_frame_present();
                assert(cur_st.value().inv()) by {
                    reveal(TreeNode::inv);
                };
                owner_before_replace.lemma_inv_continuation(owner_before_replace.level - 1);
                let cont = owner_before_replace.continuations[owner_before_replace.level - 1];
                assert(cont.all_some()) by {
                    reveal(<CursorOwner as Inv>::inv);
                };
                cont.lemma_inv_children_rel_unroll(cont.idx as int);
                owner_before_replace.lemma_new_child_mappings_eq_target(
                    cur_st,
                    cur_st.value().frame().mapped_pa,
                    level_after_find,
                    cur_st.value().frame().prop,
                );

                let view = CursorView::<C> {
                    cur_va: va,
                    mappings: old(owner)@.mappings,
                    phantom: PhantomData,
                };
                lemma_page_size_ge_base::<C>(level_after_find);
                view.lemma_split_while_huge_preserves_cur_va(page_size::<C>(level_after_find));
                owner_before_replace.lemma_cur_subtree_eq_filtered_mappings();
                let ghost target = Mapping {
                    va_range: owner_before_replace@.cur_slot_range(m.page_size),
                    pa_range: cur_st.value().frame().mapped_pa..(cur_st.value().frame().mapped_pa
                        + m.page_size) as usize,
                    page_size: m.page_size,
                    property: cur_st.value().frame().prop,
                };
                assert(owner_before_replace@.mappings.filter(
                    |m2: Mapping|
                        owner_before_replace@.cur_va <= m2.va_range.start
                            < owner_before_replace@.cur_va + m.page_size,
                ).contains(target));
                let ghost removed_idx = frame_to_index(cur_st.value().frame().mapped_pa);
                owner.view_preserves_inv();
                assert forall|m2: Mapping|
                    owner@.mappings.contains(m2) && old(self).0.va <= m2.va_range.start
                        < va implies #[trigger] old(owner)@.mappings.contains(m2) by {
                    view.split_while_huge_refinement(m.page_size, m2);
                    if !view.mappings.contains(m2) {
                        let parent = choose|parent: Mapping| #[trigger]
                            view.mappings.contains(parent) && parent.va_range.start
                                <= m2.va_range.start && m2.va_range.end <= parent.va_range.end
                                && m2.pa_range.start == (parent.pa_range.start + (m2.va_range.start
                                - parent.va_range.start)) as Paddr && m2.property
                                == parent.property;
                        if parent.va_range.start >= old(self).0.va {
                            assert(old(owner)@.mappings.filter(
                                |e: Mapping| old(self).0.va <= e.va_range.start < va,
                            ).contains(parent));
                        } else {
                            let covering = old(owner)@.mappings.filter(
                                |e: Mapping| e.va_range.start <= old(self).0.va < e.va_range.end,
                            );
                            assert(covering.contains(parent));
                            vstd::set::lemma_set_contains_len(covering, parent);
                            assert(old(owner)@.present());
                        }
                    }
                };
                let ghost removed_path = cur_st.value().path;
                let ghost regions_pre_remove = *regions;

                assert(owner_before_replace.cur_entry_owner().metaregion_sound(
                    regions_before_replace,
                )) by {
                    reveal(<CursorOwner as Inv>::inv);
                    reveal(CursorContinuation::map_children);
                    reveal(CursorOwner::map_full_tree);
                };

                if cur_st.value().frame_is_tracked() {
                    regions_pre_remove.lemma_contains_valid_frame_paddr(
                        cur_st.value().frame().mapped_pa,
                    );
                    let tracked mut so_rm = regions.tracked_borrow_mut_slot_owner(
                        cur_st.value().frame().mapped_pa,
                    );
                    so_rm.paths_in_pt = so_rm.paths_in_pt.remove(removed_path);
                }
                let ghost owner_final = *owner;
                let ghost obr_subtree = PageTableOwner(
                    owner_before_replace.cur_subtree(),
                )@.mappings;
                assert(owner_final@.mappings == owner_before_replace@.mappings - obr_subtree);
                if cur_st.value().frame_is_tracked() {
                    owner_final.take_next_remove_path_preserves_metaregion(
                        owner_before_replace,
                        regions_pre_remove,
                        *regions,
                        removed_idx,
                        removed_path,
                        target,
                    );
                }
                assert(regions.inv()) by {
                    reveal(<MetaRegionOwners as Inv>::inv);
                };
            }
            owner_before_replace.lemma_cur_subtree_eq_filtered_mappings();
        }

        frag
    }

    /// Applies the operation to the next slot of mapping within the range.
    ///
    /// The range to be found in is the current virtual address with the
    /// provided length.
    ///
    /// The function stops and yields the actually protected range if it has
    /// actually protected a page, no matter if the following pages are also
    /// required to be protected.
    ///
    /// It also makes the cursor moves forward to the next page after the
    /// protected one. If no mapped pages exist in the following range, the
    /// cursor will stop at the end of the range and return [`None`].
    ///
    /// # Safety
    ///
    /// The caller should ensure that:
    ///  - the range being protected with the operation does not affect
    ///    kernel's memory safety;
    ///  - the privileged flag `AVAIL1` should not be altered if in the kernel
    ///    page table (the restriction may be lifted in the futures).
    ///
    /// # Panics
    ///
    /// Panics if:
    ///  - the length is longer than the remaining range of the cursor;
    ///  - the length is not page-aligned.
    ///
    /// # Verified Properties
    /// ## Preconditions
    /// - **Safety Invariants**: the global safety invariants ([`Cursor::invariants`]) must hold.
    /// - **Liveness**: the function will panic if `len` is not page aligned or exceeds
    ///   the remaining locked range ([`Cursor::find_next_panic_condition`]).
    /// - **Correctness**: the current entry must be a frame, and `op` must be callable
    ///   on its current property (vacuously true unless we're verifying the caller).
    /// ## Postconditions
    /// - **Safety Invariants**: the global safety invariants hold after the call.
    /// ## Safety
    /// - It is safe to call this function, but depending on the details of `op`, it may be necessary
    ///   to flush the TLB afterward. We do not model the behavior of `op`.
    #[verifier::rlimit(200)]
    #[verus_spec(res =>
        with Tracked(owner): Tracked<&mut CursorOwner<'rcu, C>>,
             Tracked(regions): Tracked<&mut MetaRegionOwners>,
             Tracked(guards): Tracked<&mut Guards>,
        requires
            old(self).0.invariants(*old(owner), *old(regions), *old(guards)),
            forall |p: PageProperty| op.requires((p,)),
            forall |pa: Paddr, level: PagingLevel, p_in: PageProperty, p_out: PageProperty,
                perm: Tracked<Option<FrameRawPerms>>| #![auto]
                op.ensures((p_in,), p_out)
                    && C::raw_item_well_formed((pa, level, p_in, perm)) ==> (
                    C::item_into_raw(C::item_from_raw(pa, level, p_out, perm)).3@
                        is Some
                ) == (perm@ is Some),
            forall |pa: Paddr, level: PagingLevel, p_in: PageProperty, p_out: PageProperty| #![auto]
                op.ensures((p_in,), p_out) && C::E::new_page_req(pa, level, p_in) ==>
                    C::E::new_page_req(pa, level, p_out),
            !old(self).0.find_next_panic_condition(len),
        ensures
            final(self).0.invariants(*final(owner), *final(regions), *final(guards)),
            final(self).0.barrier_va == old(self).0.barrier_va,
            // Composed from its three steps: the scan (which may split), the
            // protect, and the advance. Each preserves the held tree.
            old(owner).held_tree_wf() ==> final(owner).held_tree_wf(),
    )]
    pub unsafe fn protect_next(
        &mut self,
        len: usize,
        op: impl FnOnce(PageProperty) -> PageProperty,
    ) -> Option<Range<Vaddr>> {
        (#[verus_spec(with Tracked(owner), Tracked(regions), Tracked(guards))]
        self.0.find_next_impl(len, false, true))?;

        #[verus_spec(with Tracked(owner), Tracked(regions), Tracked(guards))]
        self.protect_cur_entry(op);

        #[verus_spec(with Tracked(owner))]
        let protected_va = self.0.cur_va_range();

        let ghost owner_before_move = *owner;
        #[verus_spec(with Tracked(owner), Tracked(regions), Tracked(guards))]
        self.0.move_forward();

        proof {
            owner_before_move.lemma_frame_indices_bounded();
            owner_before_move.move_forward_owner_restores();
            assert(owner.held_tree_wf() == owner_before_move.held_tree_wf());
        }

        Some(protected_va)
    }

    /// Replaces the current entry with `new_child` and returns the old entry
    /// as a [`PageTableFrag`], or `None` if the old entry was absent.
    ///
    /// This is the low-level primitive used by [`Self::map`] and
    /// [`Self::take_next`]. It swaps the page-table entry at the cursor's
    /// current slot, updating the ghost ownership tree accordingly. The
    /// cursor position and level are unchanged after the call.
    ///
    /// # Verified Properties
    /// ## Preconditions
    /// - **Safety Invariants**: the global safety invariants ([`Cursor::invariants`]) must hold,
    ///   with the owner in the locked range and not `popped_too_high`.
    /// - **New entry validity**: `new_owner` must be a valid ownership subtree at the
    ///   correct tree level and path, with `new_child.wf(new_owner.value)`.
    /// - **Region tracking**: `new_owner.value` must already satisfy `metaregion_sound`.
    /// - **Whole sub-tree held**: if the entry being replaced is a page table node, its
    ///   whole VA range must lie inside `barrier_va`. This is strictly stronger than the
    ///   neighbouring `in_barrier_va()`, which constrains only `va`: the cursor locks every
    ///   node that *overlaps* the barrier, so a node straddling it does not have its whole
    ///   sub-tree held, and `dfs_mark_stray_and_unlock` could not tear it down.
    /// ## Postconditions
    /// - **Safety Invariants**: the global safety invariants hold after the call.
    /// - **Correctness**: the abstract mappings are updated by removing the old
    ///   subtree's mappings and inserting `new_owner`'s mappings.
    /// - **Correctness**: the cursor's VA, level, guard level, and barrier range are
    ///   all unchanged.
    /// - **Correctness**: if the old entry was absent, `None` is returned; otherwise
    ///   `Some(frag)` is returned. A `Mapped` fragment carries the old frame's
    ///   paddr, level, and property. A `StrayPageTable` fragment carries the old
    ///   subtree's VA range and mapping count.
    /// - **Correctness**: `paths_in_pt` is preserved for all metadata slots except
    ///   the one belonging to `new_owner.value`.
    #[verus_spec(res =>
        with Tracked(owner): Tracked<&mut CursorOwner<'rcu, C>>,
             Tracked(new_owner): Tracked<OwnerSubtree<C>>,
             Tracked(regions): Tracked<&mut MetaRegionOwners>,
             Tracked(guards): Tracked<&mut Guards>,
             Tracked(new_frame_perm): Tracked<Option<crate::specs::mm::frame::frame_specs::FrameRawPerms>>,
        requires
            new_frame_perm == new_owner.value().slot_snapshot().frame,
            old(owner).cur_entry_owner().is_node() ==> {
                &&& old(regions).ref_count(frame_to_index(old(owner).cur_entry_owner().meta_slot_paddr()->0)) < REF_COUNT_MAX
                &&& C::TOP_LEVEL_CAN_UNMAP || old(self).0.level < C::NR_LEVELS
            },
            old(self).0.invariants(*old(owner), *old(regions), *old(guards)),
            old(owner).in_barrier_va(),
            // A page-table node is only removed if it lies entirely in the
            // cursor's range, so the cursor holds its whole sub-tree.
            old(owner).cur_entry_owner().is_node() ==> {
                &&& old(owner).barrier_va.start <= old(owner).cur_va_range().start
                &&& old(owner).cur_va_range().end <= old(owner).barrier_va.end
            },
            !old(owner).popped_too_high,
            new_owner.inv(),
            !new_owner.value().is_node(),
            new_owner.level() == old(owner).continuations[old(owner).level - 1].tree_level + 1,
            new_owner.value().parent_level == old(owner).continuations[old(owner).level
                - 1].child().value().parent_level,
            new_owner.value().path == old(owner).continuations[old(owner).level - 1].path().push_tail(
                old(owner).continuations[old(owner).level - 1].idx as int,
            ),
            new_child.wf(new_owner.value()),
            new_owner == OwnerSubtree::new_val(new_owner.value(), new_owner.level() as nat),
            new_owner.value().metaregion_sound(*old(regions)),
            new_owner.subtree_satisfies(
                new_owner.value().path,
                CursorOwner::<'rcu, C>::node_unlocked(*old(guards), owner.barrier_va),
            ),
        ensures
            final(regions).slots == old(regions).slots,
            // The displaced child's edge is retired. No edge is minted here:
            // the incoming child is never a page table node.
            Entry::<C>::parentage_replaced(
                old(owner).cur_entry_owner(),
                new_owner.value(),
                *old(regions),
                *final(regions),
            ),
            forall|idx: int| #![trigger final(regions).slot_owners[idx]]
                old(regions).contains(idx) ==> {
                    &&& final(regions).slot_owners[idx].metadata_perm.id()
                        == old(regions).slot_owners[idx].metadata_perm.id()
                    &&& final(regions).slot_owners[idx].usage == old(regions).slot_owners[idx].usage
                },
            res matches Some(PageTableFrag::StrayPageTable { .. }) && !C::TOP_LEVEL_CAN_UNMAP
                ==> old(owner).level < C::NR_LEVELS,
            final(owner)@.mappings == old(owner)@.mappings - PageTableOwner(
                old(owner).cur_subtree(),
            )@.mappings + PageTableOwner(new_owner)@.mappings,
            final(self).0.invariants(*final(owner), *final(regions), *final(guards)),
            final(self).0.barrier_va == old(self).0.barrier_va,
            final(owner).va == old(owner).va,
            final(self).0.va == old(self).0.va,
            final(self).0.level == old(self).0.level,
            final(owner).guard_level == old(owner).guard_level,
            final(owner).in_barrier_va(),
            old(owner).cur_entry_owner().is_absent() ==> res is None,
            !old(owner).cur_entry_owner().is_absent() ==> res is Some,
            res matches Some(PageTableFrag::Mapped { va, item }) ==> {
                let (pa, lvl, prop, _perm) = C::item_into_raw(item);
                &&& old(owner).cur_entry_owner().is_frame()
                &&& va == old(self).0.va
                &&& lvl == old(self).0.level
                &&& pa == old(owner).cur_entry_owner().frame().mapped_pa
                &&& prop == old(owner).cur_entry_owner().frame().prop
            },
            res matches Some(PageTableFrag::StrayPageTable { va, len, num_frames, .. }) ==> {
                &&& va == old(self).0.va
                &&& len == page_size::<C>(old(self).0.level)
                &&& old(owner).cur_entry_owner().is_node()
                &&& num_frames as nat == PageTableOwner(old(owner).cur_subtree())@.mappings.len()
            },
            forall|idx: int|
                #![trigger final(regions).slot_owners[idx].paths_in_pt]
                (new_owner.value().is_absent() || idx != frame_to_index(
                    new_owner.value().meta_slot_paddr()->0,
                )) ==> final(regions).slot_owners[idx].paths_in_pt == old(
                    regions,
                ).slot_owners[idx].paths_in_pt,
            forall|idx: int|
                #![trigger final(regions).contains(idx)]
                old(regions).contains(idx) ==> final(regions).contains(idx),
            forall|idx: int|
                #![trigger final(regions).slot_owners[idx].ref_count()]
                final(regions).ref_count(idx) == old(regions).ref_count(idx)
                    + if old(owner).cur_entry_owner().is_node()
                        && idx == frame_to_index(old(owner).cur_entry_owner().meta_slot_paddr()->0) {
                        1int
                    } else {
                        0int
                    },
            res is None ==> final(regions).slots == old(regions).slots,
            res matches Some(PageTableFrag::Mapped { .. }) && new_owner.value().is_absent() ==> forall|idx: int|
                #![trigger final(regions).slot_owners[idx]]
                final(regions).slot_owners[idx] == old(regions).slot_owners[idx],
            // Replacing an entry detaches: the displaced child's edge is
            // retired and nothing is grafted, the incoming child never being a
            // page table node. The detached sub-tree's bundles go back to their
            // locks, which is a change only to addresses under it.
            old(owner).held_tree_wf() ==> final(owner).held_tree_wf(),
    )]
    #[verifier::spinoff_prover]
    #[verifier::rlimit(200)]
    fn replace_cur_entry(&mut self, new_child: Child<C>) -> Option<PageTableFrag<C>> {
        hide(page_size_spec);
        hide(MetaSlotOwner::storage_perm);
        hide(MetaSlotOwner::vtable_ptr_perm);
        // Keep quantified child predicates out of this replacement proof's ambient context.
        hide(CursorOwner::view_mappings);
        hide(CursorContinuation::view_mappings);
        hide(<CursorOwner as Inv>::inv);
        hide(CursorContinuation::inv_children_rel);
        hide(CursorContinuation::inv_children);
        hide(CursorContinuation::pt_inv_children);
        hide(CursorOwner::nodes_locked);
        hide(<MetaRegionOwners as Inv>::inv);
        proof {
            C::lemma_paging_consts_properties();
            C::lemma_page_table_config_constant_properties();
        }
        broadcast use {CursorContinuation::group_lemmas, CursorOwner::group_lemmas};

        let ghost owner0 = *owner;
        let ghost regions0 = *regions;
        let ghost guards_initial = *guards;
        let rcu_guard = self.0.rcu_guard;

        let tracked mut new_owner = new_owner;

        let va = self.0.va;
        let level = self.0.level;

        assert(1 <= owner0.level <= C::NR_LEVELS && pte_index_spec::<C>(
            owner0.va,
            (owner0.level) as PagingLevel,
        ) == owner0.continuations[owner0.level - 1].idx && owner0.continuations[owner0.level
            - 1].all_some() && owner0.continuations[owner0.level - 1].level() == owner0.level
            && self.0.path[level - 1] is Some) by {
            reveal(<CursorOwner as Inv>::inv);
        };
        proof {
            owner0.lemma_inv_continuation(owner0.level - 1);
            owner0.lemma_in_barrier_va_top_index_bounds();
            self.0.lemma_pte_index_matches_owner(owner0);
        }
        let entry_idx = pte_index::<C>(self.0.va, self.0.level);

        proof {
            owner.lemma_cur_node_locked(*guards);
            // The spine's held-ness, taken while the owner is still whole: it
            // is what lets `held_tree_wf` be descended to this frame.
            owner.tracked_lemma_spine_held(*guards, *regions);
            owner.lemma_spine_avoids_cur_node();
            if owner0.held_tree_wf() {
                // `held_nodes_wf` fixes the depth at the root node's level, which is
                // the guard level: `inv` says so frame by frame.
                lemma_restore_to_level_root(owner0, owner0.guard_level);
                assert(owner0.continuations[owner0.guard_level - 1].level() == owner0.guard_level)
                    by {
                    reveal(<CursorOwner as Inv>::inv);
                };
                lemma_restore_to_level_descends(owner0, owner0.guard_level, owner0.level as nat);
            }
        }
        let ghost parent_addr = owner.cur_node_addr();
        let ghost spine_held = owner.continuations;
        let tracked mut continuation = owner.continuations.tracked_remove(owner.level - 1);
        let ghost cont0 = continuation;

        let tracked mut old_child_owner = continuation.tracked_take_child();
        // Mutated in place: the bundle never leaves `bundles`.
        let tracked mut parent_bundle = owner.held_bundles.tracked_borrow_mut(parent_addr);

        let ghost cont1 = continuation;
        proof {
            cont0.take_child_preserves_inv();
        }
        assert(cont1.view_mappings() == cont0.view_mappings()
            - cont0.view_mappings_take_child_spec()) by {
            cont0.view_mappings_take_child();
        }

        let ghost old_child_pre_replace = old_child_owner.value();

        proof {
            cont0.lemma_inv_children_rel_unroll(cont0.idx as int);
            assert(cont0.entry_own.metaregion_sound(regions0)) by {
                reveal(CursorOwner::path_metaregion_sound);
            };
            cont0.lemma_map_children_unroll(
                PageTableOwner::<C>::metaregion_sound_pred(regions0),
                cont0.idx as int,
            );
        }

        proof {
            continuation.entry_own.tracked_borrow_node().tracked_lemma_holds(&parent_bundle);
        }

        proof_decl! {
            let tracked old_frame_perm: Option<crate::specs::mm::frame::frame_specs::FrameRawPerms>;
        }
        let old = {
            let node = path_slot_as_mut(&mut self.0.path, level as usize - 1);

            let tracked old_child_value = old_child_owner.tracked_borrow_mut_value();
            let tracked new_value = new_owner.tracked_borrow_mut_value();
            #[verus_spec(with Tracked(regions),
                Tracked(old_child_value),
                Tracked(new_value),
                Tracked(continuation.entry_own.tracked_borrow_mut_node()),
                Tracked(&mut parent_bundle),
                Tracked(new_frame_perm) => Tracked(old_frame_perm)
            )]
            node.replace_child(entry_idx, new_child)
        };

        proof {
            continuation.entry_own.node().lemma_holds_inv_bundle(*parent_bundle);
        }
        proof {
            // Borrow ended; `owner.held_bundles` is the old map with this bundle
            // replaced, and the write kept its lock constant.
            guards.lemma_held_bundles_wf_replace(
                owner0.held_bundles,
                parent_addr,
                owner.held_bundles[parent_addr],
            );
        }

        proof {
            continuation.tracked_put_child(new_owner);
            cont1.view_mappings_put_child(new_owner);

            let ghost final_cont = continuation;
            owner.continuations.tracked_insert(owner.level - 1, continuation);

            PageTableOwner(new_owner).lemma_non_node_pt_inv_at_depth(
                (INC_LEVELS - new_owner.level()) as nat,
            );
            final_cont.lemma_continuation_inv_holds_after_child_restore(
                cont0,
                cont0.entry_own.node(),
            );
            assert(owner.inv()) by {
                reveal(<CursorOwner as Inv>::inv);
            };
            CursorOwner::view_mappings_replace_lowest(owner0, *owner, cont0, final_cont);

            let old_sub = cont0.view_mappings_take_child_spec();
            let new_sub = PageTableOwner(new_owner).view_rec(
                cont1.path().push_tail(cont1.idx as int),
            );
            assert(final_cont.view_mappings() == cont1.view_mappings() + new_sub);
            lemma_replace_cur_entry_mapping_sets(
                owner0.view_mappings(),
                cont0.view_mappings(),
                final_cont.view_mappings(),
                old_sub,
                new_sub,
            );

            let level = owner0.level;
            let idx = cont0.idx as int;

            let f_neq_old = |entry: EntryOwner<C>, path: TreePath<NR_ENTRIES>|
                entry.meta_slot_paddr_neq(old_child_pre_replace);
            let f_sound = PageTableOwner::<C>::metaregion_sound_pred(regions0);
            let g_sound = PageTableOwner::<C>::metaregion_sound_pred(*regions);
            let f_unlocked = CursorOwner::node_unlocked(guards_initial, owner.barrier_va);

            assert forall|i: int| #![auto] owner0.level <= i < C::NR_LEVELS implies {
                owner.continuations[i].map_children(g_sound)
            } by {
                reveal(<CursorOwner as Inv>::inv);
                let cont = owner0.continuations[i];
                if old_child_pre_replace.is_node() {
                    // Old child is a node: use lemma_neq_old_from_path_disjoint + neq_old_preserved.
                    assert forall|j: int|
                        #![auto]
                        0 <= j < NR_ENTRIES
                            && cont.children[j] is Some implies cont.children[j].unwrap().subtree_satisfies(
                    cont.path().push_tail(j), g_sound) by {
                        cont.lemma_map_children_unroll(f_sound, j);
                        let subtree = cont.children[j].unwrap();
                        let path_j = cont.path().push_tail(j);
                        cont.lemma_pt_inv_children_unroll(j);
                        cont.lemma_inv_children_rel_unroll(j);
                        PageTableOwner::<C>::lemma_pt_inv_implies_path_correct(subtree, path_j);
                        PageTableOwner::<C>::lemma_neq_old_from_path_disjoint(
                            subtree,
                            path_j,
                            old_child_pre_replace,
                            regions0,
                        );
                        OwnerSubtree::lemma_subtree_satisfies_implies_and(
                            subtree,
                            path_j,
                            f_sound,
                            f_neq_old,
                            g_sound,
                        );
                    };
                    reveal(CursorContinuation::map_children);
                } else {
                    cont.map_children_lift(f_sound, g_sound);
                }
            };

            let child_path = final_cont.path().push_tail(idx as int);

            if old_child_pre_replace.is_node() {
                assert(final_cont.map_children(g_sound)) by {
                    assert forall|j: int|
                        #![auto]
                        0 <= j < NR_ENTRIES
                            && final_cont.children[j] is Some implies final_cont.children[j].unwrap().subtree_satisfies(
                    final_cont.path().push_tail(j), g_sound) by {
                        if j != idx {
                            cont0.lemma_map_children_unroll(f_sound, j);
                            let subtree = cont0.children[j].unwrap();
                            let path_j = final_cont.path().push_tail(j);
                            cont0.lemma_pt_inv_children_unroll(j);
                            cont0.lemma_inv_children_rel_unroll(j);
                            PageTableOwner::<C>::lemma_pt_inv_implies_path_correct(subtree, path_j);
                            PageTableOwner::<C>::lemma_neq_old_from_path_disjoint(
                                subtree,
                                path_j,
                                old_child_pre_replace,
                                regions0,
                            );
                            OwnerSubtree::lemma_subtree_satisfies_implies_and(
                                subtree,
                                path_j,
                                f_sound,
                                f_neq_old,
                                g_sound,
                            );
                        }
                    };
                    reveal(CursorContinuation::map_children);
                };
            } else {
                final_cont.lemma_map_children_lift_skip_idx(cont0, idx as int, f_sound, g_sound);
            }

            final_cont.lemma_map_children_lift_skip_idx(cont0, idx as int, f_unlocked, f_unlocked);

            assert(owner.path_metaregion_sound(*regions)) by {
                reveal(CursorOwner::path_metaregion_sound);
                reveal(<CursorOwner as Inv>::inv);
                assert forall|i: int|
                    #![trigger owner.continuations[i]]
                    owner.level - 1 <= i
                        < C::NR_LEVELS implies owner.continuations[i].entry_own.metaregion_sound(
                    *regions,
                ) by {
                    let eo = owner0.continuations[i].entry_own;
                    assert(g_sound(eo, owner0.continuations[i].path()));
                };
            };

        }

        proof {
            // **The held tree, across the replacement.** The parent's bundle was
            // rewritten in place, retiring the displaced child's edge; nothing
            // was grafted, the incoming child not being a node. Everything off
            // the cursor's own slot is untouched, which the guards settle: the
            // subtrees hanging off the frames are unguarded while the frame
            // this write touched is guarded.
            if owner0.held_tree_wf() {
                let cont_new = owner.continuations[owner.level - 1];
                reveal(CursorOwner::nodes_locked);
                assert(owner0.continuations[owner0.level - 1].node_locked(guards_initial));
                assert(guards_initial.lock_held(parent_addr));
                assert(owner.held_bundles =~= owner0.held_bundles.insert(
                    parent_addr,
                    owner.held_bundles[parent_addr],
                ));
                assert(node_bundle_ok(cont_new.entry_own.node(), owner.held_bundles));
                lemma_off_spine_bundles_agree_rewrite(
                    owner0,
                    guards_initial,
                    owner.held_bundles,
                    parent_addr,
                );
                assert(cont0 == owner0.continuations[owner0.level - 1]);
                lemma_detach_preserves_held_nodes_wf_rec(
                    cont0.as_subtree(),
                    owner0.held_bundles,
                    cont_new.as_subtree(),
                    owner.held_bundles,
                    cont0.idx as int,
                    owner0.level as nat,
                );
            }
        }

        let result = match old {
            Child::None => None,
            Child::Frame(pa, ch_level, prop) => {
                let tracked raw_permission = old_frame_perm;
                // SAFETY:
                // This is part of (if `split_huge` happens) a page table item mapped
                // with a previous call to `C::item_into_raw`, where:
                //  - The physical address and the paging level match it;
                //  - The item part is now unmapped so we can take its ownership.
                //
                // For page table configs that require the `AVAIL1` flag to be kept
                // (currently, only kernel page tables), the callers of the unsafe
                // `protect_next` method uphold this invariant.
                let item = unsafe { C::item_from_raw(pa, level, prop, Tracked(raw_permission)) };
                proof {
                    C::lemma_item_into_raw_roundtrip(pa, level, prop, Tracked(raw_permission));
                }
                Some(PageTableFrag::Mapped { va, item })
            },
            Child::PageTable(mut pt) => {
                // debug_assert_eq!(pt.level(), level - 1);
                /* Use the configuration's active root level.
                 * Origin Rust: if !C::TOP_LEVEL_CAN_UNMAP && level as usize == NR_LEVELS {
                 */
                if !C::TOP_LEVEL_CAN_UNMAP && level == C::NR_LEVELS {
                    let _ = ManuallyDrop::new(pt);
                    panic!("Unmapping shared kernel page table nodes");
                }
                // SAFETY: We must have locked this node.
                // The node's owner stays in the sub-tree, which
                // `dfs_mark_stray_and_unlock` walks.

                let ghost old_node = old_child_owner.value().node();

                let borrow_pt = pt.borrow();

                let ghost guards0 = *guards;

                proof {
                    cont0.lemma_map_children_unroll(
                        CursorOwner::node_unlocked(guards0, owner.barrier_va),
                        cont0.idx as int,
                    );
                }
                let locked_pt = unsafe {
                    #[verus_spec(with Tracked(guards))]
                    borrow_pt.make_guard_unchecked(rcu_guard)
                };

                proof {
                    owner.lemma_map_children_implies(
                        CursorOwner::node_unlocked(guards0, owner.barrier_va),
                        CursorOwner::node_unlocked_except(
                            *guards,
                            old_node.slot_vaddr(),
                            owner.barrier_va,
                        ),
                    );
                }

                let ghost guards1 = *guards;
                let ghost locked_addr = old_node.slot_vaddr();
                let ghost owner_before_dfs = *owner;

                // SAFETY:
                //  - We checked that we are not unmapping shared kernel page table nodes.
                //  - We must have locked the entire sub-tree since the range is locked.
                let ghost subtree_count = PageTableOwner::<C>(owner0.cur_subtree())@.mappings.len();
                proof {
                    // `replace_child` moves the node's counted token out of the old child's
                    // value (`from_pte_owner_spec`) and changes nothing else, so the removed
                    // subtree is the one the continuation held, with that root value.
                    let child0 = cont0.children[cont0.idx as int]->0;
                    cont0.lemma_pt_inv_children_unroll(cont0.idx as int);
                    assert(old_child_pre_replace == child0.value());
                    assert(old_child_owner.value() == child0.value().from_pte_owner_spec());
                    assert(old_child_owner.children() == child0.children());
                    assert(old_child_owner.level() == child0.level());
                    assert(old_child_owner.value().node() == child0.value().node());
                    assert(child0.value().inv());
                    // The edge invariant does not read the root's `node_permission`, so it
                    // carries over slot by slot.
                    assert(old_child_owner.inv());
                    assert(old_child_owner.value().path == child0.value().path);
                    PageTableOwner::<C>::lemma_pt_inv_root_value(child0, old_child_owner);
                    assert(PageTableOwner(old_child_owner).inv());
                    assert(owner.inv());

                    // The removed subtree was sound before `replace_child`.
                    let f_sound = PageTableOwner::<C>::metaregion_sound_pred(regions0);
                    let g_sound = PageTableOwner::<C>::metaregion_sound_pred(*regions);
                    let f_neq_old = |entry: EntryOwner<C>, path: TreePath<NR_ENTRIES>|
                        entry.meta_slot_paddr_neq(old_child_pre_replace);
                    let old_path = old_child_owner.value().path;
                    assert(child0.subtree_satisfies(old_path, f_sound));
                    assert(old_child_pre_replace.metaregion_sound(regions0));

                    // The root's node part reads only fields `replace_child` preserves,
                    // and its slot still records only its path.
                    let idx = old_node.slot_index;
                    assert(regions.slot_owners[idx].same_permissions(regions0.slot_owners[idx]));
                    assert(regions.ref_count(idx) == regions0.ref_count(idx));
                    assert(old_node.metaregion_sound_node(*regions));
                    assert(regions.slot_owners[frame_to_index(
                        old_child_owner.value().meta_slot_paddr()->0,
                    )].paths_in_pt == set![old_path]);

                    // Each child subtree lies in slots other than the root's, so
                    // `replace_child` preserves its soundness.
                    assert forall|j: int|
                        0 <= j < NR_ENTRIES && #[trigger] old_child_owner.has_child(
                            j,
                        ) implies old_child_owner.child(j).subtree_satisfies(
                        old_path.push_tail(j),
                        g_sound,
                    ) by {
                        let sub = old_child_owner.child(j);
                        let path_j = old_path.push_tail(j);
                        assert(sub == child0.child(j));
                        child0.lemma_subtree_satisfies_unroll_once(old_path, f_sound, j);
                        PageTableOwner(child0).pt_inv_unroll(j);
                        PageTableOwner::<C>::lemma_pt_inv_implies_path_correct(sub, path_j);
                        PageTableOwner::<C>::lemma_neq_old_from_path_disjoint(
                            sub,
                            path_j,
                            old_child_pre_replace,
                            regions0,
                        );
                        OwnerSubtree::lemma_subtree_satisfies_implies_and(
                            sub,
                            path_j,
                            f_neq_old,
                            f_sound,
                            g_sound,
                        );
                    };
                    assert(locking::detached_sound(old_child_owner, *regions));

                    // The removed node lies inside the cursor's range, so every node of
                    // its sub-tree overlaps the range, and the cursor holds its bundle.
                    let barrier = owner.barrier_va;
                    let f_unl = CursorOwner::<'rcu, C>::node_unlocked(guards0, barrier);
                    let f_ov = locking::entry_overlaps::<C>(barrier);
                    let f_held = locking::node_held::<C>(owner.held_bundles);
                    owner0.cur_va_in_subtree_range();
                    owner0.lemma_cur_entry_overlaps_barrier();
                    owner0.lemma_va_plus_page_size_no_overflow(owner0.level);
                    assert(child0 == owner0.cur_subtree());
                    assert(child0.value().parent_level == owner0.level);
                    assert(vaddr_of::<C>(old_path) == owner0.cur_va_range().start);
                    assert(owner0.cur_va_range().end == owner0.cur_va_range().start as int
                        + page_size::<C>(owner0.level));
                    assert(child0.subtree_satisfies(old_path, f_unl));
                    assert(locking::pt_at(PageTableOwner(child0), old_path));
                    locking::lemma_subtree_within_barrier(child0, old_path, barrier);
                    assert forall|e: EntryOwner<C>, q: TreePath<NR_ENTRIES>|
                        e.inv() && #[trigger] f_unl(e, q) && f_ov(e, q) implies f_held(e, q) by {
                        if e.is_node() {
                            e.node().lemma_held_bundle(*guards, owner.held_bundles);
                        }
                    }
                    child0.lemma_subtree_satisfies_implies_and(old_path, f_unl, f_ov, f_held);
                    // The removed sub-tree differs from `child0` only in the root's
                    // `node_permission`, which `node_held` does not read.
                    assert forall|j: int|
                        0 <= j < old_child_owner.children().len()
                            && #[trigger] old_child_owner.has_child(
                            j,
                        ) implies old_child_owner.child(j).subtree_satisfies(
                        old_path.push_tail(j),
                        f_held,
                    ) by {
                        assert(child0.has_child(j));
                        child0.lemma_subtree_satisfies_unroll_once(old_path, f_held, j);
                    }
                    assert(old_child_owner.subtree_satisfies(old_path, f_held));
                }
                // `dfs_mark_stray_and_unlock` drops the guard, which unlocks the node.
                proof_decl! {
                    let tracked root_obl = locked_pt.tracked_redeem(guards);
                }
                proof {
                    // Only the root's guard came and went, so no node below it has one.
                    assert forall|x: usize| #[trigger]
                        guards.guards.contains(x) == guards0.guards.contains(x) by {
                        if x != old_node.slot_vaddr() {
                            if guards0.lock_held(x) {
                                assert(guards1.lock_held(x));
                            } else {
                                assert(guards0.unlocked(x));
                            }
                        }
                    }
                    let f_unl = CursorOwner::<'rcu, C>::node_unlocked(guards0, owner.barrier_va);
                    let f_ng = locking::node_no_guard::<C>(*guards);
                    assert forall|e: EntryOwner<C>, q: TreePath<NR_ENTRIES>|
                        e.inv() && #[trigger] f_unl(e, q) implies f_ng(e, q) by {}
                    let child0 = cont0.children[cont0.idx as int]->0;
                    let old_path = old_child_owner.value().path;
                    assert forall|j: int|
                        0 <= j < NR_ENTRIES && #[trigger] old_child_owner.has_child(
                            j,
                        ) implies old_child_owner.child(j).subtree_satisfies(
                        old_path.push_tail(j),
                        f_ng,
                    ) by {
                        assert(old_child_owner.child(j) == child0.child(j));
                        child0.lemma_subtree_satisfies_unroll_once(old_path, f_unl, j);
                        child0.child(j).lemma_subtree_satisfies_implies(
                            old_path.push_tail(j),
                            f_unl,
                            f_ng,
                        );
                    }
                    assert(locking::children_no_guard(old_child_owner, *guards));
                }
                let num_frames = unsafe {
                    #[verus_spec(with Tracked(&mut old_child_owner), Tracked(&mut owner.held_bundles), Tracked(guards),
                        Tracked(regions), Tracked(root_obl))]
                    locking::dfs_mark_stray_and_unlock(rcu_guard, locked_pt)
                };
                proof {
                    // Only the cursor's bundles changed, and its invariant does not
                    // mention them.
                    assert(owner.inv()) by {
                        reveal(<CursorOwner as Inv>::inv);
                    };
                }

                proof {
                    owner.lemma_inv_continuation(owner.level - 1);
                    assert forall|i: int|
                        #![trigger
                            owner.continuations[i],
                            owner_before_dfs.continuations[i]]
                        owner.level - 1 <= i < C::NR_LEVELS implies {
                        &&& owner.continuations[i].children
                            == owner_before_dfs.continuations[i].children
                        &&& owner.continuations[i].entry_own
                            == owner_before_dfs.continuations[i].entry_own
                    } by {};
                    assert forall|i: int|
                        #![trigger owner.continuations[i]]
                        owner.level - 1 <= i
                            < C::NR_LEVELS implies owner.continuations[i].map_children(
                        CursorOwner::node_unlocked_except(guards1, locked_addr, owner.barrier_va),
                    ) by {
                        reveal(CursorContinuation::map_children);
                    };

                    let f = PageTableOwner::<C>::metaregion_sound_pred(*regions);

                    assert forall|i: int| #![auto] owner.level - 1 <= i < C::NR_LEVELS implies {
                        &&& f(owner.continuations[i].entry_own, owner.continuations[i].path())
                        &&& owner.continuations[i].map_children(f)
                    } by {
                        owner_before_dfs.lemma_cont_entry_metaregion_at(*regions, i);
                        reveal(CursorContinuation::map_children);
                    };
                    assert(owner.path_metaregion_sound(*regions)) by {
                        reveal(CursorOwner::path_metaregion_sound);
                    };

                    // The stray sub-tree's bundles went back to their locks. No node
                    // left in the cursor's tree is in that sub-tree, so the cursor
                    // still holds the bundles it needs.
                    locking::lemma_cursor_nodes_not_under(owner_before_dfs, *regions);
                    let prefix = owner_before_dfs.continuations[owner_before_dfs.level
                        - 1].path().push_tail(owner_before_dfs.index() as int);
                    let f1 = CursorOwner::node_unlocked_except(
                        guards1,
                        locked_addr,
                        owner.barrier_va,
                    );
                    let f2 = locking::not_under_pred::<C>(*regions, prefix);
                    let g = CursorOwner::node_unlocked(*guards, owner.barrier_va);
                    assert(OwnerSubtree::implies(
                        |v: EntryOwner<C>, p: TreePath<NR_ENTRIES>| f1(v, p) && f2(v, p),
                        g,
                    )) by {
                        assert forall|v: EntryOwner<C>, p: TreePath<NR_ENTRIES>|
                            v.inv() && f1(v, p) && f2(v, p) implies #[trigger] g(v, p) by {
                            if v.is_node() {
                                let a = v.node().slot_vaddr();
                                if CursorOwner::<'rcu, C>::overlaps_barrier(
                                    v,
                                    p,
                                    owner.barrier_va,
                                ) {
                                    assert(owner_before_dfs.held_bundles.contains_key(a));
                                    assert(owner.held_bundles.contains_key(a));
                                }
                            }
                        }
                    }
                    assert forall|i: int|
                        #![trigger owner.continuations[i]]
                        owner.level - 1 <= i
                            < C::NR_LEVELS implies owner.continuations[i].map_children(g) by {
                        owner.lemma_inv_continuation(i);
                        let cont = owner.continuations[i];
                        let cont_b = owner_before_dfs.continuations[i];
                        assert(cont.children == cont_b.children);
                        assert(cont.entry_own == cont_b.entry_own);
                        reveal(CursorContinuation::map_children);
                        assert forall|j: int|
                            #![trigger cont.children[j]]
                            0 <= j < cont.children.len()
                                && cont.children[j] is Some implies cont.children[j]->0.subtree_satisfies(
                        cont.path().push_tail(j), g) by {
                            assert(cont_b.children[j] == cont.children[j]);
                            assert(cont_b.children[j]->0.subtree_satisfies(
                                cont.path().push_tail(j),
                                f2,
                            ));
                            cont.lemma_inv_children_unroll(j);
                            cont.children[j]->0.lemma_subtree_satisfies_implies_and(
                                cont.path().push_tail(j),
                                f1,
                                f2,
                                g,
                            );
                        }
                    }
                    // The path nodes keep their bundles too.
                    assert forall|i: int|
                        #![trigger owner.continuations[i]]
                        owner.level - 1 <= i
                            < owner.guard_level implies owner.continuations[i].entry_own.node().held_in(
                    *guards) by {
                        let n0 = owner0.continuations[i].entry_own.node();
                        let n = owner.continuations[i].entry_own.node();
                        reveal(CursorOwner::nodes_locked);
                        assert(owner0.nodes_locked(guards_initial));
                        assert(owner.level == owner0.level && owner.guard_level
                            == owner0.guard_level);
                        assert(owner0.continuations[i].node_locked(guards_initial));
                        assert(n.slot_vaddr() == n0.slot_vaddr());
                        assert(n.meta_value() == n0.meta_value());
                        let a = n.slot_vaddr();
                        assert(guards1.held == guards_initial.held);
                        assert(owner_before_dfs.held_bundles.contains_key(a));
                        assert(owner.held_bundles.contains_key(a));
                    }

                    assert(forall|m: Mapping|
                        owner.view_mappings().contains(m)
                            <==> #[trigger] owner_before_dfs.view_mappings().contains(m)) by {
                        assert forall|m: Mapping|
                            owner.view_mappings().contains(
                                m,
                            ) implies #[trigger] owner_before_dfs.view_mappings().contains(m) by {
                            let i = choose|i: int|
                                owner.level - 1 <= i < C::NR_LEVELS
                                    && #[trigger] owner.continuations[i].view_mappings().contains(
                                    m,
                                );
                            owner_before_dfs.lemma_inv_continuation(i);
                        };
                        assert forall|m: Mapping| #[trigger]
                            owner_before_dfs.view_mappings().contains(
                                m,
                            ) implies owner.view_mappings().contains(m) by {
                            let i = choose|i: int|
                                owner_before_dfs.level - 1 <= i < C::NR_LEVELS
                                    && #[trigger] owner_before_dfs.continuations[i].view_mappings().contains(
                                m);
                            owner.lemma_inv_continuation(i);
                        };
                    };
                }

                proof {
                    // **The held tree, across the bundles going back.** The
                    // detached sub-tree's bundles left `bundles`, and every address
                    // that left is under its path. Nothing still in the
                    // cursor's tree is under that path -- which is what
                    // `lemma_cursor_nodes_not_under` says, of the frames' own
                    // nodes and of everything hanging off them -- so the bundles
                    // over all of it are the ones it had.
                    if owner0.held_tree_wf() {
                        let prefix = owner_before_dfs.continuations[owner_before_dfs.level
                            - 1].path().push_tail(owner_before_dfs.index() as int);
                        let gone = |a: usize| locking::addr_under::<C>(*regions, a, prefix);
                        let f2 = locking::not_under_pred::<C>(*regions, prefix);
                        locking::lemma_cursor_nodes_not_under(owner_before_dfs, *regions);
                        assert forall|i: int| owner.level - 1 <= i < C::NR_LEVELS implies (
                        #[trigger] owner.continuations[i]).map_children(
                            avoids_addrs::<C>(gone),
                        ) by {
                            owner.lemma_inv_continuation(i);
                            reveal(CursorContinuation::map_children);
                            assert forall|j: int|
                                #![trigger owner.continuations[i].children[j]]
                                0 <= j < NR_ENTRIES
                                    && owner.continuations[i].children[j] is Some implies owner.continuations[i].children[j]->0.subtree_satisfies(

                                owner.continuations[i].path().push_tail(j),
                                avoids_addrs::<C>(gone),
                            ) by {
                                owner.continuations[i].lemma_map_children_unroll(f2, j);
                                owner.continuations[i].lemma_inv_children_unroll(j);
                                assert(OwnerSubtree::implies(f2, avoids_addrs::<C>(gone)));
                                owner.continuations[i].children[j]->0.lemma_subtree_satisfies_implies(

                                    owner.continuations[i].path().push_tail(j),
                                    f2,
                                    avoids_addrs::<C>(gone),
                                );
                            }
                        }
                        lemma_off_spine_bundles_agree_release(
                            owner_before_dfs,
                            owner.held_bundles,
                            gone,
                        );
                        assert forall|i: int|
                            owner.level - 1 <= i < C::NR_LEVELS implies bundle_agrees_at(
                            (#[trigger] owner.continuations[i]).entry_own.node().slot_vaddr(),
                            owner_before_dfs.held_bundles,
                            owner.held_bundles,
                        ) by {
                            assert(owner.continuations[i].entry_own
                                == owner_before_dfs.continuations[i].entry_own);
                        }
                        // The bottom frame, carried across the release.
                        let cont_now = owner.continuations[owner.level - 1];
                        assert(bundles_agree_below(
                            cont_now.as_subtree(),
                            owner_before_dfs.held_bundles,
                            owner.held_bundles,
                            owner0.level as nat,
                        )) by {
                            let t = cont_now.as_subtree();
                            assert forall|j: int|
                                #![trigger t.has_child(j)]
                                0 <= j < NR_ENTRIES && t.has_child(j) && t.child(
                                    j,
                                ).value().is_node() implies bundles_agree_below(
                                t.child(j),
                                owner_before_dfs.held_bundles,
                                owner.held_bundles,
                                (owner0.level - 1) as nat,
                            ) by {
                                assert(cont_now.children[j] is Some);
                                assert(t.child(j) == cont_now.children[j]->0);
                            }
                        };
                        lemma_held_nodes_wf_rec_frame(
                            cont_now.as_subtree(),
                            owner_before_dfs.held_bundles,
                            owner.held_bundles,
                            owner0.level as nat,
                        );
                        // Compose the rewrite with the release, frame by frame.
                        assert forall|i: int, j: int, d: nat|
                            #![trigger bundles_agree_below(
                                owner0.continuations[i].children[j]->0,
                                owner0.held_bundles,
                                owner.held_bundles,
                                d,
                            )]
                            owner.level - 1 <= i < C::NR_LEVELS && 0 <= j < NR_ENTRIES
                                && owner.continuations[i].children[j] is Some
                                && owner.continuations[i].children[j]->0.value().is_node() implies bundles_agree_below(

                            owner0.continuations[i].children[j]->0,
                            owner0.held_bundles,
                            owner.held_bundles,
                            d,
                        ) by {
                            assert(owner0.continuations[i].children[j]
                                == owner.continuations[i].children[j]);
                            lemma_bundles_agree_below_trans(
                                owner.continuations[i].children[j]->0,
                                owner0.held_bundles,
                                owner_before_dfs.held_bundles,
                                owner.held_bundles,
                                d,
                            );
                        }
                    }
                }

                proof {
                    C::lemma_paging_consts_properties();
                    C::lemma_page_table_config_constant_properties();
                }
                let ghost regions_before_clone = *regions;
                // Origin Rust: pt: (*pt).clone().into(),
                let cloned_pt = pt.clone(Tracked(regions));
                proof {
                    assert(regions.ref_count(pt.index()) <= REF_COUNT_MAX) by {
                        reveal(<MetaRegionOwners as Inv>::inv);
                    };
                    owner.lemma_metaregion_slot_owners_rc_increment(
                        regions_before_clone,
                        *regions,
                        pt.index(),
                    );
                }
                Some(
                    PageTableFrag::StrayPageTable {
                        pt: cloned_pt.into_dyn(),
                        va,
                        len: page_size::<C>(self.0.level),
                        num_frames,
                    },
                )
            },
        };

        assert forall|idx: int|
            #![trigger regions.contains(idx)]
            regions0.contains(idx) implies regions.contains(idx) by {
            reveal(<MetaRegionOwners as Inv>::inv);
        };

        assert(self.0.wf(*owner)) by {
            reveal(<CursorOwner as Inv>::inv);
        };
        assert(owner.nodes_locked(*guards)) by {
            reveal(CursorOwner::nodes_locked);
        };

        proof {
            // Up the reassembly. Both exits reach here with the bottom frame's
            // held tree and the frames above untouched, so the same step
            // finishes either.
            if owner0.held_tree_wf() {
                owner0.lemma_spine_avoids_cur_node();
                assert forall|i: int| owner0.level <= i < C::NR_LEVELS implies {
                    &&& (#[trigger] owner0.continuations[i]).idx < NR_ENTRIES
                    &&& owner0.continuations[i].children.len() == NR_ENTRIES
                    &&& bundle_agrees_at(
                        owner0.continuations[i].entry_own.node().slot_vaddr(),
                        owner0.held_bundles,
                        owner.held_bundles,
                    )
                } by {
                    owner0.lemma_inv_continuation(i);
                };
                lemma_frames_untouched_above_flat(
                    owner0,
                    owner0.held_bundles,
                    owner.held_bundles,
                    owner0.guard_level,
                    owner0.level as nat,
                );
                lemma_restore_to_level_preserves(
                    owner0,
                    *owner,
                    owner0.guard_level,
                    owner0.level as nat,
                );
            }
        }

        result
    }
}

} // verus!
