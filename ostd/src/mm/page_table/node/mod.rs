// SPDX-License-Identifier: MPL-2.0
//! This module defines page table node abstractions and the handle.
//!
//! The page table node is also frequently referred to as a page table in many architectural
//! documentations. It is essentially a page that contains page table entries (PTEs) that map
//! to child page tables nodes or mapped pages.
//!
//! This module leverages the page metadata to manage the page table pages, which makes it
//! easier to provide the following guarantees:
//!
//! The page table node is not freed when it is still in use by:
//!    - a parent page table node,
//!    - or a handle to a page table node,
//!    - or a processor.
//!
//! This is implemented by using a reference counter in the page metadata. If the above
//! conditions are not met, the page table node is ensured to be freed upon dropping the last
//! reference.
//!
//! One can acquire exclusive access to a page table node using merely the physical address of
//! the page table node. This is implemented by a lock in the page metadata. Here the
//! exclusiveness is only ensured for kernel code, and the processor's MMU is able to access the
//! page table node while a lock is held. So the modification to the PTEs should be done after
//! the initialization of the entity that the PTE points to. This is taken care in this module.
//!
mod child;
mod entry;

#[path = "../../../../specs/mm/page_table/node/child.rs"]
mod child_specs;
#[path = "../../../../specs/mm/page_table/node/entry.rs"]
mod entry_specs;

use vstd::{
    atomic::PAtomicU8,
    atomic_ghost::AtomicInvariantPredicate,
    atomic_with_ghost,
    cell::pcell_maybe_uninit,
    prelude::*,
    resource::ghost_var::{GhostVar, GhostVarAuth},
};
use vstd_extra::{
    array_ptr, cast_ptr::*, drop_tracking::DropObligation, ghost_tree::*, ownership::*,
};

use crate::specs::mm::{
    frame::{mapping::*, meta_owners::*, meta_region_owners::MetaRegionOwners},
    page_table::{node::owners::*, permissions::PtBundle},
};

use crate::mm::{frame::meta::mapping::meta_to_frame, page_table::*};

use core::{
    //cell::SyncUnsafeCell,
    marker::PhantomData,
    ops::Deref,
    sync::atomic::{AtomicU8 /* Ordering, */},
};

pub use self::{
    child::{Child, ChildRef},
    entry::Entry,
};

// use super::{PageTableConfig, PageTableEntryTrait, nr_subpage_per_huge};
use crate::{
    mm::{
        FrameAllocOptions, Infallible, /* PagingConstsTrait, PagingLevel, */ VmReader,
        frame::{Frame, FrameRef, meta::AnyFrameMeta},
        paddr_to_vaddr,
        /* page_table::{load_pte, store_pte}, */
    },
    task::atomic_mode::InAtomicMode,
};

use crate::specs::mm::frame::frame_specs::FrameRawPerms;

verus! {

/// The metadata of any kinds of page table pages.
/// Make sure the the generic parameters don't effect the memory layout.
pub struct PageTablePageMeta<C: PageTableConfig> {
    /// The number of valid PTEs. It is mutable if the lock is held.
    pub nr_children: pcell_maybe_uninit::PCell<u16>,
    /// If the page table is detached from its parent.
    ///
    /// A page table can be detached from its parent while still being accessed,
    /// since we use a RCU scheme to recycle page tables. If this flag is set,
    /// it means that the parent is recycling the page table.
    pub stray: pcell_maybe_uninit::PCell<bool>,
    /// The level of the page table page. A page table page cannot be
    /// referenced by page tables of different levels.
    pub level: PagingLevel,
    /// The lock for the page table page.
    pub lock: PageTableLock,
    pub _phantom: PhantomData<C>,
}

/// A smart pointer to a page table node.
///
/// This smart pointer is an owner of a page table node. Thus creating and
/// dropping it will affect the reference count of the page table node. If
/// dropped it as the last reference, the page table node and subsequent
/// children will be freed.
///
/// [`PageTableNode`] is read-only. To modify the page table node, lock and use
/// [`PageTableGuard`].
pub type PageTableNode<C> = Frame<PageTablePageMeta<C>>;

unsafe impl<C: PageTableConfig> AnyFrameMeta for PageTablePageMeta<C> {
    /// Caller invariants the PT-node `on_drop` body relies on:
    /// - Reader well-formedness + `vm_io_owner` matching + read view
    ///   initialized + at least `PAGE_SIZE` bytes remaining for the
    ///   PT-node walk.
    /// - Global region table invariant.
    /// - Embedding ([`child_perms_embedding`]): for every paddr in
    ///   `child_perms.dom()`, the slot and perm match `from_raw` /
    ///   `VerifiedDrop::drop`'s expected shape.
    /// - Walk coverage ([`walk_coverage_from_view`]): for every present
    ///   non-last PTE in the page bytes, `frame_to_index(pte.paddr()) ∈
    ///   child_perms.dom()`.
    /// - Walk uniqueness ([`walk_uniqueness_from_view`]): distinct PTE
    ///   positions with present non-last PTEs have distinct paddrs.
    ///
    /// Coverage and uniqueness retain the memory-safety premises needed by the
    /// trusted destructor body, without storing item permissions in
    /// [`VmIoOwner`](crate::specs::mm::io::VmIoOwner).
    open spec fn on_drop_pre(
        &self,
        reader: crate::mm::VmReader<'_, crate::mm::Infallible>,
        regions: MetaRegionOwners,
        vm_io_owner: crate::specs::mm::io::VmIoOwner,
    ) -> bool {
        &&& reader.inv()
        &&& reader.wf(vm_io_owner)
        &&& reader.remain() >= PAGE_SIZE
        &&& reader.cursor.vaddr % align_of::<C::E>() == 0
        &&& vm_io_owner.inv()
        &&& vm_io_owner.read_view_initialized()
        &&& regions.inv()
        &&& Self::child_perms_embedding(regions, Set::empty())
        &&& self.walk_coverage_from_view(reader, vm_io_owner.read_view_of(), regions.slots.dom())
        &&& self.walk_uniqueness_from_view(reader, vm_io_owner.read_view_of())
    }

    /// Drops the children of a page-table node.
    ///
    /// The permission handoff for recursively destroying page-table entries is
    /// not modeled yet. Keep that trusted boundary local to this destructor;
    /// `VmIoOwner` only supplies the memory view used by `reader`.
    #[verifier::external_body]
    fn on_drop(
        &mut self,
        reader: &mut crate::mm::VmReader<'_, crate::mm::Infallible>,
        Tracked(regions): Tracked<&mut MetaRegionOwners>,
        Tracked(_vm_io_owner): Tracked<&mut crate::specs::mm::io::VmIoOwner>,
    ) {
        let level = self.level;
        let range = if level == C::NR_LEVELS {
            C::TOP_LEVEL_INDEX_RANGE
        } else {
            0..nr_subpage_per_huge::<C>()
        };

        reader.skip_in_place(range.start * size_of::<C::E>());

        for _ in range {
            // Non-atomic read is OK because we have mutable access.
            let pte = reader.read_once::<C::E>().unwrap();
            if pte.is_present() {
                let paddr = pte.paddr();
                // As a fast path, we can ensure that the type of the child frame
                // is `Self` if the PTE points to a child page table. Then we don't
                // need to check the vtable for the drop method.
                if !pte.is_last(level) {
                    // SAFETY: The PTE points to a page table node. The ownership
                    // of the child is transferred to the child then dropped.
                    let frame = unsafe { Frame::<Self>::from_raw(paddr) };
                    frame.drop(Tracked(regions));
                } else {
                    proof_decl! {
                        let tracked item_perm: Option<FrameRawPerms>;
                    }
                    // SAFETY: The PTE points to a mapped item. The ownership
                    // of the item is transferred here then dropped.
                    let _item = unsafe {
                        C::item_from_raw(paddr, level, pte.prop(), Tracked(item_perm))
                    };
                }
            }
        }
    }

    fn is_untyped(&self) -> bool {
        false
    }

    uninterp spec fn vtable_ptr(&self) -> usize;
}

#[verus_verify]
impl<C: PageTableConfig> PageTableNode<C> {
    /// Gets the level of a page table node.
    /// # Verified Properties
    /// ## Preconditions
    /// - The node must have valid typed metadata, using either its own permission or one supplied by the caller.
    /// ## Postconditions
    /// - Returns the level stored in the node's metadata.
    /// ## Safety
    /// - The metadata permission ensures that this function is only called on a valid page table node.
    #[verus_spec(
        with
            Tracked(metadata_perm): Tracked<Option<&MetadataPerm>>,
    )]
    pub(super) fn level(&self) -> PagingLevel
        requires
            metadata_perm matches Some(permission) ==> self.external_meta_wf(*permission),
            metadata_perm is None ==> {
                &&& self.inv()
                &&& typed_meta_wf::<PageTablePageMeta<C>>(self.slot_perm(), self.metadata_perm())
            },
        returns
            typed_meta_value::<PageTablePageMeta<C>>(
                if metadata_perm is Some {
                    *metadata_perm->0
                } else {
                    self.metadata_perm()
                },
            ).level,
    {
        #[verus_spec(with
            Tracked(metadata_perm),
        )]
        let meta = self.meta();
        meta.level
    }

    /// Allocates a new empty page table node.
    #[verus_spec(res =>
        with Tracked(regions): Tracked<&mut MetaRegionOwners>,
             Tracked(guards): Tracked<&Guards>,
                 -> owner: Tracked<OwnerSubtree<C>>,
        requires
            1 <= level < C::NR_LEVELS,
            old(regions).inv(),
        ensures
            final(regions).inv(),
            allocated_empty_node_owner(owner@, level),
            !guards.held.contains_key(owner@.value().node().slot_vaddr()),
            allocated_empty_node_grandchildren_none(owner@),
            res.slot_vaddr() == owner@.value().node().slot_vaddr(),
            res.inv(),
            owner@.value().node_permission is None,
            owner@.value().node().matches_permission(res.frac_metadata_perm()),
            typed_meta_wf::<PageTablePageMeta<C>>(res.slot_perm(), res.metadata_perm()),
            res.tracked_slot_perm@ == final(regions).slots[owner@.value().node().slot_index],
            guards.unlocked(owner@.value().node().slot_vaddr()),
            MetaSlot::claim_unused_slot_region_spec(
                meta_to_frame(owner@.value().node().slot_vaddr()),
                false, *old(regions), *final(regions)),

            old(regions).contains(meta_to_index(owner@.value().node().slot_vaddr())),

            final(regions).slot_owners[owner@.value().node().slot_index].paths_in_pt.is_empty(),
            owner@.value().match_pte(C::E::new_pt(meta_to_frame(owner@.value().node().slot_vaddr())), (level + 1) as PagingLevel),
            final(regions).contains(owner@.value().node().slot_index),
            owner@.value().node().metaregion_sound_node(*final(regions)),
    )]
    #[verifier::external_body]
    pub fn alloc<'rcu>(level: PagingLevel) -> Self {
        let tracked entry_owner = EntryOwner::tracked_new_absent(
            TreePath::new(Seq::empty()),
            level,
        );

        let tracked mut owner = OwnerSubtree::<C>::tracked_new_val(entry_owner, level as nat);
        let meta = PageTablePageMeta::new(level);
        let mut frame = FrameAllocOptions::new();
        frame.zeroed(true);
        let allocated_frame = frame.alloc_frame_with(meta).expect(
            "Failed to allocate a page table node",
        );
        // The allocated frame is zeroed. Make sure zero is absent PTE.
        //debug_assert_eq!(C::E::new_absent().as_usize(), 0);

        proof_with!(|= Tracked(owner));

        allocated_frame
    }/*
    /// Activates the page table assuming it is a root page table.
    ///
    /// Here we ensure not dropping an active page table by making a
    /// processor a page table owner. When activating a page table, the
    /// reference count of the last activated page table is decremented.
    /// And that of the current page table is incremented.
    ///
    /// # Safety
    ///
    /// The caller must ensure that the page table to be activated has
    /// proper mappings for the kernel and has the correct const parameters
    /// matching the current CPU.
    ///
    /// # Panics
    ///
    /// Only top-level page tables can be activated using this function.
    pub(crate) unsafe fn activate(&self) {
        use crate::{
            arch::mm::{activate_page_table, current_page_table_paddr},
            mm::page_prop::CachePolicy,
        };

        assert_eq!(self.level(), C::NR_LEVELS);

        let last_activated_paddr = current_page_table_paddr();
        if last_activated_paddr == self.start_paddr() {
            return;
        }

        // SAFETY: The safety is upheld by the caller.
        unsafe { activate_page_table(self.clone().into_raw(), CachePolicy::Writeback) };

        // Restore and drop the last activated page table.
        // SAFETY: The physical address is valid and points to a forgotten page table node.
        drop(unsafe { Self::from_raw(last_activated_paddr) });
    }

    /// Activates the (root) page table assuming it is the first activation.
    ///
    /// It will not try dropping the last activate page table. It is the same
    /// with [`Self::activate()`] in other senses.
    pub(super) unsafe fn first_activate(&self) {
        use crate::{arch::mm::activate_page_table, mm::page_prop::CachePolicy};

        // SAFETY: The safety is upheld by the caller.
        unsafe { activate_page_table(self.clone().into_raw(), CachePolicy::Writeback) };
    }*/

}

/// A reference to a page table node.
pub type PageTableNodeRef<'a, C> = FrameRef<'a, PageTablePageMeta<C>>;

#[verus_verify]
impl<'a, C: PageTableConfig> PageTableNodeRef<'a, C> {
    pub open spec fn locks_preserved_except<'rcu>(
        addr: usize,
        guards0: Guards,
        guards1: Guards,
    ) -> bool {
        &&& forall|b: Range<Vaddr>| #[trigger]
            OwnerSubtree::implies(
                CursorOwner::<'rcu, C>::node_unlocked(guards0, b),
                CursorOwner::<'rcu, C>::node_unlocked_except(guards1, addr, b),
            )
        &&& forall|i: usize| guards0.lock_held(i) ==> guards1.lock_held(i)
        &&& forall|i: usize| guards0.unlocked(i) && i != addr ==> guards1.unlocked(i)
    }

    /// Locks the page table node.
    ///
    /// An atomic mode guard is required to
    ///  1. prevent deadlocks;
    ///  2. provide a lifetime (`'rcu`) that the nodes are guaranteed to outlive.
    ///
    /// # Verified Properties
    /// ## Preconditions
    /// - `owner` is the owner of this node, and its metadata's lock is well-formed
    ///   for it (as in [`NodeOwner::metaregion_sound_node`]).
    /// - No guard for this node exists.
    /// ## Postconditions
    /// - Returns the lock's bundle, whose payload holds the permissions for the node's
    ///   `nr_children` and `stray` bundles, its PTE array, and the authoritative half
    ///   of its PTE model, which agrees with `owner` ([`NodeOwner::holds`]).
    /// - The returned guard is recorded in `guards`, and the bundle as held.
    /// ## Key Verification Step
    /// The bundle is extracted from the lock's atomic invariant when the
    /// compare-and-exchange succeeds, as in `SpinLock::acquire_lock`.
    #[verus_spec(res =>
        with Tracked(owner): Tracked<&NodeOwner<C>>,
            Tracked(guards): Tracked<&mut Guards>,
            Tracked(metadata_perm): Tracked<&MetadataPerm>
            -> bundle: Tracked<PtBundle>,
        requires
            self@.invariants(*owner),
            self.external_meta_wf(*metadata_perm),
            *metadata_perm == owner.metadata,
            self@.tracked_metadata_perm@ matches Some(p) ==> self.inv() && owner.matches_permission(p),
            owner.meta_value().lock_wf(),
            owner.pte_view.id() == owner.meta_value().lock.constant().consts.pte_model_id,
            owner.slot_view.id() == owner.meta_value().lock.constant().consts.slot_model_id,
            lock_key_wf(owner.meta_value(), owner.slot_index),
            old(guards).unlocked(owner.slot_vaddr()),
            // This thread does not hold the lock already.
            !old(guards).held.contains_key(owner.slot_vaddr()),
        ensures
            final(guards).lock_held(owner.slot_vaddr()),
            final(guards).held == old(guards).held.insert(owner.slot_vaddr(), bundle@.lock_const()),
            Self::locks_preserved_except(owner.slot_vaddr(), *old(guards), *final(guards)),
            res.inner == self,
            owner.relate_guard(res),
            bundle@.lock_const() == owner.meta_value().lock.constant(),
            bundle@.inv_bundle(),
            bundle@.key() == owner.paddr(),
            owner.holds(bundle@),
            owner.count_consistent(bundle@),
    )]
    #[verifier::exec_allows_no_decreases_clause]
    pub fn lock<'rcu>(self, _guard: &'rcu dyn InAtomicMode) -> PageTableGuard<'rcu, C> where
        'a: 'rcu,
     {
        #[verus_spec(with
            Tracked(Some(metadata_perm)),
        )]
        let meta = self.meta();

        proof_decl!{
            let tracked mut payload: Option<PtBundle> = None;
        }
        loop
            invariant_except_break
                payload is None,
            invariant
                meta == owner.meta_value(),
                meta.lock_wf(),
            ensures
                payload is Some,
                PtLockPred::atomic_inv(meta.lock.constant(), 0, payload),
        {
            let res =
                atomic_with_ghost! {
                meta.lock => compare_exchange(0, 1);
                returning res;
                ghost g => {
                    if res is Ok {
                        payload = Some(g.tracked_take());
                    }
                }
            };
            if res.is_ok() {
                break;
            }
            core::hint::spin_loop();
        }

        let guard = PageTableGuard::<'rcu, C> { inner: self };

        proof_decl!{
            let tracked payload = payload.tracked_unwrap();
        }
        proof {
            reveal(lock_key_wf);
            owner.tracked_lemma_holds(&payload);
            guards.guards = guards.guards.insert(owner.slot_vaddr());
            guards.held = guards.held.insert(owner.slot_vaddr(), payload.lock_const());
        }
        proof_with!{ |= Tracked(payload) }
        guard
    }

    /// Creates a new [`PageTableGuard`] without checking if the page table lock is held.
    ///
    /// # Safety
    ///
    /// This function must be called if this task logically holds the lock.
    ///
    /// Calling this function when a guard is already created is undefined behavior
    /// unless that guard was already forgotten.
    #[verus_spec(res =>
        with Tracked(guards): Tracked<&mut Guards>,
        requires
            self@.ptr_inv(),
            self@.tracked_metadata_perm@ is Some ==> self.inv(),
            old(guards).unlocked(self.slot_vaddr()),
        ensures
            final(guards).lock_held(self.slot_vaddr()),
            final(guards).held == old(guards).held,
            Self::locks_preserved_except(self.slot_vaddr(), *old(guards), *final(guards)),
            res.inner == self,
    )]
    pub unsafe fn make_guard_unchecked<'rcu>(
        self,
        _guard: &'rcu dyn InAtomicMode,
    ) -> PageTableGuard<'rcu, C> where 'a: 'rcu {
        let guard = PageTableGuard { inner: self };

        proof {
            guards.guards = guards.guards.insert(guard.inner.slot_vaddr());
        }

        guard
    }
}

/// A guard that holds the lock of a page table node.
pub struct PageTableGuard<'rcu, C: PageTableConfig> {
    pub inner: PageTableNodeRef<'rcu, C>,
}

impl<'rcu, C: PageTableConfig> PageTableGuard<'rcu, C> {
    /// Borrows an entry in the node at a given index.
    ///
    /// # Panics
    ///
    /// Panics if the index is not within the bound of
    /// [`nr_subpage_per_huge<C>`].
    #[verus_spec(res =>
        with Tracked(owner): Tracked<&NodeOwner<C>>,
             Tracked(child_owner): Tracked<&EntryOwner<C>>,
             Tracked(regions): Tracked<&MetaRegionOwners>,
             Tracked(perm): Tracked<&array_ptr::PointsTo<usize, NR_ENTRIES>>,
        requires
            owner.inv(),
            owner.is_pte_perm(*perm),
            child_owner.inv(),
            owner.relate_guard(*old(self)),
            child_owner.match_pte(
                owner.ptes()[idx as int],
                child_owner.parent_level,
            ),
            regions.inv(),
            regions.contains(owner.slot_index),
            // Panic condition
            idx < NR_ENTRIES,
        ensures
            res.wf(*child_owner),
            res.idx == idx,
            *res.node == *old(self),
            *final(self) == *final(res.node),
            owner.relate_guard(*res.node),
    )]
    pub fn entry<'a>(&'a mut self, idx: usize) -> Entry<'a, 'rcu, C> {
        proof {
            C::lemma_paging_consts_properties();
        }
        assert!(idx < nr_subpage_per_huge::<C>());
        // SAFETY: The index is within the bound. `Entry::new_at` returns an
        // entry whose node is the guard value we were handed.
        unsafe {
            #[verus_spec(with Tracked(child_owner), Tracked(owner), Tracked(regions), Tracked(perm))]
            Entry::new_at(self, idx)
        }
    }

    /// Gets the number of valid PTEs in a page table node.
    /// # Verified Properties
    /// ## Preconditions
    /// - The node must be well-formed.
    /// ## Postconditions
    /// - Returns the number of valid PTEs in the node.
    /// ## Safety
    /// - We require the caller to provide a permission token to ensure that this function is only called on a valid page table node.
    #[verus_spec(nr =>
        with Tracked(owner) : Tracked<&NodeOwner<C>>,
             Tracked(bundle) : Tracked<&PtBundle>,
             Tracked(metadata_perm): Tracked<&MetadataPerm>,
        requires
            owner.holds(*bundle),
            self.inner@.invariants(*owner),
            self.inner.external_meta_wf(*metadata_perm),
            *metadata_perm == owner.metadata,
        returns
            bundle.value().meta.nr_children.value(),
    )]
    pub fn nr_children(&self) -> u16 {
        #[verus_spec(with
            Tracked(Some(metadata_perm)),
        )]
        let meta = self.meta();

        *meta.nr_children.borrow(Tracked(&bundle.tracked_borrow_value().meta.nr_children))
    }

    /// Returns if the page table node is detached from its parent.
    #[verus_spec(res =>
        with
            Tracked(metadata_perms): Tracked<&'a MetadataPerm>,
            Ghost(stray_id): Ghost<vstd::cell::CellId>,
        requires
            old(self).inner.external_meta_wf(*metadata_perms),
            typed_meta_value::<PageTablePageMeta<C>>(
                *metadata_perms,
            ).stray.id()
                == stray_id,
        ensures
            res.id() == stray_id,
            *final(self) == *old(self),
    )]
    pub(super) fn stray_mut<'a>(&'a mut self) -> &'a pcell_maybe_uninit::PCell<bool> {
        // SAFETY: The lock is held so we have an exclusive access.
        #[verus_spec(with
            Tracked(Some(metadata_perms)),
        )]
        let meta = self.meta();
        &meta.stray
    }

    /// Reads a non-owning PTE at the given index.
    ///
    /// A non-owning PTE means that it does not account for a reference count
    /// of the a page if the PTE points to a page. The original PTE still owns
    /// the child page.
    ///
    /// # Safety
    ///
    /// The caller must ensure that the index is within the bound.
    #[verus_spec(
        with Tracked(owner): Tracked<&NodeOwner<C>>,
             Tracked(regions): Tracked<&MetaRegionOwners>,
             Tracked(perm): Tracked<&array_ptr::PointsTo<usize, NR_ENTRIES>>,
        requires
            self.inner@.invariants(*owner),
            owner.is_pte_perm(*perm),
            regions.inv(),
            regions.contains(owner.slot_index),
            idx < NR_ENTRIES,
        returns
            owner.ptes()[idx as int],
    )]
    pub unsafe fn read_pte(&self, idx: usize) -> C::E {
        // debug_assert!(idx < nr_subpage_per_huge::<C>());
        let ptr = vstd_extra::array_ptr::ArrayPtr::<C::E, NR_ENTRIES>::from_addr(
            paddr_to_vaddr(self.start_paddr()),
        );

        // SAFETY:
        // - The page table node is alive. The index is inside the bound, so the page table entry is valid.
        // - All page table entries are aligned and accessed with atomic operations only.
        unsafe {
            #[verus_spec(with Tracked(perm))]
            load_pte(ptr.add(idx), Ordering::Relaxed)
        }
    }

    /// Writes a page table entry at a given index.
    ///
    /// This operation will leak the old child if the old PTE is present.
    ///
    /// # Safety
    ///
    /// The caller must ensure that:
    ///  1. The index must be within the bound;
    ///  2. The PTE must represent a valid [`Child`] whose level is compatible
    ///     with the page table node.
    ///  3. The page table node will have the ownership of the [`Child`]
    ///     after this method.
    #[verus_spec(
        with Tracked(owner): Tracked<&mut NodeOwner<C>>,
             Tracked(regions): Tracked<&MetaRegionOwners>,
             Tracked(bundle): Tracked<&mut PtBundle>,
             Tracked(ticket): Tracked<
                 Option<crate::specs::mm::page_table::permissions::PtParentage>,
             >,
        requires
            old(self).inner@.invariants(*old(owner)),
            old(owner).holds(*old(bundle)),
            regions.inv(),
            regions.contains(old(owner).slot_index),
            idx < NR_ENTRIES,
            // Either this closes a rewiring of slot `idx` -- its old ticket
            // already taken out, its new one handed in here together with the
            // PTE that must agree with it -- or the PTE keeps pointing where
            // it did and the slot's ticket stays put.
            ticket matches Some(t) ==> {
                // Needed to read `child_key` out of the PTE just written: it
                // is the lock constant that says how a raw PTE names its
                // child. Only a write that touches an edge needs it.
                &&& old(owner).meta_value().lock_wf()
                &&& crate::specs::mm::page_table::permissions::tickets_wf_except(*old(bundle), idx as int)
                &&& old(bundle).value().slot_auth@[idx as int].node is Some
                &&& pte.is_present()
                &&& !pte.is_last(old(owner).level())
                &&& old(owner).level() > 1
                &&& t.paddr() == pte.paddr()
                &&& t.auth() == old(bundle).value().parentage_auth
                &&& t.level() == old(bundle).level() + 1
            },
            ticket is None ==> {
                &&& crate::specs::mm::page_table::permissions::tickets_match(*old(bundle))
                &&& crate::specs::mm::page_table::permissions::tickets_complete(*old(bundle))
                &&& old(bundle).has_edge(idx as int) ==> {
                    &&& old(owner).meta_value().lock_wf()
                    &&& pte.is_present()
                    &&& !pte.is_last(old(owner).level())
                    &&& Some(pte.paddr()) == old(bundle).edge(idx as int)
                }
            },
        ensures
            // ...so the bundle is assembled again.
            crate::specs::mm::page_table::permissions::tickets_match(*final(bundle)),
            crate::specs::mm::page_table::permissions::tickets_complete(*final(bundle)),
            final(owner).inv(),
            final(owner).level() == old(owner).level(),
            final(owner).holds(*final(bundle)),
            final(bundle).value().meta == old(bundle).value().meta,
            final(bundle).lock_const() == old(bundle).lock_const(),
            // Writing a PTE moves only this slot's ticket.
            final(bundle).tickets() == if ticket is Some {
                old(bundle).tickets().insert(idx as int, ticket->Some_0)
            } else {
                old(bundle).tickets()
            },
            final(bundle).level() == old(bundle).level(),
            // Which authority answers for this node's children is fixed when
            // the node is created; a PTE write never re-parents the node.
            final(bundle).auth() == old(bundle).auth(),
            final(bundle).value().slot_auth == old(bundle).value().slot_auth,
            final(owner).pte_view.id() == old(owner).pte_view.id(),
            final(owner).slot_view == old(owner).slot_view,
            final(owner).metadata == old(owner).metadata,
            final(owner).metadata_id == old(owner).metadata_id,
            final(owner).slot_index == old(owner).slot_index,
            final(owner).tree_level == old(owner).tree_level,
            final(owner).ptes() == old(owner).ptes().update(
                idx as int,
                pte,
            ),
            *final(self) == *old(self),
    )]
    pub unsafe fn write_pte(&mut self, idx: usize, pte: C::E) {
        // debug_assert!(idx < nr_subpage_per_huge::<C>());
        #[verusfmt::skip]
        let ptr = vstd_extra::array_ptr::ArrayPtr::<C::E, NR_ENTRIES>::from_addr(
            paddr_to_vaddr(self.start_paddr())
        );

        // SAFETY:
        // - The page table node is alive. The index is inside the bound, so the page table entry is valid.
        // - All page table entries are aligned and accessed with atomic operations only.
        unsafe {
            #[verus_spec(with Tracked(bundle.tracked_borrow_mut_ptes()))]
            store_pte(ptr.add(idx), pte, Ordering::Release)
        }
        proof {
            reveal(PageTablePageMeta::lock_consts_wf);
            assert(bundle.value().ptes.wf());
            lemma_decode_update::<C::E>(old(owner).pte_view@, idx as int, pte);
            owner.tracked_sync_pte_model(bundle);
            let ghost before_install = *bundle;
            // Slot `idx` was left ticket-free for exactly this moment: its
            // `child_key` now reads out the new PTE's target, so installing
            // the ticket here is what restores `tickets_match`.
            if ticket is Some || old(bundle).has_edge(idx as int) {
                C::E::lemma_page_table_entry_properties();
                lemma_raw_decode::<C::E>(pte);
                assert(before_install.value().pte_auth@[idx as int] == pte.as_usize_spec());
                assert(before_install.value().pt_level == old(owner).level());
                assert(before_install.value().child_of == raw_child_of_fn::<C::E>());
                assert(before_install.value().child_key(idx as int) == Some(pte.paddr()));
            }
            bundle.tracked_put_ticket(idx as int, ticket);
            assert(bundle.auth() == old(bundle).auth());
            assert(crate::specs::mm::page_table::permissions::tickets_complete(*bundle)) by {
                assert forall|i: int| #[trigger] bundle.tickets().contains_key(i) implies 0 <= i
                    < NR_ENTRIES && bundle.value().slot_auth@[i].node is Some by {
                    if i != idx {
                        assert(old(bundle).tickets().contains_key(i));
                    }
                }
                assert forall|i: int|
                    0 <= i < NR_ENTRIES && (
                    #[trigger] bundle.value().slot_auth@[i]).node is Some implies bundle.tickets().contains_key(
                i) by {
                    if i != idx {
                        assert(old(bundle).value().slot_auth@[i].node is Some);
                    }
                }
            }
            assert(crate::specs::mm::page_table::permissions::tickets_match(*bundle)) by {
                assert forall|i: int|
                    #![trigger bundle.tickets().contains_key(i)]
                    bundle.has_edge(i) implies {
                    &&& 0 <= i < NR_ENTRIES
                    &&& bundle.value().child_key(i) == bundle.edge(i)
                    &&& bundle.tickets()[i].level() == bundle.level() + 1
                } by {
                    if i != idx {
                        assert(old(bundle).tickets().contains_key(i));
                        assert(before_install.value().child_key(i) == old(bundle).value().child_key(
                            i,
                        ));
                    }
                }
            }
            assert(crate::specs::mm::page_table::permissions::tickets_from(*bundle)) by {
                assert forall|i: int|
                    0 <= i < NR_ENTRIES && #[trigger] bundle.has_edge(
                        i,
                    ) implies bundle.tickets()[i].auth() == bundle.auth() by {
                    if i != idx {
                        assert(old(bundle).has_edge(i));
                    }
                }
            }
        }
    }

    /// Unlocks the page table node, returning its lock bundle to the lock.
    ///
    /// This is the body of the original `Drop` implementation of
    /// `PageTableGuard` (commented out below), as an explicit method, since
    /// Verus does not verify `Drop`.
    ///
    /// # Verified Properties
    /// ## Preconditions
    /// - `bundle` is this node's lock bundle and agrees with `owner`
    ///   ([`NodeOwner::holds`]), and `nr_children` counts the present PTEs
    ///   ([`NodeOwner::count_consistent`]), as the lock's invariant requires.
    /// - The guard has been redeemed from the [`Guards`] ledger: `obl` is its
    ///   drop obligation (see [`TrackDrop::tracked_redeem`]). A caller holding a
    ///   guard recorded in the ledger redeems it first.
    /// ## Postconditions
    /// - The bundle has moved back into the lock, and is no longer recorded as
    ///   held in `guards`.
    /// ## Key Verification Step
    /// The lock cannot already hold a bundle, since it would have the same lock
    /// identity as `bundle` ([`PtBundle::lemma_distinct`]).
    ///
    /// [`PtBundle::lemma_distinct`]: crate::specs::mm::page_table::permissions::PtBundle::lemma_distinct
    #[verus_spec(
        with Tracked(owner): Tracked<&NodeOwner<C>>,
             Tracked(bundle): Tracked<PtBundle>,
             Tracked(guards): Tracked<&mut Guards>,
             Tracked(obl): Tracked<DropObligation<usize>>,
             Tracked(metadata_perm): Tracked<&MetadataPerm>,
        requires
            owner.relate_guard(self),
            owner.inv(),
            self.inner.external_meta_wf(*metadata_perm),
            *metadata_perm == owner.metadata,
            owner.meta_value().lock_wf(),
            lock_key_wf(owner.meta_value(), owner.slot_index),
            owner.holds(bundle),
            owner.count_consistent(bundle),
            // The bundle must be fully reassembled before it goes back in
            // the lock: whoever rewired a slot owes its ticket back.
            crate::specs::mm::page_table::permissions::tickets_match(bundle),
            crate::specs::mm::page_table::permissions::tickets_complete(bundle),
            obl.value() == owner.slot_vaddr(),
        ensures
            final(guards).guards == old(guards).guards,
            final(guards).held == old(guards).held.remove(owner.slot_vaddr()),
    )]
    pub fn unlock(self) {
        #[verus_spec(with
            Tracked(Some(metadata_perm)),
        )]
        let meta = self.meta();

        proof_decl! {
            let tracked mut bundle = bundle;
        }
        proof {
            owner.lemma_holds_inv_bundle(bundle);
            guards.held = guards.held.remove(owner.slot_vaddr());
        }
        atomic_with_ghost! {
            meta.lock => store(0);
            ghost g => {
                // The lock cannot already hold a bundle: it would have the same
                // identity as ours.
                if g is Some {
                    let tracked other = g.tracked_take();
                    bundle.lemma_distinct(&other);
                }
                g = Some(bundle);
            }
        }
    }

    /// Gets the mutable reference to the number of valid PTEs in the node.
    #[verus_spec(res =>
        with
            Tracked(metadata_perms): Tracked<&'a MetadataPerm>,
            Ghost(nr_children_id): Ghost<vstd::cell::CellId>,
        requires
            old(self).inner.external_meta_wf(*metadata_perms),
            typed_meta_value::<PageTablePageMeta<C>>(
                *metadata_perms).nr_children.id()
                == nr_children_id,
        ensures
            res.id() == nr_children_id,
            *final(self) == *old(self),
    )]
    fn nr_children_mut<'a>(&'a mut self) -> &'a pcell_maybe_uninit::PCell<u16> {
        // SAFETY: The lock is held so we have an exclusive access.
        #[verus_spec(with
            Tracked(Some(metadata_perms)),
        )]
        let meta = self.meta();
        &meta.nr_children
    }
}

impl<'rcu, C: PageTableConfig> Deref for PageTableGuard<'rcu, C> {
    type Target = PageTableNodeRef<'rcu, C>;

    #[verus_spec(ensures returns self.inner)]
    fn deref(&self) -> &Self::Target {
        &self.inner
    }
}

/*impl<C: PageTableConfig> Drop for PageTableGuard<'_, C> {
    fn drop(&mut self) {
        self.inner.meta().lock.store(0, Ordering::Release);
    }
}*/

#[verus_verify]
impl<C: PageTableConfig> PageTablePageMeta<C> {
    /// Creates the metadata of a new, empty page table node.
    ///
    /// The lock starts free, holding the node's [`PtBundle`]: the permissions
    /// for `nr_children` and `stray`, the permission for the PTE array of the
    /// (zeroed) frame, `ptes`, and the authoritative half of the PTE model. The
    /// other half, recording that all PTEs are absent, is returned for the
    /// node's owner. The ghost `paddr`, the address of the frame the metadata
    /// will describe, is the lock's key.
    #[verus_spec(res =>
        with
            Ghost(paddr): Ghost<Paddr>,
            Ghost(parentage_auth): Ghost<vstd::resource::Loc>,
            Tracked(ptes): Tracked<array_ptr::PointsTo<usize, NR_ENTRIES>>,
            -> views: Tracked<(GhostVar<PteRaws>, GhostVar<SlotSnapshots>)>,
        requires
            1 <= level <= NR_LEVELS,
            // The node's frame, zeroed: every PTE is absent.
            ptes.wf(),
            ptes.is_init_all(),
            ptes.value() == pte_raws(Seq::new(NR_ENTRIES as nat, |_i: int| C::E::new_absent_spec())),
            ptes.addr() == paddr_to_vaddr(paddr),
        ensures
            res.lock_wf(),
            res.level == level,
            res.lock.constant().key == paddr,
            views@.0.id() == res.lock.constant().consts.pte_model_id,
            views@.0@ == pte_raws(Seq::new(NR_ENTRIES as nat, |_i: int| C::E::new_absent_spec())),
            views@.1.id() == res.lock.constant().consts.slot_model_id,
            views@.1@ == Seq::new(NR_ENTRIES as nat, |_i: int| SlotSnapshot { node: None, frame: None }),
    )]
    pub fn new(level: PagingLevel) -> Self {
        let (nr_children, Tracked(nr_children_perm)) = pcell_maybe_uninit::PCell::new(0);
        let (stray, Tracked(stray_perm)) = pcell_maybe_uninit::PCell::new(false);
        let ghost absent = Seq::new(NR_ENTRIES as nat, |_i: int| C::E::new_absent_spec());
        let tracked (pte_auth, pte_view) = GhostVarAuth::<PteRaws>::new(pte_raws(absent));
        let tracked (slot_auth, slot_view) = GhostVarAuth::<SlotSnapshots>::new(
            Seq::new(NR_ENTRIES as nat, |_i: int| SlotSnapshot { node: None, frame: None }),
        );
        proof {
            C::E::lemma_page_table_entry_properties();
            lemma_count_present_upto_all_absent::<C::E>(absent, NR_ENTRIES as int);
            lemma_count_where_pte_raws::<C::E>(absent, NR_ENTRIES as int);
        }
        let tracked payload = PtLockPayload {
            paddr,
            pt_level: level,
            is_present: |r: usize| raw_is_present::<C::E>(r),
            child_of: raw_child_of_fn::<C::E>(),
            meta: PageMetaOwner { nr_children: nr_children_perm, stray: stray_perm },
            // A freshly allocated node is attached by its caller, not stray.
            stray: false,
            pte_auth,
            slot_auth,
            node_tokens: Map::tracked_empty(),
            parentage_auth,
            frame_perms: Map::tracked_empty(),
            ptes,
        };
        let tracked bundle = PtBundle::tracked_new(payload);
        let ghost k = bundle.lock_const();
        let res = Self {
            lock: PageTableLock::new(Ghost(k), 0, Tracked(Some(bundle))),
            nr_children,
            stray,
            level,
            _phantom: PhantomData,
        };
        proof {
            reveal(PageTablePageMeta::lock_consts_wf);
        }
        proof_with!{ |= Tracked((pte_view, slot_view)) }
        res
    }

    /// The PTE value that `read_once::<C::E>` would produce at cursor `c`
    /// against the given memory view. Linked to `read_once` via
    /// `pod_bytes(v) == read_view.read_bytes(...)` (strengthened ensures)
    /// and the checked byte-decoding model.
    pub open spec fn walk_pte_at_view(view: crate::specs::mm::virt_mem::MemView, c: usize) -> C::E {
        ostd_pod::decode_pod::<C::E>(view.read_bytes(c, size_of::<C::E>()))
    }

    /// Single-cursor projection of [`walk_coverage_from_view`]. Extracting
    /// the forall body to a named predicate lets the body invoke
    /// [`lemma_coverage_at`] for one specific `c` instead of relying on
    /// auto-trigger matching across the loop invariant's `forall|c|`.
    pub open spec fn walk_coverage_at(
        self,
        view: crate::specs::mm::virt_mem::MemView,
        dom: Set<int>,
        c: usize,
    ) -> bool {
        let pte = Self::walk_pte_at_view(view, c);
        pte.is_present() && !pte.is_last(self.level) ==> dom.contains(frame_to_index(pte.paddr()))
    }

    /// Instantiate [`walk_coverage_from_view`]'s forall at one cursor.
    pub proof fn lemma_coverage_at(
        self,
        reader: crate::mm::VmReader<'_, crate::mm::Infallible>,
        view: crate::specs::mm::virt_mem::MemView,
        dom: Set<int>,
        c: usize,
    )
        requires
            self.walk_coverage_from_view(reader, view, dom),
            reader.cursor.vaddr <= c,
            c + size_of::<C::E>() <= reader.cursor.vaddr + reader.remain(),
            (c - reader.cursor.vaddr) % size_of::<C::E>() as int == 0,
        ensures
            self.walk_coverage_at(view, dom, c),
    {
    }

    /// Caller-side dom-membership obligation: every present non-last PTE
    /// position in the walk (over `view`) has its child-frame index in
    /// `dom`. Phrased over a frozen `(view, dom)` pair so the body can
    /// carry it as a loop invariant against an entry-state snapshot
    /// while `vm_io_owner` advances per iteration.
    pub open spec fn walk_coverage_from_view(
        self,
        reader: crate::mm::VmReader<'_, crate::mm::Infallible>,
        view: crate::specs::mm::virt_mem::MemView,
        dom: Set<int>,
    ) -> bool {
        forall|c: usize|
            #![trigger Self::walk_pte_at_view(view, c)]
            reader.cursor.vaddr <= c && c + size_of::<C::E>() <= reader.cursor.vaddr
                + reader.remain() && (c - reader.cursor.vaddr) % size_of::<C::E>() as int == 0 ==> {
                let pte = Self::walk_pte_at_view(view, c);
                pte.is_present() && !pte.is_last(self.level) ==> dom.contains(
                    frame_to_index(pte.paddr()),
                )
            }
    }

    /// Caller-side uniqueness obligation: distinct cursor positions with
    /// present non-last PTEs (in `view`) map to distinct paddrs.
    pub open spec fn walk_uniqueness_from_view(
        self,
        reader: crate::mm::VmReader<'_, crate::mm::Infallible>,
        view: crate::specs::mm::virt_mem::MemView,
    ) -> bool {
        forall|c1: usize, c2: usize|
            #![trigger Self::walk_pte_at_view(view, c1), Self::walk_pte_at_view(view, c2)]
            reader.cursor.vaddr <= c1 && c1 + size_of::<C::E>() <= reader.cursor.vaddr
                + reader.remain() && (c1 - reader.cursor.vaddr) % size_of::<C::E>() as int == 0
                && reader.cursor.vaddr <= c2 && c2 + size_of::<C::E>() <= reader.cursor.vaddr
                + reader.remain() && (c2 - reader.cursor.vaddr) % size_of::<C::E>() as int == 0
                && c1 != c2 ==> {
                let pte1 = Self::walk_pte_at_view(view, c1);
                let pte2 = Self::walk_pte_at_view(view, c2);
                pte1.is_present() && !pte1.is_last(self.level) && pte2.is_present()
                    && !pte2.is_last(self.level) ==> pte1.paddr() != pte2.paddr()
            }
    }

    /// Caller-side shape obligation: every paddr in `child_perms.dom()`
    /// has a slot perm matching the shape `from_raw` + `VerifiedDrop::drop`
    /// expect (init, alignment, refcount within bounds, last-reference
    /// shape when refcount == 1).
    pub open spec fn child_perms_embedding(regions: MetaRegionOwners, excluded: Set<int>) -> bool {
        forall|paddr: Paddr|
            #![trigger regions.slot_owner(paddr)]
            regions.slots.dom().contains(frame_to_index(paddr)) && !excluded.contains(
                frame_to_index(paddr),
            ) ==> {
                let idx = frame_to_index(paddr);
                let so = regions.slot_owners[idx];
                &&& <Frame<Self>>::from_raw_requires(regions, paddr)
                &&& 0 < so.ref_count() <= REF_COUNT_MAX
                &&& so.storage_perm().is_init()
                &&& so.ref_count() == 1 ==> {
                    &&& so.in_list_perm.value() == 0
                    &&& so.paths_in_pt.is_empty()
                }
            }
    }
}

} // verus!
