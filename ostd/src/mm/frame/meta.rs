// SPDX-License-Identifier: MPL-2.0
//! Metadata management of frames.
//!
//! You can picture a globally shared, static, gigantic array of metadata
//! initialized for each frame.
//! Each entry in this array holds the metadata for a single frame.
//! There would be a dedicated small
//! "heap" space in each slot for dynamic metadata. You can store anything as
//! the metadata of a frame as long as it's [`Sync`].
//!
//! # Implementation
//!
//! The slots are placed in the metadata pages mapped to a certain virtual
//! address in the kernel space. So finding the metadata of a frame often
//! comes with no costs since the translation is a simple arithmetic operation.
use vstd::prelude::*;
use vstd_extra::substructural::{cell::CellBorrow, struct_field::StructToField};
use vstd_extra::typing::tagged::{MaxSize, TaggedArray};

verus! {

pub(crate) mod mapping {
    //! The metadata of each physical page is linear mapped to fixed virtual addresses
    //! in [`FRAME_METADATA_RANGE`].
    use vstd::prelude::*;
    use crate::specs::arch::*;
    use core::mem::size_of;
    use super::MetaSlot;
    use crate::mm::{kspace::FRAME_METADATA_RANGE, Paddr, PagingConstsTrait, Vaddr};
    use super::META_SLOT_SIZE;

    pub open spec fn frame_to_meta_spec(paddr: Paddr) -> Vaddr {
        (FRAME_METADATA_RANGE.start + (paddr / PAGE_SIZE) * META_SLOT_SIZE) as usize
    }

    pub open spec fn meta_to_frame_spec(vaddr: Vaddr) -> Paddr {
        ((vaddr - FRAME_METADATA_RANGE.start) / META_SLOT_SIZE as int * PAGE_SIZE) as usize
    }

    /// Converts a physical address of a base frame to the virtual address of the metadata slot.
    #[verifier::when_used_as_spec(frame_to_meta_spec)]
    pub const fn frame_to_meta(paddr: Paddr) -> (res: Vaddr)
        requires
            valid_frame_paddr(paddr),
        ensures
            res % META_SLOT_SIZE == 0,
        returns
            frame_to_meta(paddr),
        no_unwind
    {
        proof {
            MetaSlot::lemma_layout();
        }
        let base = FRAME_METADATA_RANGE.start;
        let offset = paddr / PAGE_SIZE;
        base + offset * size_of::<MetaSlot>()
    }

    /// Converts a virtual address of the metadata slot to the physical address of the frame.
    #[verifier::when_used_as_spec(meta_to_frame_spec)]
    pub const fn meta_to_frame(vaddr: Vaddr) -> (res: Paddr)
        requires
            FRAME_METADATA_RANGE.start <= vaddr < FRAME_METADATA_RANGE.end,
            vaddr % META_SLOT_SIZE == 0,
        ensures
            res % PAGE_SIZE == 0,
        returns
            meta_to_frame(vaddr),
    {
        proof {
            MetaSlot::lemma_layout();
        }
        let base = FRAME_METADATA_RANGE.start;
        let offset = (vaddr - base) / size_of::<MetaSlot>();
        offset * PAGE_SIZE
    }

}

} // verus!
// `AnyFrameMeta: Any` is part of the trait's declaration, and `#[cfg]` is not
// honoured inside `verus!`, so this import cannot be gated either.
use core::any::Any;
use core::any::TypeId;
use vstd::{
    atomic::{PAtomicU64, PermissionU64},
    cell::pcell_maybe_uninit,
    prelude::*,
    simple_pptr::PPtr,
};
use vstd_extra::{
    ownership::*,
    prelude::*,
    raw_ptr::{ExposedPointsTo, ptr_from_addr, ptr_ref},
    sum::Sum,
};

use crate::specs::{
    arch::*,
    mm::frame::{mapping::frame_to_index, meta_owners::*, meta_region_owners::MetaRegionOwners},
};

use core::{
    alloc::Layout,
    cell::UnsafeCell,
    fmt::Debug,
    marker::PhantomData,
    mem::{ManuallyDrop, MaybeUninit},
    result::Result,
    sync::atomic::{AtomicU64, Ordering},
};

use align_ext::AlignExt;
//use log::info;

use self::mapping::{frame_to_meta, meta_to_frame};
use crate::{
    //    boot::memory_region::MemoryRegionType,
    //    const_assert,
    mm::{
        Infallible,
        Paddr,
        PagingLevel,
        //Segment,
        Vaddr,
        VmReader,
        kspace::FRAME_METADATA_RANGE,
        //        frame::allocator::{self, EarlyAllocatedFrameMeta},
        paddr_to_vaddr,
        //        page_table::boot_pt,
        page_prop::{CachePolicy, PageFlags, PageProperty, PrivilegedPageFlags},
    },
    //    panic::abort,
    //    util::ops::range_difference,
};

verus! {

/* /// The maximum number of bytes of the metadata of a frame.
pub const FRAME_METADATA_MAX_SIZE: usize = META_SLOT_SIZE
    - size_of::<AtomicU64>()
    - size_of::<FrameMetaVtablePtr>()
    - size_of::<AtomicU64>(); */
/// The maximum alignment in bytes of the metadata of a frame.
pub const FRAME_METADATA_MAX_ALIGN: usize = META_SLOT_SIZE;

pub const META_SLOT_SIZE: usize = 64;

#[repr(C)]
pub struct MetaSlot {
    /// The metadata of a frame.
    ///
    /// It is placed at the beginning of a slot because:
    ///  - the implementation can simply cast a `*const MetaSlot`
    ///    to a `*const AnyFrameMeta` for manipulation;
    ///  - if the metadata need special alignment, we can provide
    ///    at most `PAGE_METADATA_ALIGN` bytes of alignment;
    ///  - the subsequent fields can utilize the padding of the
    ///    reference count to save space.
    ///
    /// Don't interpret this field as an array of bytes. It is a
    /// placeholder for the metadata of a frame.
    // storage: UnsafeCell<[u8; FRAME_METADATA_MAX_SIZE]>
    /// # Verification Design
    /// We model the metadata of the slot as a `MetaSlotStorage`, which is
    /// an array of bytes with a ghost tag indicating which type it currently holds
    pub storage: pcell_maybe_uninit::PCell<MetaSlotStorage>,
    /// The reference count of the page.
    ///
    /// Specifically, the reference count has the following meaning:
    ///  - `REF_COUNT_UNUSED`: The page is not in use.
    ///  - `REF_COUNT_UNIQUE`: The page is owned by a [`UniqueFrame`].
    ///  - `0`: The page is being constructed ([`Frame::from_unused`])
    ///    or destructured ([`drop_last_in_place`]).
    ///  - `1..REF_COUNT_MAX`: The page is in use.
    ///  - `REF_COUNT_MAX..REF_COUNT_UNIQUE`: Illegal values to
    ///    prevent the reference count from overflowing. Otherwise,
    ///    overflowing the reference count will cause soundness issue.
    ///
    /// [`Frame::from_unused`]: super::Frame::from_unused
    /// [`UniqueFrame`]: super::unique::UniqueFrame
    /// [`drop_last_in_place`]: Self::drop_last_in_place
    //
    // Other than this field the fields should be `MaybeUninit`.
    // See initialization in `alloc_meta_frames`.
    pub ref_count: PAtomicU64,
    /// The virtual table that indicates the type of the metadata.
    // pub vtable_ptr: UnsafeCell<MaybeUninit<FrameMetaVtablePtr>>,
    /// # Verification Design
    /// A `PPtr` in place of the `UnsafeCell<MaybeUninit<..>>`, like the other
    /// fields; its permission is [`MetadataPerm::vtable_ptr_perm`].
    pub vtable_ptr: PPtr<FrameMetaVtablePtr>,
    /// This is only accessed by [`crate::mm::frame::linked_list`].
    /// It stores 0 if the frame is not in any list, otherwise it stores the
    /// ID of the list.
    ///
    /// It is ugly but allows us to tell if a frame is in a specific list by
    /// one relaxed read. Otherwise, if we store it conditionally in `storage`
    /// we would have to ensure that the type is correct before the read, which
    /// costs a synchronization.
    pub in_list: PAtomicU64,
}

pub const REF_COUNT_UNUSED: u64 = u64::MAX;

pub const REF_COUNT_UNIQUE: u64 = u64::MAX - 1;

pub const REF_COUNT_MAX: u64 = i64::MAX as u64;

// type FrameMetaVtablePtr = core::ptr::DynMetadata<dyn AnyFrameMeta>;
/// The vtable of a slot's metadata, as a `dyn AnyFrameMeta`.
///
/// # Verification Design
/// Upstream this is a type alias for the `DynMetadata`. Here it is an opaque
/// newtype around one, identical in layout. Verus rejects a datatype that
/// reaches `dyn AnyFrameMeta` while the trait reaches the datatype back -- and
/// it does, since `AnyFrameMeta::on_drop` takes [`MetaRegionOwners`], which
/// holds [`MetadataPerm`], which holds a permission for this type. Opaque, the
/// type hides the `dyn` from that check. Specifications only ever compare
/// vtables for equality, which needs no fields.
#[verifier::external_body]
#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct FrameMetaVtablePtr(core::ptr::DynMetadata<dyn AnyFrameMeta>);

impl FrameMetaVtablePtr {
    /// The concrete type this vtable belongs to.
    ///
    /// Set by [`vtable_ptr_of`], the only constructor, and read back by
    /// [`ptr_ref_dyn_meta`]. [`MetaSlot::perms_related`] ties it to the
    /// metadata permission's recorded type.
    pub uninterp spec fn type_id(self) -> TypeId;

    /// This vtable as pointer metadata, which is what [`Self::attach`] puts in
    /// the pointer it returns.
    pub uninterp spec fn dyn_metadata(self) -> core::ptr::DynMetadata<dyn AnyFrameMeta>;

    /// Attaches this vtable to a data pointer, making a `dyn AnyFrameMeta`
    /// pointer with the data pointer's address and provenance.
    ///
    /// TRUSTED: the body is [`core::ptr::from_raw_parts_mut`], and its
    /// specification is that function's documentation.
    #[verifier::external_body]
    pub fn attach<U>(self, data: *mut U) -> (res: *mut dyn AnyFrameMeta)
        ensures
            res@.addr == data@.addr,
            res@.provenance == data@.provenance,
            res@.metadata == self.dyn_metadata(),
        opens_invariants none
        no_unwind
    {
        core::ptr::from_raw_parts_mut(data, self.0)
    }
}

/// All frame metadata types must implement this trait.
///
/// If a frame type needs specific drop behavior, it should specify
/// when implementing this trait. When we drop the last handle to
/// this frame, the `on_drop` method will be called. The `on_drop`
/// method is called with the physical address of the frame.
///
/// The implemented structure should have a size less than or equal to
/// [`FRAME_METADATA_MAX_SIZE`] and an alignment less than or equal to
/// [`FRAME_METADATA_MAX_ALIGN`]. Otherwise, the metadata type cannot
/// be used because storing it will fail compile-time assertions.
///
/// # Safety
///
/// If `on_drop` reads the page using the provided `VmReader`, the
/// implementer must ensure that the frame is safe to read.
pub unsafe trait AnyFrameMeta: Any + Send + Sync {
    /// Per-impl precondition for [`Self::on_drop`]. Default is `true`.
    /// Impls that need richer caller-side invariants (e.g. the PT-node's
    /// reader/region invariants) override this; the trait method's
    /// `requires` clause calls it.
    open spec fn on_drop_pre(
        &self,
        reader: VmReader<'_, Infallible>,
        regions: MetaRegionOwners,
        vm_io_owner: crate::specs::mm::io::VmIoOwner,
    ) -> bool {
        true
    }

    fn on_drop(
        &mut self,
        _reader: &mut VmReader<'_, Infallible>,
        Tracked(_regions): Tracked<&mut MetaRegionOwners>,
        Tracked(_vm_io_owner): Tracked<&mut crate::specs::mm::io::VmIoOwner>,
    )
        requires
            old(_regions).inv(),
            old(_reader).inv(),
            old(_vm_io_owner).inv(),
            old(_reader).wf(*old(_vm_io_owner)),
            old(self).on_drop_pre(*old(_reader), *old(_regions), *old(_vm_io_owner)),
        ensures
            final(_regions).inv(),
            final(_reader).inv(),
            final(_vm_io_owner).inv(),
            final(_reader).wf(*final(_vm_io_owner)),
        default_ensures
            *final(_reader) == *old(_reader),
            *final(_regions) == *old(_regions),
            *final(_vm_io_owner) == *old(_vm_io_owner),
    {
    }

    /// Whether this metadata describes an untyped frame, at the spec level.
    ///
    /// Not `where Self: Sized`: the segment downcast observes it through
    /// `&dyn AnyFrameMeta`. Defaulted so [`Self::is_untyped`]'s default body can be
    /// checked against it, which means an impl overriding either must override both.
    open spec fn is_untyped_spec(&self) -> bool {
        false
    }

    /// The purpose a slot serves while it holds this metadata, at the spec level.
    ///
    /// Defaulted to `Frame` because that is what almost all metadata describes;
    /// page-table nodes are the exception and override it. Defaulted also so
    /// that, like [`Self::is_untyped_spec`], it can be named at `dyn
    /// AnyFrameMeta` -- which is the whole point, since the open-world
    /// representation reaches it only through the recorded id.
    open spec fn usage_spec(&self) -> PageUsage {
        PageUsage::Frame
    }

    /// The runtime answer is *sound* with respect to the spec one.
    ///
    /// An implication, not an equality: Verus checks the default body below
    /// generically, where `is_untyped_spec` is abstract. It is also the only
    /// direction callers need -- a `false` answer hands the input back untouched.
    fn is_untyped(&self) -> (res: bool)
        ensures
            res ==> self.is_untyped_spec(),
        default_ensures
            res == false,
    {
        false
    }

    /// The vtable of `Self` as a `dyn AnyFrameMeta`, which [`vtable_ptr_of`] reads.
    spec fn vtable_ptr(&self) -> FrameMetaVtablePtr where Self: Sized;
}

/// Makes a structure usable as a frame metadata.
#[macro_export]
macro_rules! impl_frame_meta_for {
    // Implement without specifying the drop behavior.
    ($t:ty) => {
        // SAFETY: `on_drop` won't read the page.
        unsafe impl $crate::mm::frame::meta::AnyFrameMeta for $t {}

        $crate::const_assert!(
            core::mem::size_of::<$t>() <= $crate::mm::frame::meta::FRAME_METADATA_MAX_SIZE
        );
        $crate::const_assert!(
            $crate::mm::frame::meta::FRAME_METADATA_MAX_ALIGN % core::mem::align_of::<$t>() == 0
        );
    };
}

pub use impl_frame_meta_for;

/// The error type for getting the frame from a physical address.
#[derive(Debug)]
pub enum GetFrameError {
    /// The frame is in use.
    InUse,
    /// The frame is not in use.
    Unused,
    /// The frame is being initialized or destructed.
    Busy,
    /// The frame is private to an owner of [`UniqueFrame`].
    ///
    /// [`UniqueFrame`]: super::unique::UniqueFrame
    Unique,
    /// The provided physical address is out of bound.
    OutOfBound,
    /// The provided physical address is not aligned.
    NotAligned,
}

/// Gets the reference to a metadata slot.
/// # Verified Properties
/// ## Preconditions
/// `paddr` is the physical address of a frame, with a valid owner.
/// ## Postconditions
/// If `paddr` is aligned properly and in-bounds, the function returns a static reference to its metadata slot.
/// ## Safety
/// Verus ensures that the pointer is properly dereferenced with a permission object, so creating it is safe.
#[verus_spec(res =>
    with
        Tracked(slot_perm): Tracked<Option<&'static ExposedPointsTo<MetaSlot>>>
    requires
        valid_frame_paddr(paddr) ==> {
            &&& slot_perm is Some
            &&& slot_perm->0.addr() == frame_to_meta(paddr)
            &&& slot_perm->0.is_init()
        }
    ensures
        valid_frame_paddr(paddr) == res is Ok,
        res is Ok ==> res->Ok_0 == slot_perm->0.value(),
)]
pub(super) fn get_slot(paddr: Paddr) -> Result<&'static MetaSlot, GetFrameError> {
    if paddr % PAGE_SIZE != 0 {
        return Err(GetFrameError::NotAligned);
    }
    if paddr >= super::max_paddr() {
        return Err(GetFrameError::OutOfBound);
    }
    let vaddr = mapping::frame_to_meta(paddr);
    // Origin Rust: let ptr = vaddr as *mut MetaSlot;
    let ptr = ptr_from_addr(vaddr, Tracked(slot_perm.tracked_borrow()));

    // SAFETY: `ptr` points to a valid `MetaSlot` that will never be
    // mutably borrowed, so taking an immutable reference to it is safe.
    // Origin Rust: Ok(unsafe { &*ptr })
    Ok(ptr_ref(ptr, Tracked(slot_perm.tracked_borrow())))
}

/// The vtable of `m`'s concrete type, as a `dyn AnyFrameMeta`.
///
/// `external_body`, and it is the *only* trusted step between a concrete metadata
/// value and the vtable the slot stores. The operation is `core::ptr::metadata`
/// of an unsizing coercion, neither of which `vstd` specifies -- `raw_ptr`
/// models a pointer's metadata as `PtrData::metadata` but gives no way to read
/// it off a reference.
///
/// Isolated here deliberately. Until that specification exists this is where the
/// vtable is taken on trust, and when it does exist this function is what it
/// replaces.
#[verifier::external_body]
pub fn vtable_ptr_of<M: AnyFrameMeta>(m: &M) -> (r: FrameMetaVtablePtr)
    ensures
        r == m.vtable_ptr(),
        r.type_id() == recorded_meta_id::<M>(),
{
    FrameMetaVtablePtr(core::ptr::metadata(m as &dyn AnyFrameMeta))
}

/// Borrows the metadata a [`MetaSlot::dyn_meta_ptr`] pointer points to.
///
/// TRUSTED, for two reasons. `vstd` has no permission for a `dyn` pointee, so
/// the dereference cannot be checked against one; and nothing connects a trait
/// object's vtable to [`type_id_of`] of the value behind it. The second is the
/// claim: a value reached through `vtable`'s pointer metadata has `vtable`'s
/// type.
///
/// The preconditions are what the dereference rests on. The pointer is the
/// slot's, at its address and provenance, and carries the vtable the slot
/// stores; the permissions are related, so the storage is initialized; and the
/// result borrows from the permissions, so they outlive it.
#[verifier::external_body]
pub fn ptr_ref_dyn_meta<'a>(
    ptr: *mut dyn AnyFrameMeta,
    Tracked(slot_perm): Tracked<&'a ExposedPointsTo<MetaSlot>>,
    Tracked(metadata_perm): Tracked<&'a MetadataPerm>,
) -> (r: &'a dyn AnyFrameMeta)
    requires
        MetaSlot::perms_related(*slot_perm, *metadata_perm),
        ptr@.addr == slot_perm.addr(),
        ptr@.provenance == slot_perm.ptr()@.provenance,
        ptr@.metadata == metadata_perm.vtable_ptr_perm.value().dyn_metadata(),
    ensures
        type_id_of(r) == metadata_perm.vtable_ptr_perm.value().type_id(),
{
    // SAFETY: The metadata is initialized and valid.
    unsafe { &*ptr }
}

/// Borrows the metadata a slot holds as `&dyn AnyFrameMeta`, through a
/// *borrowed* permission.
///
/// [`Frame::dyn_meta`] without the `Frame`: a segment being downcast hands its
/// permissions to the result, so it cannot spare the owned `FrameRawPerms` that
/// a `Frame` would need. The trusted step is [`ptr_ref_dyn_meta`]'s.
///
/// # Verified Properties
/// ## Preconditions
/// - the permission satisfies its invariant;
/// - `slot_vaddr` is the slot the permission covers.
/// ## Postconditions
/// - the result's dynamic type is the one the permission records.
pub fn dyn_meta_at<'a>(
    slot_vaddr: Vaddr,
    Tracked(perm): Tracked<&'a crate::specs::mm::frame::frame_specs::FrameRawPerms>,
) -> (r: &'a dyn AnyFrameMeta)
    requires
        perm.inv(),
        slot_vaddr == perm.slot_vaddr(),
    ensures
        type_id_of(r) == perm.metadata_perm.resource().meta_type_id,
{
    let tracked slot_perm: &'a ExposedPointsTo<MetaSlot> = perm.slot_perm;
    let tracked metadata_perm = perm.metadata_perm.tracked_borrow();
    let ptr: *const MetaSlot = ptr_from_addr(slot_vaddr, Tracked(slot_perm));
    let slot = ptr_ref(ptr, Tracked(slot_perm));
    // SAFETY: The metadata is initialized and valid.
    let meta_ptr = unsafe {
        #[verus_spec(with Tracked(slot_perm), Tracked(metadata_perm))]
        slot.dyn_meta_ptr()
    };
    /* `vstd` has no permission for a `dyn` pointee; see `ptr_ref_dyn_meta`.
     * Origin Rust: unsafe { &*slot.dyn_meta_ptr() }
     */
    ptr_ref_dyn_meta(meta_ptr, Tracked(slot_perm), Tracked(metadata_perm))
}

/// Reads whether the metadata a slot holds describes untyped memory.
///
/// [`dyn_meta_at`] followed by [`AnyFrameMeta::is_untyped`]. Sound rather than
/// exact, matching `is_untyped`.
pub fn is_untyped_at(
    slot: PPtr<MetaSlot>,
    Tracked(perm): Tracked<&crate::specs::mm::frame::frame_specs::FrameRawPerms>,
) -> (r: bool)
    requires
        perm.inv(),
        slot.addr() == perm.slot_vaddr(),
    ensures
        r ==> crate::specs::mm::frame::meta_owners::id_is_untyped(
            perm.metadata_perm.resource().meta_type_id,
        ),
{
    let meta = dyn_meta_at(slot.addr(), Tracked(perm));
    let r = meta.is_untyped();
    proof {
        crate::specs::mm::frame::meta_owners::axiom_untyped_recorded_by_id(meta);
    }
    r
}

#[verus_verify]
impl MetaSlot {
    /// This is the equivalent of &self as *const as Vaddr, but we need to axiomatize it.
    /// # Safety
    /// It is safe to take the address of a pointer, but it may not be safe to use that
    /// address for all purposes.
    #[verifier::external_body]
    #[verus_spec(
        with
            Tracked(perm): Tracked<&ExposedPointsTo<MetaSlot>>,
        requires
            self == perm.value(),
        returns
            perm.addr(),
    )]
    pub(super) fn addr_of(&self) -> Vaddr {
        unimplemented!()
    }

    /// Initializes the metadata slot of a frame assuming it is unused.
    ///
    /// If successful, the function returns a pointer to the metadata slot.
    /// And the slot is initialized with the given metadata.
    ///
    /// The resulting reference count held by the returned pointer is
    /// [`REF_COUNT_UNIQUE`] if `as_unique_ptr` is `true`, otherwise `1`.
    ///
    /// # Verified Properties
    /// ## Preconditions
    /// - **Safety Invariant**: Metaslot region invariants must hold.
    /// - **Bookkeeping**: The slot permissions must be available in order to check the reference count.
    /// This precondition is stronger than it needs to be; absent permissions correspond to error cases.
    /// ## Postconditions
    /// - **Safety Invariant**: Metaslot region invariants hold after the call.
    /// - **Safety**: Other slots are not affected by the call.
    /// - **Correctness**: If successful, the function returns a pointer to the metadata slot and a permission to the slot.
    /// - **Correctness**: If successful, the slot is initialized with the given metadata.
    /// ## Safety
    /// - This function returns an error if `paddr` does not correspond to a valid slot or the slot is in use.
    /// - Accesses to the slot itself are gated by atomic checks, avoiding data races.
    #[verus_spec(res =>
        with
            Tracked(regions): Tracked<&mut MetaRegionOwners>,
            -> permissions: Tracked<Option<Sum<FracMetadataPerm, MetadataPerm>>>
        requires
            old(regions).inv(),
        ensures
            res is Err ==> {
                &&& *final(regions) == *old(regions)
                &&& permissions@ is None
            },
            res matches Ok(res) ==> {
                &&& valid_frame_paddr(paddr)
                &&& res.addr() == frame_to_meta(paddr)
                &&& res == final(regions).slots[frame_to_index(paddr)].ptr()
                &&& final(regions).inv()
                &&& permissions@ is Some
                &&& Self::get_from_unused_spec(
                    paddr,
                    metadata,
                    as_unique_ptr,
                    *old(regions),
                    *final(regions),
                    permissions@->0,
                )
            },
    )]
    pub(super) fn get_from_unused<M: AnyFrameMeta + MaxSize<META_STORAGE_SIZE> + OwnerOf>(
        paddr: Paddr,
        metadata: M,
        as_unique_ptr: bool,
    ) -> Result<*const Self, GetFrameError> {
        proof_decl! {
            let tracked slot_perm = if valid_frame_paddr(paddr) {
                Some(regions.tracked_borrow_slot(paddr))
            } else {
                None
            };
            if valid_frame_paddr(paddr) {
                regions.lemma_contains_valid_frame_paddr(paddr);
            }
        }

        // let slot = get_slot(paddr)?;
        let slot = match #[verus_spec(with Tracked(slot_perm))]
        get_slot(paddr) {
            Ok(slot) => slot,
            Err(err) => {
                return #[verus_spec(with |= Tracked(None))]
                Err(err);
            },
        };

        let tracked slot_own = regions.tracked_borrow_mut_slot_owner(paddr);
        // `Acquire` pairs with the `Release` in `drop_last_in_place` and ensures the metadata
        // initialization won't be reordered before this memory compare-and-exchange.
        let last_ref_cnt = slot.ref_count.compare_exchange(
            Tracked(&mut slot_own.ref_count_perm),
            REF_COUNT_UNUSED,
            0,
        ).map_err(
            |val|
                match val {
                    REF_COUNT_UNIQUE => GetFrameError::Unique,
                    0 => GetFrameError::Busy,
                    _ => GetFrameError::InUse,
                },
        );

        if let Err(err) = last_ref_cnt {
            proof {
                vstd_extra::auxiliary::axiom_permission_u64_ext_eq(
                    regions.slot_owner(paddr).ref_count_perm,
                    old(regions).slot_owner(paddr).ref_count_perm,
                );
            }

            return #[verus_spec(with |= Tracked(None))]
            Err(err);
        }
        let tracked mut metadata_perm = slot_own.metadata_perm.take_resource();

        // SAFETY: The slot now has a reference count of `0`, other threads will
        // not access the metadata slot so it is safe to have a mutable reference.
        unsafe {
            #[verus_spec(with Tracked(&mut metadata_perm))]
            slot.write_meta(metadata)
        };

        proof {
            slot_own.usage = metadata_perm.usage();
            slot_own.metadata_perm.put_resource(metadata_perm);
        }

        if as_unique_ptr {
            // No one can create a `Frame` instance directly from the page
            // address, so `Relaxed` is fine here.
            slot.ref_count.store(Tracked(&mut slot_own.ref_count_perm), REF_COUNT_UNIQUE);
        } else {
            // `Release` is used to ensure that the metadata initialization
            // won't be reordered after this memory store.
            slot.ref_count.store(Tracked(&mut slot_own.ref_count_perm), 1);
        }
        let tracked perm = if as_unique_ptr {
            Some(Sum::Right(slot_own.metadata_perm.take_resource()))
        } else {
            Some(Sum::Left(slot_own.metadata_perm.split_one()))
        };
        // Origin Rust: Ok(slot as *const MetaSlot)
        proof_with!(|= Tracked(perm));
        Ok(ptr_from_addr(frame_to_meta(paddr), Tracked(slot_perm.tracked_borrow())))
    }

    /// Gets another owning pointer to the metadata slot from the given page.
    /// # Verified Properties
    /// We do not prove termination.
    /// ## Preconditions
    /// - **Safety Invariant**: Metaslot region invariants must hold.
    /// - **Bookkeeping**: The slot permissions must be available in order to check the reference count.
    /// This precondition is stronger than it needs to be; absent permissions correspond to error cases.
    /// - **Liveness**: The reference count of the inner permissions must not be at the maximum, or the function will panic.
    /// ## Postconditions
    /// - **Safety**: Metaslot region invariants hold after the call.
    /// - **Correctness**: If successful, the slot's reference count is increased by one.
    /// - **Correctness**: If unsuccessful, the metaslot region remains unchanged.
    /// ## Safety
    /// The potential data race is avoided by the spin-lock.
    #[verus_spec(res =>
        with
            Tracked(regions): Tracked<&mut MetaRegionOwners>,
            -> permission: Tracked<Option<FracMetadataPerm>>,
        requires
            old(regions).inv(),
            !Self::get_from_in_use_panic_condition(paddr, *old(regions)),
        ensures
            final(regions).inv(),
            res matches Ok(ptr) ==> {
                &&& Self::get_from_in_use_success_spec(paddr, *old(regions), *final(regions), permission@->0)
                &&& valid_frame_paddr(paddr)
                &&& permission@ is Some
                &&& ptr.addr() == frame_to_meta(paddr)
                &&& ptr == final(regions).slots[frame_to_index(paddr)].ptr()
            },
            res is Err ==> {
                &&& *final(regions) == *old(regions)
                &&& permission@ is None
            }
    )]
    #[verifier::exec_allows_no_decreases_clause]
    pub(super) fn get_from_in_use(paddr: Paddr) -> Result<*const Self, GetFrameError> {
        proof_decl! {
            if valid_frame_paddr(paddr) {
                regions.lemma_contains_valid_frame_paddr(paddr);
            }
            let tracked slot_perm = if valid_frame_paddr(paddr) {
                Some(regions.tracked_borrow_slot(paddr))
            } else {
                None
            };
        }
        let slot = match #[verus_spec(with Tracked(slot_perm))]
        get_slot(paddr) {
            Ok(slot) => slot,
            Err(err) => {
                return #[verus_spec(with |= Tracked(None))]
                Err(err);
            },
        };

        loop
            invariant
                *regions == *old(regions),
                old(regions).inv(),
                valid_frame_paddr(paddr),
                regions.contains(frame_to_index(paddr)),
                slot == regions.slots[frame_to_index(paddr)].value(),
                slot_perm == Some(old(regions).slots[frame_to_index(paddr)]),
                !Self::get_from_in_use_panic_condition(paddr, *old(regions)),
        {
            let tracked slot_own = regions.tracked_borrow_mut_slot_owner(paddr);

            match slot.ref_count.load(Tracked(&mut slot_own.ref_count_perm)) {
                REF_COUNT_UNUSED => {
                    return #[verus_spec(with |= Tracked(None))]
                    Err(GetFrameError::Unused);
                },
                REF_COUNT_UNIQUE => {
                    return #[verus_spec(with |= Tracked(None))]
                    Err(GetFrameError::Unique);
                },
                0 => {
                    return #[verus_spec(with |= Tracked(None))]
                    Err(GetFrameError::Busy);
                },
                last_ref_cnt => {
                    if last_ref_cnt >= REF_COUNT_MAX {
                        // See `Self::inc_ref_count` for the explanation.
                        panic!("");
                    }
                    // Using `Acquire` here to pair with `get_from_unused` or
                    // `<Frame<M> as From<UniqueFrame<M>>>::from` (who must be
                    // performed after writing the metadata).
                    //
                    // It ensures that the written metadata will be visible to us.

                    if slot.ref_count.compare_exchange_weak(
                        Tracked(&mut slot_own.ref_count_perm),
                        last_ref_cnt,
                        last_ref_cnt + 1,
                    ).is_ok() {
                        let tracked permission = slot_own.metadata_perm.split_one();
                        // Origin Rust: return Ok(slot as *const MetaSlot);
                        return #[verus_spec(with |= Tracked(Some(permission)))]
                        Ok(
                            ptr_from_addr(
                                frame_to_meta(paddr),
                                Tracked(slot_perm.tracked_borrow()),
                            ),
                        );
                    }
                    proof {
                        vstd_extra::auxiliary::axiom_permission_u64_ext_eq(
                            slot_own.ref_count_perm,
                            old(regions).slot_owner(paddr).ref_count_perm,
                        );
                    }

                },
            }
            core::hint::spin_loop();
        }
    }

    /// Increases the frame reference count by one.
    ///
    /// # Verified Properties
    /// ## Preconditions
    /// - **Bookkeeping**: The permission must match the reference count being updated.
    /// - **Liveness**: The function will abort if the reference count is at the maximum.
    /// ## Postconditions
    /// - **Correctness**: The reference count is increased by one.
    /// ## Safety
    /// By requiring the caller to provide a permission for the reference count, we ensure that it already has a reference to the frame.
    #[verus_spec(
        with
            Tracked(rc_perm): Tracked<&mut PermissionU64>,
        requires
            old(rc_perm).is_for(self.ref_count),
            old(rc_perm).value() != REF_COUNT_UNUSED,
            old(rc_perm).value() < REF_COUNT_MAX,
        ensures
            final(rc_perm).value() == old(rc_perm).value() + 1,
            final(rc_perm).id() == old(rc_perm).id(),
    )]
    pub(super) unsafe fn inc_ref_count(&self) {
        let last_ref_cnt = self.ref_count.fetch_add(Tracked(rc_perm), 1);

        if last_ref_cnt >= REF_COUNT_MAX {
            // This follows the same principle as the `Arc::clone` implementation to prevent the
            // reference count from overflowing. See also
            // <https://doc.rust-lang.org/std/sync/struct.Arc.html#method.clone>.
            panic!("");
        }
    }

    /// Gets the corresponding frame's physical address.
    ///
    /// # Verified Properties
    /// ## Preconditions
    /// - **Safety**: The permission must point to a valid metadata slot.
    /// - **Correctness**: The permission must point to the metadata slot.
    /// ## Postconditions
    /// - **Correctness**: The function returns the physical address of the frame.
    /// ## Safety
    /// The safety precondition requires that the permission points to a valid metadata slot.
    /// This is an internal function, so it is fine to require the caller to verify this.
    #[verus_spec(
        with
            Tracked(perm): Tracked<&ExposedPointsTo<MetaSlot>>,
        requires
            perm.value() == self,
            Self::frame_paddr_safety_cond(*perm),
        returns
            meta_to_frame(perm.addr()),
    )]
    pub(super) fn frame_paddr(&self) -> (pa: Paddr) {
        proof_with!(Tracked(perm));
        let addr = self.addr_of();
        meta_to_frame(addr)
    }

    /// Gets a dynamically typed pointer to the stored metadata.
    ///
    /// # Safety
    ///
    /// The caller should ensure that:
    ///  - the stored metadata is initialized (by [`Self::write_meta`]) and valid.
    ///
    /// The returned pointer should not be dereferenced as mutable unless having
    /// exclusive access to the metadata slot.
    ///
    /// # Verification Design
    /// The vtable read is permission-checked, so the vtable is known to be
    /// initialized; the remaining obligation is the dereference's.
    ///
    /// The data pointer is `self.storage.get()` rather than upstream's
    /// `self as *const MetaSlot`. The two have the same address, because
    /// `storage` is the first field of a `#[repr(C)]` struct, but only the
    /// cell's pointer has a specification here: a reference has no address in
    /// `vstd`. This is the same route as [`Self::as_meta_ptr`].
    #[verus_spec(res =>
        with
            Tracked(slot_perm): Tracked<&ExposedPointsTo<MetaSlot>>,
            Tracked(metadata_perm): Tracked<&MetadataPerm>,
        requires
            slot_perm.is_init(),
            *self == slot_perm.value(),
            metadata_perm.vtable_ptr_perm.pptr() == self.vtable_ptr,
            metadata_perm.vtable_ptr_perm.is_init(),
        ensures
            res@.addr == slot_perm.addr(),
            res@.provenance == slot_perm.ptr()@.provenance,
            res@.metadata == metadata_perm.vtable_ptr_perm.value().dyn_metadata(),
    )]
    pub(super) unsafe fn dyn_meta_ptr(&self) -> *mut dyn AnyFrameMeta {
        // SAFETY: The page metadata is valid to be borrowed immutably, since
        // it will never be borrowed mutably after initialization.
        // SAFETY: The page metadata is initialized and valid.
        /* The permission check covers both reads.
         * Origin Rust:
         *   let vtable_ptr = unsafe { *self.vtable_ptr.get() };
         *   let vtable_ptr = *unsafe { vtable_ptr.assume_init_ref() };
         */
        let vtable_ptr = self.vtable_ptr.read(Tracked(&metadata_perm.vtable_ptr_perm));

        let tracked cell_perm = MetaSlot::borrow_first(slot_perm.borrow_points_to());
        /* Origin Rust:
         *   core::ptr::from_raw_parts_mut(self as *const MetaSlot as *mut MetaSlot, vtable_ptr)
         */
        let meta_ptr: *mut dyn AnyFrameMeta = vtable_ptr.attach(
            self.storage.get(Tracked(cell_perm)),
        );

        meta_ptr
    }

    /// Gets the stored metadata as type `M`.
    ///
    /// Calling the method is safe, but dereferencing the returned pointer
    /// needs a permission for it, which [`MetaSlot::meta_perm`] and
    /// [`MetaSlot::meta_perm_mut`] provide. Their preconditions are upstream's
    /// three obligations: the metadata is initialized, it is of type `M`, and a
    /// mutable dereference has exclusive access to the slot.
    #[verus_spec(res =>
        with
            Tracked(slot_perm): Tracked<&ExposedPointsTo<MetaSlot>>,
        requires
            slot_perm.is_init(),
            *self == slot_perm.value(),
        ensures
            res@.addr == slot_perm.addr(),
            res@.provenance == slot_perm.ptr()@.provenance,
    )]
    pub(super) fn as_meta_ptr<M: AnyFrameMeta>(&self) -> *mut M {
        /* `CellBorrow::get` needs the cell's own permission, which is the
         * slot's narrowed to its first field.
         */
        let tracked cell_perm = MetaSlot::borrow_first(slot_perm.borrow_points_to());
        self.storage.get(Tracked(cell_perm)) as *mut M
    }

    /// Writes the metadata to the slot without reading or dropping the previous value.
    ///
    /// # Safety
    ///
    /// The caller should have exclusive access to the metadata slot's fields.
    ///
    /// # Verification Design
    /// This function is axiomatized for now because of trait constraints.
    /// ## Preconditions
    /// - The caller must provide the permission token to the metadata slot's storage.
    /// ## Postconditions
    /// - The permission is initialized to the new metadata.
    /// ## Safety
    /// The caller must have exclusive access to the metadata slot's storage in order to provide the permission token.
    #[verus_spec(
        with
            Tracked(metadata_perm): Tracked<&mut MetadataPerm>,
        requires
            self.storage.id() == old(metadata_perm).storage_perm.id(),
            self.vtable_ptr == old(metadata_perm).vtable_ptr_perm.pptr(),
            old(metadata_perm).vtable_ptr_perm.is_uninit(),
        ensures
            final(metadata_perm).storage_perm.id() == old(metadata_perm).storage_perm.id(),
            final(metadata_perm).storage_perm.is_init(),
            final(metadata_perm).vtable_ptr_perm.pptr() == old(metadata_perm).vtable_ptr_perm.pptr(),
            final(metadata_perm).vtable_ptr_perm.is_init(),
            final(metadata_perm).vtable_ptr_perm.value() == metadata.vtable_ptr(),
            final(metadata_perm).vtable_ptr_perm.value().type_id() == recorded_meta_id::<M>(),
            final(metadata_perm).storage_perm.value().holds::<M>(),
            final(metadata_perm).storage_perm.value().value::<M>() == metadata,
            final(metadata_perm).meta_type_id == recorded_meta_id::<M>(),
    )]
    pub(super) unsafe fn write_meta<M: AnyFrameMeta + MaxSize<META_STORAGE_SIZE> + OwnerOf>(
        &self,
        metadata: M,
    ) {
        // The vtable word for `M`, taken before `metadata` is moved into the
        // storage below.
        let vtable = vtable_ptr_of(&metadata);
        self.vtable_ptr.put(Tracked(&mut metadata_perm.vtable_ptr_perm), vtable);

        // SAFETY:
        // 1. `ptr` points to the metadata storage.
        // 2. The size and the alignment of the metadata storage is large enough to hold `M`
        //    (guaranteed by the const assertions above).
        // 3. We have exclusive access to the metadata storage (guaranteed by the caller).
        // unsafe { ptr.cast::<M>().write(metadata) };
        let repr = MetaSlotStorage(TaggedArray::<META_STORAGE_SIZE>::store(metadata));
        self.storage.write(Tracked(&mut metadata_perm.storage_perm), repr);

        proof {
            metadata_perm.meta_type_id = recorded_meta_id::<M>();
        }
    }

    /// Drops the metadata and deallocates the frame.
    ///
    /// # Safety
    ///
    /// The caller should ensure that:
    ///  - the reference count is `0` (so we are the sole owner of the frame);
    ///  - the metadata is initialized;
    ///
    /// # Verified Properties
    /// ## Preconditions
    /// - **Safety Invariant**: The metadata slot must satisfy the safety invariants.
    /// - **Safety**: The caller must provide an owner object for the metadata slot, which must include the permission for the
    /// slot's `ref_count` field.
    /// - **Safety**: The owner must satisfy [`drop_last_in_place_safety_cond`], which ensures that its reference count is 0
    /// and it has no dangling raw pointers.
    /// ## Postconditions
    /// - **Safety**: The metadata slot satisfies the safety invariants after the call.
    /// - **Correctness**: The reference count is set to `REF_COUNT_UNUSED` and the contents of the slot are uninitialized.
    /// ## Safety
    /// - By requiring the caller to provide an owner object, we ensure that it already has a reference to the frame.
    /// - The safety precondition ensures that there are no dangling pointers, including raw pointer, guaranteeing temporal safety.
    #[verus_spec(
        with
            Tracked(owner): Tracked<&mut MetaSlotOwner>,
        requires
            old(owner).inv(),
            self.ref_count.id() == old(owner).ref_count_perm.id(),
            self.in_list.id() == old(owner).in_list_perm.id(),
            self.storage.id() == old(owner).storage_perm().id(),
            self.vtable_ptr == old(owner).vtable_ptr_perm().pptr(),
            Self::drop_last_in_place_safety_cond(*old(owner)),
        ensures
            final(owner).inv(),
            final(owner).ref_count() == REF_COUNT_UNUSED,
            final(owner).ref_count_perm.id() == old(owner).ref_count_perm.id(),
            final(owner).metadata_perm.id() == old(owner).metadata_perm.id(),
            final(owner).storage_perm().id() == old(owner).storage_perm().id(),
            final(owner).storage_perm().is_uninit(),
            final(owner).vtable_ptr_perm().is_uninit(),
            final(owner).vtable_ptr_perm().pptr() == old(owner).vtable_ptr_perm().pptr(),
            final(owner).in_list_perm == old(owner).in_list_perm,
            final(owner).slot_vaddr == old(owner).slot_vaddr,
            final(owner).usage == old(owner).usage,
            final(owner).paths_in_pt == old(owner).paths_in_pt,
    )]
    pub(super) unsafe fn drop_last_in_place(&self) {
        // This should be guaranteed as a safety requirement.
        //        debug_assert_eq!(self.ref_count.load(Ordering::Relaxed), 0);
        let tracked mut metadata_perm = owner.metadata_perm.take_resource();
        // SAFETY: The caller ensures safety.
        unsafe {
            #[verus_spec(with
                Tracked(&owner.ref_count_perm),
                Tracked(&owner.in_list_perm),
                Tracked(&mut metadata_perm)
            )]
            self.drop_meta_in_place()
        };
        proof {
            owner.metadata_perm.put_resource(metadata_perm);
        }

        // `Release` pairs with the `Acquire` in `Frame::from_unused` and ensures
        // `drop_meta_in_place` won't be reordered after this memory store.
        self.ref_count.store(Tracked(&mut owner.ref_count_perm), REF_COUNT_UNUSED);
    }

    /// Drops the metadata of a slot in place.
    ///
    /// After this operation, the metadata becomes uninitialized. Any access to the
    /// metadata is undefined behavior unless it is re-initialized by [`Self::write_meta`].
    ///
    /// # Verification Design
    /// This function is axiomatized because of its reliance on dynamic trait methods and `VmReader`.
    /// The latter dependency makes it part of the "bootstrap gap".
    /// Now that Verus better supports the `dyn Trait` pattern and we have verified `VmReader`, we can revisit it.
    /// ## Preconditions
    /// - The caller must provide the concrete permissions for the metadata slot.
    /// - The reference count must be `0` or [`REF_COUNT_UNIQUE`].
    /// ## Safety
    ///
    /// The caller should ensure that:
    ///  - the reference count grants exclusive access (`0` or [`REF_COUNT_UNIQUE`]);
    ///  - the metadata is initialized;
    #[verifier::external_body]
    #[verus_spec(
        with
            Tracked(ref_count_perm): Tracked<&PermissionU64>,
            Tracked(in_list_perm): Tracked<&PermissionU64>,
            Tracked(metadata_perm): Tracked<&mut MetadataPerm>,
        requires
            self.ref_count.id() == ref_count_perm.id(),
            ref_count_perm.value() == 0 || ref_count_perm.value() == REF_COUNT_UNIQUE,
            self.in_list.id() == in_list_perm.id(),
            in_list_perm.value() == 0,
            old(metadata_perm).storage_perm.is_init(),
            old(metadata_perm).storage_perm.id() == self.storage.id(),
            old(metadata_perm).vtable_ptr_perm.is_init(),
            old(metadata_perm).vtable_ptr_perm.pptr() == self.vtable_ptr,
        ensures
            final(metadata_perm).storage_perm.is_uninit(),
            final(metadata_perm).storage_perm.id() == old(metadata_perm).storage_perm.id(),
            final(metadata_perm).vtable_ptr_perm.is_uninit(),
            final(metadata_perm).vtable_ptr_perm.pptr()
                == old(metadata_perm).vtable_ptr_perm.pptr(),
    )]
    pub(super) unsafe fn drop_meta_in_place(&self) {
        let paddr = self.frame_paddr();

        // SAFETY: We have exclusive access to the frame metadata.
        let vtable_ptr: *const core::ptr::DynMetadata<dyn AnyFrameMeta> = unimplemented!();
        // SAFETY: The frame metadata is initialized and valid.
        let vtable_ptr = unsafe { *vtable_ptr };

        let storage_ptr: *mut () = unimplemented!();
        let meta_ptr: *mut dyn AnyFrameMeta = core::ptr::from_raw_parts_mut(
            storage_ptr,
            vtable_ptr,
        );

        // SAFETY: The implementer of the frame metadata decides that if the
        // frame is safe to be read or not.
        let mut reader: VmReader<'_, Infallible> = unimplemented!();

        // SAFETY: `ptr` points to the metadata storage which is valid to be
        // mutably borrowed under `vtable_ptr` because the metadata is valid,
        // the vtable is correct, and we have exclusive access.
        let regions: Tracked<&mut MetaRegionOwners> = Tracked::assume_new();
        let vm_io_owner: Tracked<&mut crate::specs::mm::io::VmIoOwner> = Tracked::assume_new();
        unsafe {
            // Invoke the custom `on_drop` handler.
            (*meta_ptr).on_drop(&mut reader, regions, vm_io_owner);
            // Drop the frame metadata.
            core::ptr::drop_in_place(meta_ptr);
        }
    }
}

/// The metadata of frames that holds metadata of frames.
#[derive(Debug, Default)]
pub struct MetaPageMeta {}

//impl_frame_meta_for!(MetaPageMeta);
/*
/// Initializes the metadata of all physical frames.
///
/// The function returns a list of `Frame`s containing the metadata.
///
/// # Safety
///
/// This function should be called only once and only on the BSP,
/// before any APs are started.
pub(crate) unsafe fn init() -> Segment<MetaPageMeta> {
    let max_paddr = {
        let regions = &crate::boot::EARLY_INFO.get().unwrap().memory_regions;
        regions
            .iter()
            .filter(|r| r.typ() == MemoryRegionType::Usable)
            .map(|r| r.base() + r.len())
            .max()
            .unwrap()
    };

    info!(
        "Initializing frame metadata for physical memory up to {:x}",
        max_paddr
    );

    // In RISC-V, the boot page table has mapped the 512GB memory,
    // so we don't need to add temporary linear mapping.
    // In LoongArch, the DWM0 has mapped the whole memory,
    // so we don't need to add temporary linear mapping.
    #[cfg(target_arch = "x86_64")]
    add_temp_linear_mapping(max_paddr);

    let tot_nr_frames = max_paddr / page_size::<PagingConsts>(1);
    let (nr_meta_pages, meta_pages) = alloc_meta_frames(tot_nr_frames);

    // Map the metadata frames.
    boot_pt::with_borrow(|boot_pt| {
        for i in 0..nr_meta_pages {
            let frame_paddr = meta_pages + i * PAGE_SIZE;
            let vaddr = frame_to_meta::<PagingConsts>(0) + i * PAGE_SIZE;
            let prop = PageProperty {
                flags: PageFlags::RW,
                cache: CachePolicy::Writeback,
                priv_flags: PrivilegedPageFlags::GLOBAL,
            };
            // SAFETY: we are doing the metadata mappings for the kernel.
            unsafe { boot_pt.map_base_page(vaddr, frame_paddr / PAGE_SIZE, prop) };
        }
    })
    .unwrap();

    // Now the metadata frames are mapped, we can initialize the metadata.
    super::MAX_PADDR.store(max_paddr, Ordering::Relaxed);

    let meta_page_range = meta_pages..meta_pages + nr_meta_pages * PAGE_SIZE;

    let (range_1, range_2) = allocator::EARLY_ALLOCATOR
        .lock()
        .as_ref()
        .unwrap()
        .allocated_regions();
    for r in range_difference(&range_1, &meta_page_range) {
        let early_seg = Segment::from_unused(r, |_| EarlyAllocatedFrameMeta).unwrap();
        let _ = ManuallyDrop::new(early_seg);
    }
    for r in range_difference(&range_2, &meta_page_range) {
        let early_seg = Segment::from_unused(r, |_| EarlyAllocatedFrameMeta).unwrap();
        let _ = ManuallyDrop::new(early_seg);
    }

    mark_unusable_ranges();

    Segment::from_unused(meta_page_range, |_| MetaPageMeta {}).unwrap()
}

/// Returns whether the global frame allocator is initialized.
pub(in crate::mm) fn is_initialized() -> bool {
    // `init` sets it with relaxed ordering somewhere in the middle. But due
    // to the safety requirement of the `init` function, we can assume that
    // there is no race conditions.
    super::MAX_PADDR.load(Ordering::Relaxed) != 0
}

fn alloc_meta_frames(tot_nr_frames: usize) -> (usize, Paddr) {
    let nr_meta_pages = tot_nr_frames
        .checked_mul(size_of::<MetaSlot>())
        .unwrap()
        .div_ceil(PAGE_SIZE);
    let start_paddr = allocator::early_alloc(
        Layout::from_size_align(nr_meta_pages * PAGE_SIZE, PAGE_SIZE).unwrap(),
    )
    .unwrap();

    let slots = paddr_to_vaddr(start_paddr) as *mut MetaSlot;

    // Initialize the metadata slots.
    for i in 0..tot_nr_frames {
        // SAFETY: The memory is successfully allocated with `tot_nr_frames`
        // slots so the index must be within the range.
        let slot = unsafe { slots.add(i) };
        // SAFETY: The memory is just allocated so we have exclusive access and
        // it's valid for writing.
        unsafe {
            slot.write(MetaSlot {
                storage: UnsafeCell::new(MetaSlotStorage::Empty([0; FRAME_METADATA_MAX_SIZE - 1])),
                ref_count: AtomicU64::new(REF_COUNT_UNUSED),
                vtable_ptr: UnsafeCell::new(MaybeUninit::uninit()),
                in_list: AtomicU64::new(0),
            })
        };
    }

    (nr_meta_pages, start_paddr)
}

/// Unusable memory metadata. Cannot be used for any purposes.
#[derive(Debug)]
pub struct UnusableMemoryMeta;
impl_frame_meta_for!(UnusableMemoryMeta);

/// Reserved memory metadata. Maybe later used as I/O memory.
#[derive(Debug)]
pub struct ReservedMemoryMeta;
impl_frame_meta_for!(ReservedMemoryMeta);

/// The metadata of physical pages that contains the kernel itself.
#[derive(Debug, Default)]
pub struct KernelMeta;
impl_frame_meta_for!(KernelMeta);

macro_rules! mark_ranges {
    ($region: expr, $typ: expr) => {{
        debug_assert!($region.base() % PAGE_SIZE == 0);
        debug_assert!($region.len() % PAGE_SIZE == 0);

        let seg = Segment::from_unused($region.base()..$region.end(), |_| $typ).unwrap();
        let _ = ManuallyDrop::new(seg);
    }};
}

fn mark_unusable_ranges() {
    let regions = &crate::boot::EARLY_INFO.get().unwrap().memory_regions;

    for region in regions
        .iter()
        .rev()
        .skip_while(|r| r.typ() != MemoryRegionType::Usable)
    {
        match region.typ() {
            MemoryRegionType::BadMemory => mark_ranges!(region, UnusableMemoryMeta),
            MemoryRegionType::Unknown => mark_ranges!(region, ReservedMemoryMeta),
            MemoryRegionType::NonVolatileSleep => mark_ranges!(region, UnusableMemoryMeta),
            MemoryRegionType::Reserved => mark_ranges!(region, ReservedMemoryMeta),
            MemoryRegionType::Kernel => mark_ranges!(region, KernelMeta),
            MemoryRegionType::Module => mark_ranges!(region, UnusableMemoryMeta),
            MemoryRegionType::Framebuffer => mark_ranges!(region, ReservedMemoryMeta),
            MemoryRegionType::Reclaimable => mark_ranges!(region, UnusableMemoryMeta),
            MemoryRegionType::Usable => {} // By default it is initialized as usable.
        }
    }
}

/// Adds a temporary linear mapping for the metadata frames.
///
/// We only assume boot page table to contain 4G linear mapping. Thus if the
/// physical memory is huge we end up depleted of linear virtual memory for
/// initializing metadata.
#[cfg(target_arch = "x86_64")]
fn add_temp_linear_mapping(max_paddr: Paddr) {
    const PADDR4G: Paddr = 0x1_0000_0000;

    if max_paddr <= PADDR4G {
        return;
    }

    // TODO: We don't know if the allocator would allocate from low to high or
    // not. So we prepare all linear mappings in the boot page table. Hope it
    // won't drag the boot performance much.
    let end_paddr = max_paddr.align_up(PAGE_SIZE);
    let prange = PADDR4G..end_paddr;
    let prop = PageProperty {
        flags: PageFlags::RW,
        cache: CachePolicy::Writeback,
        priv_flags: PrivilegedPageFlags::GLOBAL,
    };

    // SAFETY: we are doing the linear mapping for the kernel.
    unsafe {
        boot_pt::with_borrow(|boot_pt| {
            for paddr in prange.step_by(PAGE_SIZE) {
                let vaddr = LINEAR_MAPPING_BASE_VADDR + paddr;
                boot_pt.map_base_page(vaddr, paddr / PAGE_SIZE, prop);
            }
        })
        .unwrap();
    }
}
*/
} // verus!
