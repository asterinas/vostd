use vstd::{cell::CellId, prelude::*};
use vstd_extra::{cast_ptr::*, ownership::*, raw_ptr::ExposedPointsTo};

use crate::specs::{
    arch::*,
    mm::frame::{
        mapping::{frame_to_index, meta_to_index},
        meta_owners::*,
        meta_region_owners::MetaRegionOwners,
    },
};

use crate::mm::{
    Paddr, PagingLevel, Vaddr,
    frame::{
        meta::{
            AnyFrameMeta, META_SLOT_SIZE, MetaSlot, REF_COUNT_MAX, REF_COUNT_UNIQUE,
            REF_COUNT_UNUSED,
            mapping::{frame_to_meta, meta_to_frame},
        },
        *,
    },
    kspace::FRAME_METADATA_RANGE,
};
use core::marker::PhantomData;

verus! {

pub open spec fn valid_slot_vaddr(addr: Vaddr) -> bool {
    &&& valid_frame_paddr(meta_to_frame(addr))
    &&& addr % META_SLOT_SIZE == 0
    &&& FRAME_METADATA_RANGE.start <= addr < FRAME_METADATA_RANGE.start + MAX_NR_PAGES
        * META_SLOT_SIZE
}

/// The permission that is given out by `Frame::into_raw`
pub tracked struct FrameRawPerms {
    pub slot_perm: &'static ExposedPointsTo<MetaSlot>,
    pub metadata_perm: FracMetadataPerm,
}

// SAFETY: Slot and counted metadata permissions describe global memory ownership
// and do not carry subjective weak-memory observations.
// TRUSTED (irc11): this resource holds non-atomic memory permissions, which
// iRC11 treats as subjective (not `Objective`). The claim assumes that every
// hand-off of it is synchronized outside the model (SC atomics carry no views).
// TODO: carry these permissions with views (`ViewAt`) or through `atomic_weak`.
#[cfg(feature = "irc11")]
unsafe impl vstd::thread_view::Objective for FrameRawPerms {

}

impl FrameRawPerms {
    pub open spec fn slot_vaddr(self) -> Vaddr {
        self.slot_perm.ptr().addr()
    }
}

impl Inv for FrameRawPerms {
    open spec fn inv(self) -> bool {
        &&& valid_slot_vaddr(self.slot_vaddr())
        &&& self.slot_perm.is_init()
        &&& self.metadata_perm.frac() == 1
        &&& MetaSlot::perms_related(*self.slot_perm, self.metadata_perm.resource())
    }
}

impl<M: ?Sized> Frame<M> {
    pub open(crate) spec fn slot_ptr(self) -> *const MetaSlot {
        self.ptr
    }

    pub open(crate) spec fn slot_perm_ref(self) -> &'static ExposedPointsTo<MetaSlot> {
        self.tracked_slot_perm@
    }

    pub open(crate) spec fn metadata_perm_option(self) -> Option<FracMetadataPerm> {
        self.tracked_metadata_perm@
    }

    pub open(crate) spec fn without_metadata_perm(self) -> Self {
        Self { tracked_metadata_perm: Tracked(None), ..self }
    }

    /// Accessor for the fractional metadata permission tracked by this `Frame` handle.
    #[verifier::inline]
    pub open spec fn frac_metadata_perm(self) -> FracMetadataPerm {
        self.metadata_perm_option()->0
    }

    /// Accessor for the full metadata permission tracked by the fractional permission.
    #[verifier::inline]
    pub open spec fn metadata_perm(self) -> MetadataPerm {
        self.frac_metadata_perm().resource()
    }

    /// Accessor for the [`MetaSlot`] permission tracked by this `Frame` handle.
    pub open spec fn slot_perm(self) -> ExposedPointsTo<MetaSlot> {
        *self.slot_perm_ref()
    }

    /// Accessor for the id of the `ref_count` field.
    #[verifier::inline]
    pub open spec fn ref_count_id(self) -> int {
        self.slot_perm().value().ref_count.id()
    }

    /// Accessor for the id of the `storage` field.
    #[verifier::inline]
    pub open spec fn storage_id(self) -> CellId {
        self.slot_perm().value().storage.id()
    }

    /// Address-related invariant shared by owning frames and non-owning
    /// `ManuallyDrop<Frame>` values embedded in `FrameRef`.
    #[verifier::inline]
    #[verifier::type_invariant]
    pub open spec fn ptr_inv(self) -> bool {
        &&& valid_slot_vaddr(self.slot_vaddr())
        &&& self.slot_perm().ptr() == self.slot_ptr()
        &&& self.slot_perm().is_init()
    }

    // [`Frame::from_raw`] precondition
    pub open spec fn from_raw_requires(regions: MetaRegionOwners, paddr: Paddr) -> bool {
        &&& regions.slot_owner(paddr).slot_vaddr == frame_to_meta(paddr)
        &&& valid_frame_paddr(paddr)
        &&& regions.inv()
        &&& 0 < regions.slot_owner(paddr).ref_count() <= REF_COUNT_MAX
    }
}

impl<M: AnyFrameMeta + Repr<MetaSlotStorage> + ?Sized> Frame<M> {
    /// Relates an externally stored metadata permission to this frame's slot permission.
    pub open spec fn external_meta_wf(self, metadata_perm: MetadataPerm) -> bool {
        &&& self.ptr_inv()
        &&& self.metadata_perm_option() is None
        &&& typed_meta_wf::<M>(self.slot_perm(), metadata_perm)
    }
}

impl<M: ?Sized> Inv for Frame<M> {
    open spec fn inv(self) -> bool {
        &&& self.ptr_inv()
        &&& self.metadata_perm_option() is Some
        &&& self.frac_metadata_perm().frac() == 1
        &&& MetaSlot::perms_related(self.slot_perm(), self.metadata_perm())
    }
}

impl<M: ?Sized> Frame<M> {
    pub open spec fn index(self) -> int {
        frame_to_index(self.start_paddr_spec())
    }

    #[verifier::inline]
    pub open spec fn slot_vaddr(self) -> Vaddr {
        self.slot_ptr().addr()
    }

    pub open spec fn start_paddr_spec(self) -> Paddr {
        meta_to_frame(self.slot_vaddr())
    }
}

impl<M: ?Sized> Frame<M> {
    /// Relates this `Frame` handle to its metadata in the metadata region.
    pub open spec fn wf_with_region(self, s: MetaRegionOwners) -> bool {
        let idx = self.index();
        let slot_own = s.slot_owners[idx];
        &&& s.contains(idx)
        &&& self.slot_perm_ref() == s.slots[idx]
        &&& self.frac_metadata_perm().id() == slot_own.metadata_perm.id()
    }
}

impl<M: ?Sized> Frame<M> {
    /// Models a frame handle using the pointer and metadata permissions supplied.
    pub open(crate) spec fn from_perms_spec(
        slot_perm: &'static ExposedPointsTo<MetaSlot>,
        metadata_perm: Option<FracMetadataPerm>,
    ) -> Self {
        Frame::<M> {
            ptr: slot_perm.ptr(),
            _marker: PhantomData,
            #[cfg(verus_keep_ghost_body)]
            tracked_slot_perm: Tracked(slot_perm),
            #[cfg(verus_keep_ghost_body)]
            tracked_metadata_perm: Tracked(metadata_perm),
        }
    }
}

} // verus!
