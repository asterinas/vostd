//! Architecture contracts for modeled frames and linear address mappings.
//!
//! # Verified Properties
//!
//! These erased contracts require each architecture instance to prove that its
//! modeled physical-address bound is page-aligned and that its linear mapping
//! has room for those addresses without overflow. The bound limits tracked
//! memory; it does not describe the processor's physical-address width.
//! Within each architecture's linear mapping window, the address conversions
//! preserve bounds and are mutual inverses. Physical-to-virtual conversion also
//! preserves base-page alignment.
//! `CurrentArch` selects the instance for this target. Paging configurations must
//! prove the layout requirements declared by `PagingConstsTrait`.
use vstd::prelude::*;
use vstd_extra::arithmetic::lemma_mod_0_add;

use crate::mm::{
    Paddr, PagingConstsTrait,
    kspace::{LINEAR_MAPPING_BASE_VADDR, VMALLOC_BASE_VADDR, paddr_to_vaddr},
};

verus! {

/// The architecture contract for modeled physical frames and their linear mapping.
///
/// The associated paging constants are still supplied by the existing
/// `PagingConstsTrait`; this trait supplies the modeled physical-address bound
/// and proves its compatibility with the kernel's linear mapping.
pub trait ArchAddressSpaceModel {
    type C: PagingConstsTrait;

    /// The exclusive upper bound on physical addresses supported by this architecture's leaf PTEs.
    const ARCH_MAX_PADDR: Paddr;

    /// The exclusive upper bound for modeled physical frame addresses.
    const MAX_PADDR: Paddr;

    /// Proves that the physical range and linear mapping satisfy the model requirements.
    proof fn lemma_model_requirements()
        ensures
            0 < Self::MAX_PADDR,
            Self::C::BASE_PAGE_SIZE <= Self::MAX_PADDR <= Self::ARCH_MAX_PADDR,
            Self::MAX_PADDR % Self::C::BASE_PAGE_SIZE == 0,
            LINEAR_MAPPING_BASE_VADDR % Self::C::BASE_PAGE_SIZE == 0,
            Self::MAX_PADDR + LINEAR_MAPPING_BASE_VADDR < VMALLOC_BASE_VADDR,
    ;
}

/// A physical address that can identify a base-page frame for architecture `A`.
pub open spec fn valid_frame_paddr_for<A: ArchAddressSpaceModel>(pa: Paddr) -> bool {
    pa % A::C::BASE_PAGE_SIZE == 0 && pa < A::MAX_PADDR
}

/// Preserves base-page alignment when mapping a physical offset into the linear window.
pub proof fn lemma_paddr_to_vaddr_aligned_for<A: ArchAddressSpaceModel>(pa: Paddr)
    requires
        pa < VMALLOC_BASE_VADDR - LINEAR_MAPPING_BASE_VADDR,
        pa % A::C::BASE_PAGE_SIZE == 0,
    ensures
        paddr_to_vaddr(pa) % A::C::BASE_PAGE_SIZE == 0,
{
    A::C::lemma_paging_consts_requirements();
    A::lemma_model_requirements();
    lemma_mod_0_add(pa as int, LINEAR_MAPPING_BASE_VADDR as int, A::C::BASE_PAGE_SIZE as int);
}

} // verus!
