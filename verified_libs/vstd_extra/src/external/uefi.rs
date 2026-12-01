// SPDX-License-Identifier: MPL-2.0
//! External specifications for page allocation in uefi 0.37.0.
use core::ptr::NonNull;
use uefi::boot::{AllocateType, MemoryType};
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
pub struct ExAllocateType(AllocateType);

/// The status and payload are private. Allocation callers only inspect the Result variant.
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(Data)]
pub struct ExError<Data: core::fmt::Debug>(uefi::Error<Data>);

pub ghost enum PageAllocationOutcome {
    BootServicesUnavailable,
    Error,
    Allocated(usize),
}

/// Possible outcomes of this request in the caller's boot environment.
/// The set allows repeated allocations of the same kind to return different addresses.
pub uninterp spec fn page_allocation_outcomes(
    ty: AllocateType,
    memory_type: MemoryType,
    pages: usize,
) -> Set<PageAllocationOutcome>;

/// In `uefi` 0.37.0, `src/boot.rs` obtains the active boot services table or panics.
/// It propagates firmware errors and retries once if the firmware allocates address zero.
/// A failed retry or a second null address returns `Err`.
pub assume_specification[ uefi::boot::allocate_pages ](
    ty: AllocateType,
    memory_type: MemoryType,
    pages: usize,
) -> (result: Result<NonNull<u8>, uefi::Error>)
    requires
        !page_allocation_outcomes(ty, memory_type, pages).contains(
            PageAllocationOutcome::BootServicesUnavailable,
        ),
    ensures
        result matches Ok(ptr) ==> ptr.as_ptr().addr() % super::uefi_raw::PAGE_SIZE == 0,
        page_allocation_outcomes(ty, memory_type, pages).contains(
            match result {
                Ok(ptr) => PageAllocationOutcome::Allocated(ptr.as_ptr().addr()),
                Err(_) => PageAllocationOutcome::Error,
            },
        ),
    no_unwind when !page_allocation_outcomes(ty, memory_type, pages).contains(
    PageAllocationOutcome::BootServicesUnavailable,
)
;

} // verus!
