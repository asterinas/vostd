// SPDX-License-Identifier: MPL-2.0
use crate::x86::BootAllocator;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd_extra::external::uefi::{PageAllocationOutcome, page_allocation_outcomes};

use core::mem::MaybeUninit;

use uefi::boot::AllocateType;

verus! {

/// Fixed-address requests that active firmware can satisfy in order during this boot.
/// Supplying this schedule is an obligation of the unverified EFI entry point.
pub ghost struct AllocationState {
    pub grants: Seq<(usize, usize)>,
}

impl AllocationState {
    pub open spec fn permits(self, addr: usize, size: usize) -> bool {
        &&& addr % uefi::boot::PAGE_SIZE == 0
        &&& self.grants.len() > 0
        &&& self.grants[0] == (addr, size)
    }

    pub open spec fn after_allocation(self, addr: usize, size: usize) -> Self {
        Self { grants: self.grants[1..] }
    }
}

pub open(super) spec fn loader_page_outcomes(ty: AllocateType, size: usize) -> Set<
    PageAllocationOutcome,
> {
    let page_size = uefi::boot::PAGE_SIZE as int;
    page_allocation_outcomes(
        ty,
        uefi::boot::MemoryType::LOADER_DATA,
        ((size + page_size - 1) / page_size) as usize,
    )
}

} // verus!
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[verus_spec(dst =>
    with Tracked(allocator): Tracked<&mut BootAllocator>,
    requires
        old(allocator)@.permits(addr, size),
        addr != 0,
        addr + size <= usize::MAX,
        size <= isize::MAX,
    ensures
        dst@.len() == size,
        final(allocator)@ == old(allocator)@.after_allocation(addr, size),
)]
pub(crate) fn alloc_at(addr: usize, size: usize) -> &'static mut [MaybeUninit<u8>] {
    assert_ne!(addr, 0, "the address to allocate is zero");
    assert!(
        addr.checked_add(size).is_some(),
        "the range to allocate overflows"
    );

    let allocated = alloc_pages(AllocateType::Address(addr as u64), size);
    assert_eq!(
        allocated.as_ptr().addr(),
        addr,
        "the allocated address is not the request address"
    );

    allocated
}

#[verus_spec(dst =>
    requires
        size <= isize::MAX,
        !loader_page_outcomes(ty, size).contains(PageAllocationOutcome::BootServicesUnavailable),
        !loader_page_outcomes(ty, size).contains(PageAllocationOutcome::Error),
    ensures
        dst@.len() == size,
)]
pub(super) fn alloc_pages(ty: AllocateType, size: usize) -> &'static mut [MaybeUninit<u8>] {
    assert!(
        size <= isize::MAX as usize,
        "the size to allocate exceeds `isize::MAX`"
    );

    let allocated = uefi::boot::allocate_pages(
        ty,
        uefi::boot::MemoryType::LOADER_DATA,
        size.div_ceil(super::efi::PAGE_SIZE as usize),
    )
    .expect("the UEFI allocation fails");

    // SAFETY:
    // 1. The address is not zero and the size is reasonable (there are less the `isize::MAX` bytes
    //    and the range won't overflow the address space), as asserted above or guaranteed by the
    //    implementation of `allocate_pages`.
    // 2. The memory region is allocated via the UEFI firmware, so it is valid for reading and
    //    writing. We will not deallocate it, so it live for `'static`.
    // 3. The type alignment is 1 and the type can contain uninitialized data.
    unsafe { core::slice::from_raw_parts_mut(allocated.as_ptr().cast(), size) }
}
