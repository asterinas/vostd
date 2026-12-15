// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;
use vstd_extra::external::uefi::UefiBootServicesAuth;

use crate::x86::BootAllocator;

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
        dst.as_ptr().addr() == addr,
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

#[verus_spec(ret =>
    with Tracked(boot): Tracked<&mut UefiBootServicesAuth>,
    requires
        old(boot).boot_services_active(),
        size <= isize::MAX,
        old(boot).can_allocate_loader_pages(
            ty,
            ((size + super::efi::PAGE_SIZE - 1) / (super::efi::PAGE_SIZE as int)) as usize,
        ),
    ensures
        final(boot)@ == old(boot)@.advance_firmware_state(1),
        ret@.len() == size,
)]
pub(super) fn alloc_pages(ty: AllocateType, size: usize) -> &'static mut [MaybeUninit<u8>] {
    assert!(
        size <= isize::MAX as usize,
        "the size to allocate exceeds `isize::MAX`"
    );

    /* Use the tracked UEFI allocation wrapper to carry boot-services authority.
     * Origin Rust:
     * let allocated = uefi::boot::allocate_pages(
     *     ty,
     *     uefi::boot::MemoryType::LOADER_DATA,
     *     size.div_ceil(super::efi::PAGE_SIZE as usize),
     * )
     * .expect("the UEFI allocation fails");
     */
    let allocated = {
        proof_with! { Tracked(&mut *boot) }
        vstd_extra::external::uefi::allocate_loader_pages(
            ty,
            size.div_ceil(super::efi::PAGE_SIZE as usize),
        )
    }
    .expect("the UEFI allocation fails");

    proof! {
        // SAFETY #1: non-null address and non-overflowing byte range for `from_raw_parts_mut`.
        vstd::std_specs::ptr::axiom_nonnull_addr_nonzero(allocated);
        assert(allocated.as_ptr().addr() != 0);
        assert(allocated.as_ptr().addr() + size <= usize::MAX);
    }

    // SAFETY:
    // 1. The address is not zero and the size is reasonable (there are less the `isize::MAX` bytes
    //    and the range won't overflow the address space), as asserted above or guaranteed by the
    //    implementation of `allocate_pages`.
    // 2. The memory region is allocated via the UEFI firmware, so it is valid for reading and
    //    writing. We will not deallocate it, so it live for `'static`.
    // 3. The type alignment is 1 and the type can contain uninitialized data.
    unsafe { core::slice::from_raw_parts_mut(allocated.as_ptr().cast(), size) }
}
