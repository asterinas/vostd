// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::{View, verus};

use core::arch::global_asm;

cfg_select! {
    target_arch = "x86_64" => {
        mod amd64_efi;

        pub(crate) use amd64_efi::alloc::alloc_at;
        pub(crate) use amd64_efi::alloc::AllocationState;
        #[cfg(verus_keep_ghost)]
        pub(crate) use amd64_efi::alloc::_VERUS_VERIFIED_alloc_at;

        const CFG_TARGET_ARCH_X86_64: usize = 1;
    }
    target_arch = "x86" => {
        mod legacy_i386;

        pub(crate) use legacy_i386::alloc::alloc_at;
        pub(crate) use legacy_i386::alloc::AllocationState;
        #[cfg(verus_keep_ghost)]
        pub(crate) use legacy_i386::alloc::_VERUS_VERIFIED_alloc_at;

        const CFG_TARGET_ARCH_X86_64: usize = 0;
    }
    _ => {
        compile_error!("unsupported target");
    }
}

verus! {

/// Exclusive model of the initialized boot allocator supplied at the startup boundary.
pub tracked struct BootAllocator {
    ghost state: AllocationState,
}

impl View for BootAllocator {
    type V = AllocationState;

    closed spec fn view(&self) -> Self::V {
        self.state
    }
}

} // verus!
global_asm!(
    include_str!("header.S"),
    CFG_TARGET_ARCH_X86_64 = const CFG_TARGET_ARCH_X86_64,
);

/// Returns the difference between the real load address and the one in the linker script.
pub(crate) fn image_load_offset() -> isize {
    /// The load address of the `entry_legacy32` symbol specified in the linker script.
    const CODE32_START: isize = 0x100000;

    unsafe extern "C" {
        fn entry_legacy32();
    }

    (entry_legacy32 as *const () as usize as isize) - CODE32_START
}

global_asm!(
    ".section \".payload\", \"a\"",
    concat!(".incbin \"", env!("PAYLOAD_FILE"), "\""),
);

/// Returns an immutable slice containing the payload (i.e., the kernel).
fn payload() -> &'static [u8] {
    unsafe extern "C" {
        fn __payload_start();
        fn __payload_end();
    }

    // SAFETY: The memory region is part of the "rodata" segment, which is initialized, live for
    // `'static`, and never mutated.
    unsafe {
        core::slice::from_raw_parts(
            __payload_start as *const u8,
            __payload_end as *const () as usize - __payload_start as *const () as usize,
        )
    }
}
