// SPDX-License-Identifier: MPL-2.0
//! Interrupt operations.
//!
//! Trusted local IRQ contracts model the interrupt flag (IF).
use vstd::prelude::*;
use vstd_extra::ownership::Inv;

use crate::specs::task::irq::LocalIrqGuardOwner;

use x86_64::registers::rflags::{self, RFlags};

// FIXME: Mark this as unsafe. See
// <https://github.com/asterinas/asterinas/issues/1120#issuecomment-2748696592>.
#[verus_verify(external_body)]
#[verus_spec(
    with Tracked(hw): Tracked<&mut LocalIrqGuardOwner>
    requires
        old(hw).inv(),
        old(hw)@.depth == 0,
        old(hw)@.enabled,
    ensures
        final(hw).inv(),
        final(hw).hardware_enabled(),
        final(hw)@ == old(hw)@,
        final(hw).id() == old(hw).id(),
    opens_invariants none
    no_unwind
)]
pub(crate) fn enable_local() {
    x86_64::instructions::interrupts::enable();
    // When emulated with QEMU, interrupts may not be delivered if a STI instruction is immediately
    // followed by a RET instruction. It is a BUG of QEMU, see the following patch for details.
    // https://lore.kernel.org/qemu-devel/20231210190147.129734-2-lrh2000@pku.edu.cn/
    x86_64::instructions::nop();
}

/// Enables local IRQs and halts the CPU to wait for interrupts.
///
/// This method guarantees that no interrupts can occur in the middle. In other words, IRQs must
/// either have been processed before this method is called, or they must wake the CPU up from the
/// halting state.
//
// FIXME: Mark this as unsafe. See
// <https://github.com/asterinas/asterinas/issues/1120#issuecomment-2748696592>.
pub(crate) fn enable_local_and_halt() {
    // SAFETY:
    // 1. `sti` is safe to use because its safety requirement is upheld by the caller.
    // 2. `hlt` is safe to use because it halts the CPU for interrupts.
    unsafe {
        // Intel(R) 64 and IA-32 Architectures Software Developer's Manual says:
        // "If IF = 0, maskable hardware interrupts remain inhibited on the instruction boundary
        // following an execution of STI."
        //
        // So interrupts will only occur at or after the HLT instruction, which guarantee that
        // interrupts won't occur between enabling the local IRQs and halting the CPU.
        core::arch::asm!("sti", "hlt", options(nomem, nostack, preserves_flags),)
    };
}

#[verus_verify(external_body)]
#[verus_spec(
    with Tracked(hw): Tracked<&mut LocalIrqGuardOwner>
    requires
        old(hw).inv(),
    ensures
        final(hw).inv(),
        !final(hw).hardware_enabled(),
        final(hw)@ == old(hw)@,
        final(hw).id() == old(hw).id(),
    opens_invariants none
)]
pub(crate) fn disable_local() {
    x86_64::instructions::interrupts::disable();
}

/// Disables local IRQs and halts the CPU forever.
pub(crate) fn disable_local_and_halt() -> ! {
    x86_64::instructions::interrupts::disable();
    loop {
        x86_64::instructions::hlt();
    }
}

#[verus_verify(external_body)]
#[verus_spec(
    with Tracked(hw): Tracked<&LocalIrqGuardOwner>
    requires
        hw.inv(),
    returns hw.hardware_enabled()
    opens_invariants none
)]
pub(crate) fn is_local_enabled() -> bool {
    (rflags::read_raw() & RFlags::INTERRUPT_FLAG.bits()) != 0
}
