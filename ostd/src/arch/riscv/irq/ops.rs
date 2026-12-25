// SPDX-License-Identifier: MPL-2.0
//! Interrupt operations.
//!
//! Trusted local IRQ contracts observe `sstatus.SIE`; `riscv`'s `s-mode` feature
//! makes enable/disable access the same bit. Requires supervisor privilege
//! and the CPU ownership obligations of `LocalIrqGuardOwner`.
use vstd::prelude::*;
use vstd_extra::ownership::Inv;

use crate::specs::task::irq::LocalIrqGuardOwner;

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
    // SAFETY: The safety is upheld by the caller.
    unsafe { riscv::interrupt::enable() }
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
    // RISC-V Instruction Set Manual, Machine-Level ISA, Version 1.13 says:
    // "The WFI instruction can also be executed when interrupts are disabled. The operation of WFI
    // must be unaffected by the global interrupt bits in `mstatus` (MIE and SIE) [..]"
    //
    // So we can use `wfi` even if IRQs are disabled. Pending IRQs can still wake up the CPU, but
    // they will only occur later when we enable local IRQs.
    riscv::asm::wfi();
    // SAFETY: The safety is upheld by the caller.
    unsafe { riscv::interrupt::enable() }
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
    riscv::interrupt::disable();
}

/// Disables local IRQs and halts the CPU forever.
pub(crate) fn disable_local_and_halt() -> ! {
    riscv::interrupt::disable();
    loop {
        riscv::asm::wfi();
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
    riscv::register::sstatus::read().sie()
}
