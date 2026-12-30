// SPDX-License-Identifier: MPL-2.0
//! Interrupt operations.
//!
//! Trusted local IRQ contracts map to `CRMD.IE` (`set_ie`/`ie`), requiring PLV0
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
    loongArch64::register::crmd::set_ie(true);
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
    loongArch64::register::crmd::set_ie(true);
    // TODO: We should put the CPU into the idle state. However, doing so
    // without creating race conditions (see the doc comments above) in
    // LoongArch is challenging. Therefore, we now simply return here, as
    // spurious wakeups are acceptable for this method.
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
    loongArch64::register::crmd::set_ie(false);
}

/// Disables local IRQs and halts the CPU forever.
pub(crate) fn disable_local_and_halt() -> ! {
    loongArch64::register::crmd::set_ie(false);
    loop {
        unsafe { loongArch64::asm::idle() };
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
    loongArch64::register::crmd::read().ie()
}
