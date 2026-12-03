// SPDX-License-Identifier: MPL-2.0
//! The IRQ disabling guard.
use vstd::prelude::*;

use crate::{arch::irq, sync::GuardTransfer};

verus! {

/// Disables all IRQs on the current CPU (i.e., locally).
///
/// This function returns a guard object, which will automatically enable local IRQs again when
/// it is dropped. This function works correctly even when it is called in a _nested_ way.
/// The local IRQs shall only be re-enabled when the most outer guard is dropped.
///
/// This function can play nicely with [`SpinLock`] as the type uses this function internally.
/// One can invoke this function even after acquiring a spin lock. And the reversed order is also ok.
///
/// [`SpinLock`]: crate::sync::SpinLock
///
/// # Example
///
/// ```rust
/// use ostd::irq;
///
/// {
///     let _ = irq::disable_local();
///     todo!("do something when irqs are disabled");
/// }
/// ```
pub fn disable_local() -> DisabledLocalIrqGuard {
    DisabledLocalIrqGuard::new()
}

/// A guard for disabled local IRQs.
#[clippy::has_significant_drop]
#[must_use]
#[derive(Debug)]
pub struct DisabledLocalIrqGuard {
    was_enabled: bool,
}

impl !Send for DisabledLocalIrqGuard {

}

// Required by `InAtomicMode`. See the safety section of its doc comments.
impl !Sync for DisabledLocalIrqGuard {

}

// SAFETY: The guard disables local IRQs, which meets the first
// sufficient condition for atomic mode.
/* unsafe impl InAtomicMode for DisabledLocalIrqGuard {} */

impl DisabledLocalIrqGuard {
    /// Whether this guard recorded that local IRQs were enabled.
    pub closed spec fn was_enabled_spec(self) -> bool {
        self.was_enabled
    }

    /*
    /// Creates a guard for already-disabled local IRQs.
    ///
    /// Dropping this guard enables local IRQs.
    ///
    /// # Safety
    ///
    /// Local IRQs must already be disabled.
    /// The caller must ensure that it is safe to enable them when the guard is dropped,
    /// including that no other live guard requires them to remain disabled at that point.
    pub(crate) unsafe fn assume_disabled() -> Self {
        debug_assert!(!irq::is_local_enabled());
        Self { was_enabled: true }
    }

    */
    #[verifier::external_body]
    fn new() -> Self {
        let was_enabled = irq::is_local_enabled();
        if was_enabled {
            irq::disable_local();
        }
        Self { was_enabled }
    }
}

impl GuardTransfer for DisabledLocalIrqGuard {
    /// # Verified Properties
    /// ## Postconditions
    /// - Transfers the recorded IRQ-enable flag to the returned guard and clears the receiver's flag.
    fn transfer_to(&mut self) -> (ret: Self)
        ensures
            ret.was_enabled_spec() == old(self).was_enabled_spec(),
            !final(self).was_enabled_spec(),
    {
        let was_enabled = self.was_enabled;
        self.was_enabled = false;
        Self { was_enabled }
    }
}

} // verus!
/*impl Drop for DisabledLocalIrqGuard {
    fn drop(&mut self) {
        if self.was_enabled {
            irq::enable_local();
        }
    }
} */
/*
#[cfg(ktest)]
mod test {
    use super::*;
    use crate::prelude::*;

    #[ktest]
    fn assumed_guard_restores_irqs() {
        assert!(irq::is_local_enabled());
        core::mem::forget(disable_local());

        // SAFETY: We just disabled IRQs and forgot the only guard responsible for
        // re-enabling them. No other guard requires IRQs to remain disabled.
        let guard = unsafe { DisabledLocalIrqGuard::assume_disabled() };
        assert!(!irq::is_local_enabled());

        let nested_guard = disable_local();
        drop(nested_guard);
        assert!(!irq::is_local_enabled());

        drop(guard);
        assert!(irq::is_local_enabled());
    }
}
*/
