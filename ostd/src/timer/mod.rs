// SPDX-License-Identifier: MPL-2.0
//! The timer support.
use vstd::prelude::*;

pub(crate) mod jiffies;

/* use alloc::{boxed::Box, vec::Vec};
use core::cell::RefCell; */

pub use jiffies::Jiffies;

/// The timer frequency in Hz.
///
/// Here we choose 1000Hz since 1000Hz is easier for unit conversion and convenient for timer.
/// What's more, the frequency cannot be set too high or too low, 1000Hz is a modest choice.
///
/// For system performance reasons, this rate cannot be set too high, otherwise most of the time is
/// spent in executing timer code.
#[verus_verify]
pub const TIMER_FREQ: u64 = 1000;

/* use crate::{cpu_local, trap};

type InterruptCallback = Box<dyn Fn() + Sync + Send>;

cpu_local! {
    pub(crate) static INTERRUPT_CALLBACKS: RefCell<Vec<InterruptCallback>> = RefCell::new(Vec::new());
}

/// Register a function that will be executed during the system timer interruption.
pub fn register_callback<F>(func: F)
where
    F: Fn() + Sync + Send + 'static,
{
    let irq_guard = trap::irq::disable_local();
    INTERRUPT_CALLBACKS
        .get_with(&irq_guard)
        .borrow_mut()
        .push(Box::new(func));
} */
