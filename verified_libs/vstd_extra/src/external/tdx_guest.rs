// SPDX-License-Identifier: MPL-2.0
//! External specifications for `tdx-guest` 0.5.0 early boot detection.
//!
//! `is_tdx_guest_early` probes hardware CPUID leaf 0x21 (cached in a write-once
//! `AtomicU8`) to check whether the system is an Intel TDX guest.
//! See <https://docs.rs/tdx-guest/0.5.0/tdx_guest/fn.is_tdx_guest_early.html>.
use vstd::prelude::*;

pub use ::tdx_guest::is_tdx_guest_early;

verus! {

/// Whether the current platform is detected as an Intel TDX guest during early boot.
pub uninterp spec fn is_tdx_guest_early_spec() -> bool;

#[verifier::when_used_as_spec(is_tdx_guest_early_spec)]
pub assume_specification[ is_tdx_guest_early ]() -> bool
    returns
        is_tdx_guest_early_spec(),
    opens_invariants none
    no_unwind
;

} // verus!
