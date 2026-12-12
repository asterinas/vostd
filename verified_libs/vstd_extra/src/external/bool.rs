// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

verus! {

/// Returns the supplied value when the condition is true and drops it otherwise
/// (Rust 1.100.1, `library/core/src/bool.rs`).
pub assume_specification<T>[ bool::then_some ](condition: bool, value: T) -> Option<T>
    returns
        if condition {
            Some(value)
        } else {
            None
        },
    no_unwind when condition
;

} // verus!
