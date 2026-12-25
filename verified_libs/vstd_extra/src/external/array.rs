// SPDX-License-Identifier: MPL-2.0
//! Specifications for array functions missing from vstd.
use vstd::prelude::*;

verus! {

/// Rust 1.100.1's `core::array::from_fn` delegates to `try_from_fn_erased`
/// through `try_from_fn`. It calls the generator once per index in ascending
/// order, including no calls for an empty array. The generator may unwind.
pub assume_specification<T, const N: usize, F: FnMut(usize) -> T>[ core::array::from_fn ](
    f: F,
) -> (a: [T; N])
    requires
        forall|i: usize| i < N ==> #[trigger] f.requires((i,)),
    ensures
        forall|i: usize| i < N ==> f.ensures((i,), #[trigger] a@[i as int]),
;

} // verus!
