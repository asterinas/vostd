// SPDX-License-Identifier: MPL-2.0
//! Specifications for `Option` methods not yet modeled by `vstd`.
use vstd::prelude::*;

verus! {

/// Returns `true` if `option` is `Some` and the value inside matches `f`.
///
/// Audited against Rust 1.100.0 `library/core/src/option.rs` (`Option::is_some_and`,
/// which returns `false` on `None` and `f(x)` on `Some(x)`). Because an arbitrary `FnOnce`
/// closure may open invariants or unwind, this contract omits `opens_invariants none` and
/// `no_unwind`, matching `vstd`'s `Option::map` and `Result::is_ok_and`.
/// See <https://doc.rust-lang.org/core/option/enum.Option.html#method.is_some_and>.
///
/// TODO: Upstream this model; remove it when equivalent vstd support is available.
pub assume_specification<T, F: FnOnce(T) -> bool>[ Option::<T>::is_some_and ](
    option: Option<T>,
    f: F,
) -> (res: bool)
    requires
        option is Some ==> f.requires((option->Some_0,)),
    ensures
        option is None ==> !res,
        option is Some ==> f.ensures((option->Some_0,), res),
;

/// Rust 1.100.1 `core::option` calls `f` only for `Some` and otherwise returns the eager default.
// TODO: Propose Option::map_or to Verus and remove this model once vstd provides it.
pub assume_specification<T, U, F: FnOnce(T) -> U>[ Option::<T>::map_or ](
    option: Option<T>,
    default: U,
    f: F,
) -> (res: U)
    requires
        option is Some ==> f.requires((option->Some_0,)),
    ensures
        option is None ==> res == default,
        option is Some ==> f.ensures((option->Some_0,), res),
;

} // verus!
