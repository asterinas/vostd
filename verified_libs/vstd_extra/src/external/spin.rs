// SPDX-License-Identifier: MPL-2.0
//! Trusted contracts for spin 0.9.8's Once, based on src/once.rs.
use ::spin::{RelaxStrategy, Spin, once::Once};
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
pub struct ExSpin(Spin);

#[verifier::external_trait_specification]
pub trait ExRelaxStrategy {
    type ExternalTraitSpecificationFor: RelaxStrategy;
}

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(R)]
pub struct ExOnce<T, R>(Once<T, R>);

/// Constructs the incomplete state without calling user code.
pub assume_specification<T, R>[ Once::<T, R>::new ]() -> Once<T, R>
    opens_invariants none
    no_unwind
;

/// The initializer may run if this call wins initialization. On normal return
/// the reference points to the published value, possibly from another caller.
/// Poisoning and the caller's initializer or relaxation strategy can unwind.
pub assume_specification<T, R: RelaxStrategy, F: FnOnce() -> T>[ Once::<T, R>::call_once ](
    once: &Once<T, R>,
    init: F,
) -> &T
    requires
        init.requires(()),
;

} // verus!
