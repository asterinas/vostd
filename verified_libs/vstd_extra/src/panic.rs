//! External panic specifications.
#[cfg(all(feature = "std", not(target_os = "none")))]
extern crate std;

use vstd::prelude::*;

verus! {

// TODO: Propose the Any proxy to upstream vstd and coordinate panic_any permissions.
#[cfg(all(feature = "std", not(target_os = "none")))]
#[verifier::external_trait_specification]
pub trait ExAny: 'static {
    type ExternalTraitSpecificationFor: core::any::Any;
}

/// Rust 1.100, library/std/src/panic.rs: begin_panic forwards this payload to the panic handler.
#[cfg(all(feature = "std", not(target_os = "none")))]
pub assume_specification<M: 'static + core::any::Any + Send>[ std::panic::panic_any::<M> ](
    msg: M,
) -> !
    requires
        false,
;

} // verus!
