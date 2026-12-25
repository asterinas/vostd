// SPDX-License-Identifier: MPL-2.0
//! Type-erased, one-shot callbacks that consume a tracked proof when they run.
//!
//! A callback keeps the invocation predicate of the context it was built from.
//! The proof is supplied by the invoker, so it need not exist when the callback
//! is queued. Dropping a callback without calling it drops its context.
//!
//! # Trusted boundary
//!
//! The executable callback is a boxed `dyn FnOnce`, which Verus does not support
//! because of its `Output` type. It is kept in an opaque struct, and the two
//! functions that touch it are trusted: `erase` boxes a closure that runs the
//! context, and [`CallbackWithProof::call_once`] calls that closure. Neither
//! has a postcondition. The closure and the predicate belong to the same context
//! because the fields are private and only [`CallbackWithProof::new`] sets them.
use vstd::prelude::*;
#[cfg(feature = "irc11")]
use vstd::thread_view::Objective;

use alloc::boxed::Box;

verus! {

/// Bounds every erased context.
#[cfg(not(feature = "irc11"))]
pub trait CallbackContextBounds: Send + 'static {

}

#[cfg(not(feature = "irc11"))]
impl<C: Send + 'static> CallbackContextBounds for C {

}

/// Bounds every erased context.
///
/// A callback may run on another thread, so its context must not carry a
/// thread's subjective view of memory. Verus only recognizes an explicit
/// `unsafe impl Objective` and does not check it, so each one is trusted and its
/// SAFETY comment must cover every field.
#[cfg(feature = "irc11")]
pub trait CallbackContextBounds: Send + 'static + Objective {

}

#[cfg(feature = "irc11")]
impl<C: Send + 'static + Objective> CallbackContextBounds for C {

}

/// A callback context whose verified body consumes a proof `S`.
pub trait CallbackContext<S>: CallbackContextBounds {
    /// What the invoker must establish about `proof` to run this context.
    spec fn call_requires(&self, proof: S) -> bool;

    /// Runs the callback body.
    fn run(self, proof: Tracked<S>)
        requires
            self.call_requires(proof@),
    ;
}

/// The executable part of a callback, opaque to Verus.
#[verifier::external_body]
#[verifier::reject_recursive_types(S)]
struct ErasedCallback<S> {
    callback: Box<dyn FnOnce(Tracked<S>) + Send + 'static>,
}

/// A type-erased [`CallbackContext`] awaiting its proof.
#[verifier::reject_recursive_types(S)]
#[must_use]
pub struct CallbackWithProof<S> {
    callback: ErasedCallback<S>,
    // Stored rather than left uninterpreted over `callback`: assuming that an
    // opaque value determines every predicate over `S` can be inconsistent.
    ghost_call_requires: Ghost<spec_fn(S) -> bool>,
}

// SAFETY: `new` only accepts `Objective` contexts, and `S` is never stored.
#[cfg(feature = "irc11")]
#[verifier::external]
unsafe impl<S> Objective for CallbackWithProof<S> {

}

impl<S> CallbackWithProof<S> {
    /// The invocation predicate of the erased context.
    pub closed spec fn call_requires(&self, proof: S) -> bool {
        (self.ghost_call_requires@)(proof)
    }

    /// Boxes `context` without running it.
    pub fn new<C: CallbackContext<S>>(context: C) -> (res: Self)
        ensures
            forall|proof: S| #[trigger] res.call_requires(proof) == context.call_requires(proof),
    {
        let ghost call_requires = |proof: S| context.call_requires(proof);
        Self { callback: erase(context), ghost_call_requires: Ghost(call_requires) }
    }

    /// Runs the erased context.
    ///
    /// # Safety
    ///
    /// `proof` must satisfy [`Self::call_requires`]. This is not checked at
    /// run time.
    #[verifier::external_body]
    pub unsafe fn call_once(self, proof: Tracked<S>)
        requires
            self.call_requires(proof@),
    {
        // `new` stored the predicate of the context that `callback` runs, so the
        // precondition of `run` holds.
        (self.callback.callback)(proof)
    }
}

/// Boxes a closure that runs `context`. The closure must only be called with a
/// proof that satisfies the context's `call_requires`.
#[verifier::external_body]
fn erase<C: CallbackContext<S>, S>(context: C) -> ErasedCallback<S> {
    ErasedCallback { callback: Box::new(move |proof| context.run(proof)) }
}

} // verus!
