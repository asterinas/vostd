// SPDX-License-Identifier: MPL-2.0
//! Type-erased, one-shot callbacks that consume a tracked proof when they run.
//!
//! A callback keeps the invocation predicate of the context it was built from.
//! The proof is supplied by the invoker, so it need not exist when the callback
//! is queued. Dropping a callback without calling it leaks its context.
//!
//! # Trusted boundary
//!
//! Verus does not support function pointers, so [`RawCallbackWithProof::new`],
//! [`RawCallbackWithProof::call_once`] and the private runner are trusted. They
//! only box the context, pair it with the runner for the same context type, and
//! call that runner. The pairing cannot be broken from outside: the fields are
//! private, there is no raw-parts constructor or `Clone`, and calling consumes
//! the callback.
use vstd::prelude::*;
#[cfg(feature = "irc11")]
use vstd::thread_view::Objective;

use alloc::boxed::Box;
use core::marker::PhantomData;

verus! {

/// Bounds every erased context.
#[cfg(not(feature = "irc11"))]
pub trait RawCallbackCapture: Send + 'static {

}

#[cfg(not(feature = "irc11"))]
impl<C: Send + 'static> RawCallbackCapture for C {

}

/// Bounds every erased context.
///
/// A callback may run on another thread, so its context must not carry a
/// thread's subjective view of memory.
#[cfg(feature = "irc11")]
pub trait RawCallbackCapture: Send + 'static + Objective {

}

#[cfg(feature = "irc11")]
impl<C: Send + 'static + Objective> RawCallbackCapture for C {

}

/// A callback context whose verified body consumes a proof `S`.
pub trait RawCallbackContextWithProof<S>: RawCallbackCapture {
    /// What the invoker must establish about `proof` to run this context.
    spec fn call_requires(&self, proof: S) -> bool;

    /// Runs the callback body.
    fn run(self, proof: Tracked<S>)
        requires
            self.call_requires(proof@),
    ;
}

/// A type-erased [`RawCallbackContextWithProof`] awaiting its proof.
// `call_requires` makes this type stand for a predicate over `S`. Recursion
// through `S` would admit a predicate that negates itself.
#[verifier::reject_recursive_types(S)]
#[must_use]
pub struct RawCallbackWithProof<S> {
    context: *mut (),
    runner: *const (),
    // Invariant in `S`: covariance would let a proof with a shorter lifetime
    // reach a runner that was verified for a longer one.
    _proof: PhantomData<*mut S>,
}

// SAFETY: `new` only accepts `Send` contexts, and `S` is never stored.
#[verifier::external]
unsafe impl<S> Send for RawCallbackWithProof<S> {

}

// SAFETY: `new` only accepts `Objective` contexts, and `S` is never stored.
#[cfg(feature = "irc11")]
#[verifier::external]
unsafe impl<S> Objective for RawCallbackWithProof<S> {

}

impl<S> RawCallbackWithProof<S> {
    /// The invocation predicate of the erased context.
    pub uninterp spec fn call_requires(&self, proof: S) -> bool;

    /// Boxes `context` without running it.
    #[verifier::external_body]
    pub fn new<C: RawCallbackContextWithProof<S>>(context: C) -> (res: Self)
        ensures
            forall|proof: S| #[trigger] res.call_requires(proof) == context.call_requires(proof),
    {
        Self {
            context: Box::into_raw(Box::new(context)).cast(),
            runner: run_erased::<C, S> as *const (),
            _proof: PhantomData,
        }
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
        // SAFETY: `new` stored a `run_erased::<C, S>` with this signature.
        let runner = unsafe {
            core::mem::transmute::<*const (), unsafe fn (*mut (), Tracked<S>)>(self.runner)
        };
        // SAFETY: `new` paired `runner` with a boxed context of the same type,
        // and consuming `self` gives up the only pointer to it.
        unsafe { runner(self.context, proof) }
    }
}

/// # Safety
///
/// `context` must come from `Box::<C>::into_raw` and must not be used again.
#[verifier::external_body]
unsafe fn run_erased<C: RawCallbackContextWithProof<S>, S>(context: *mut (), proof: Tracked<S>) {
    // SAFETY: Guaranteed by the caller.
    let context = unsafe { Box::from_raw(context.cast::<C>()) };
    (*context).run(proof);
}

} // verus!
