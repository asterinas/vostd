// Verifies, compiles and runs `raw_callback` outside `vstd_extra`. `main` checks
// that a callback runs once, on another thread, and only when it is called.
//
// Each `raw_callback_reject_*` configuration adds a misuse that CI expects to be
// rejected.
extern crate alloc;

#[path = "../../verified_libs/vstd_extra/src/raw_callback.rs"]
mod raw_callback;

use raw_callback::{RawCallbackContextWithProof, RawCallbackWithProof};
use std::sync::atomic::{AtomicUsize, Ordering};
use vstd::prelude::*;
#[cfg(feature = "irc11")]
use vstd::thread_view::Objective;

verus! {

struct Context {
    counter: &'static AtomicUsize,
    expected: usize,
}

// SAFETY: `Context` holds only executable data.
#[cfg(feature = "irc11")]
unsafe impl Objective for Context {

}

impl RawCallbackContextWithProof<nat> for Context {
    closed spec fn call_requires(&self, proof: nat) -> bool {
        proof == self.expected
    }

    fn run(self, proof: Tracked<nat>) {
        assert(proof@ == self.expected);
        self.counter.fetch_add(1, Ordering::Relaxed);
    }
}

fn make_callback(counter: &'static AtomicUsize) -> (callback: RawCallbackWithProof<nat>)
    ensures
        callback.call_requires(7nat),
        !callback.call_requires(8nat),
{
    RawCallbackWithProof::new(Context { counter, expected: 7 })
}

fn invoke(callback: RawCallbackWithProof<nat>)
    requires
        callback.call_requires(7nat),
{
    unsafe { callback.call_once(Tracked(7nat)) };
}

#[cfg(raw_callback_reject_wrong_proof)]
fn reject_wrong_proof(counter: &'static AtomicUsize) {
    let callback = make_callback(counter);
    unsafe { callback.call_once(Tracked(8nat)) };
}

#[cfg(raw_callback_reject_double_call)]
fn reject_double_call(counter: &'static AtomicUsize) {
    let callback = make_callback(counter);
    unsafe { callback.call_once(Tracked(7nat)) };
    unsafe { callback.call_once(Tracked(7nat)) };
}

// A proof type containing its own callback could state a predicate that negates
// itself, which proves `false`.
#[cfg(raw_callback_reject_recursive_proof)]
mod recursive_proof {
    use super::*;

    tracked enum Proof {
        Nil,
        Callback(RawCallbackWithProof<Proof>),
    }

    struct Liar;

    // SAFETY: `Liar` is empty.
    #[cfg(feature = "irc11")]
    unsafe impl Objective for Liar {

    }

    impl RawCallbackContextWithProof<Proof> for Liar {
        closed spec fn call_requires(&self, proof: Proof) -> bool {
            proof matches Proof::Callback(callback) ==> !callback.call_requires(proof)
        }

        fn run(self, proof: Tracked<Proof>) {
        }
    }

    fn prove_false()
        ensures
            false,
    {
        let callback = RawCallbackWithProof::<Proof>::new(Liar);
        assert(callback.call_requires(Proof::Callback(callback)) == Liar.call_requires(
            Proof::Callback(callback),
        ));
    }

}

// A runner verified for a `'static` borrow must not receive a shorter one.
#[cfg(raw_callback_reject_short_lived_proof)]
fn reject_short_lived_proof<'a>(
    callback: RawCallbackWithProof<&'static nat>,
) -> RawCallbackWithProof<&'a nat> {
    callback
}

// A thread's view of memory must not move to the thread that runs the callback.
#[cfg(raw_callback_reject_subjective_context)]
mod subjective_context {
    use super::*;
    use vstd::thread_view::ViewSeen;

    struct Subjective {
        tracked_view: Tracked<ViewSeen>,
    }

    impl RawCallbackContextWithProof<nat> for Subjective {
        closed spec fn call_requires(&self, proof: nat) -> bool {
            true
        }

        fn run(self, proof: Tracked<nat>) {
        }
    }

}

} // verus!
static CALLS: AtomicUsize = AtomicUsize::new(0);

fn main() {
    let callback = make_callback(&CALLS);
    assert_eq!(CALLS.load(Ordering::Relaxed), 0);
    std::thread::spawn(move || invoke(callback)).join().unwrap();
    assert_eq!(CALLS.load(Ordering::Relaxed), 1);
}
