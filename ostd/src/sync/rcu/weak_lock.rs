// SPDX-License-Identifier: MPL-2.0
//! A try-lock over native IRC11 atomics, for handing over the RCU monitor's state.
//!
//! The protected resource may be subjective, such as a non-atomic memory
//! permission. The invariant therefore keeps it only as a [`ViewAt`] of the
//! releasing thread's view, and a successful acquire imports that view before
//! it takes the resource out.
//!
//! The lock neither spins, disables preemption, nor masks interrupts, and a
//! guard that is never released leaves it locked.
use vstd::{
    invariant::{AtomicInvariant, InvariantPredicate},
    modes::tracked_static_ref,
    prelude::*,
    resource::{
        Loc,
        ghost_var::{GhostVar, GhostVarAuth},
    },
};
use vstd_extra::{
    atomic_irc11::{
        AtomicHistory, AtomicId, AtomicPointsTo, Objective, PAtomicWeakPtr, ReleaseViewSeen,
        ThreadView, ViewAt, ViewSeen, observes_timestamp,
    },
    external::NonNullAdditionalFns,
};

use core::{marker::PhantomData, sync::atomic::Ordering};

verus! {

broadcast use {
    vstd::atomic_weak::group_view_history,
    vstd_extra::external::nonnull::group_nonull_axioms,
};

/// What a lock guarantees about the resource it protects.
pub trait WeakLockPredicate<R> {
    type Key;

    /// Interprets the protected resource under this lock's fixed client key.
    spec fn inv(key: Self::Key, resource: R) -> bool;

    /// The view that whoever holds `resource` must have observed.
    ///
    /// This covers views that `resource` only mentions, for example in ghost
    /// state. Its own memory permissions are already tied to the release view.
    spec fn required_view(resource: R) -> ThreadView;
}

tracked struct LockState<R> {
    points_to: AtomicPointsTo<*mut u8>,
    owner: GhostVarAuth<(nat, ThreadView)>,
    available: Option<(ViewAt<R>, GhostVar<(nat, ThreadView)>)>,
}

// SAFETY: `Objective` is an auto trait, and every field implements it. In
// particular, `ViewAt<R>` is objective for any `R`, because taking `R` out
// requires having observed its view. Verus does not recognize derived auto
// impls, so this one is explicit, and the bounds make rustc check each field.
unsafe impl<R> Objective for LockState<R> where
    AtomicPointsTo<*mut u8>: Objective,
    GhostVarAuth<(nat, ThreadView)>: Objective,
    Option<(ViewAt<R>, GhostVar<(nat, ThreadView)>)>: Objective,
 {

}

ghost struct LockPredicate<P> {
    marker: PhantomData<P>,
}

impl<R, P: WeakLockPredicate<R>> InvariantPredicate<
    (AtomicId, Loc, P::Key),
    LockState<R>,
> for LockPredicate<P> {
    closed spec fn inv(key: (AtomicId, Loc, P::Key), state: LockState<R>) -> bool {
        &&& state.points_to.loc() == key.0
        &&& state.owner.id() == key.1
        &&& state.points_to.hist().is_max_timestamp(state.owner@.0)
        &&& observes_timestamp(state.points_to, state.owner@.1, state.owner@.0)
        &&& unlocked_is_followed(state.points_to.hist(), state.owner@.0)
        &&& match state.available {
            Some((resource, token)) => {
                &&& state.points_to.hist().value(state.owner@.0).addr() == 0
                &&& token.id() == key.1
                &&& P::inv(key.2, resource.value())
                &&& state.points_to.hist().thread_view(state.owner@.0).contains(
                    resource.thread_view(),
                )
                &&& state.points_to.hist().thread_view(state.owner@.0).contains(
                    P::required_view(resource.value()),
                )
            },
            None => state.points_to.hist().value(state.owner@.0).addr() != 0,
        }
    }
}

/// Every unlocked message except the newest has an immediate successor.
///
/// An acquiring CAS needs a free timestamp right after the unlocked message it
/// reads, so it can only read the newest one.
spec fn unlocked_is_followed(history: AtomicHistory<*mut u8>, newest: nat) -> bool {
    forall|ts: nat|
        history.contains_timestamp(ts) && ts != newest && #[trigger] history.value(ts).addr() == 0
            ==> history.contains_timestamp(ts + 1)
}

type LockInvariant<R, P> = AtomicInvariant<
    (AtomicId, Loc, <P as WeakLockPredicate<R>>::Key),
    LockState<R>,
    LockPredicate<P>,
>;

/// Ownership of the protected resource while the lock is held.
pub tracked struct WeakLockGuard<R> {
    resource: R,
    token: GhostVar<(nat, ThreadView)>,
}

impl<R> WeakLockGuard<R> {
    /// The protected resource.
    pub closed spec fn resource(self) -> R {
        self.resource
    }

    /// Identity of the lock this guard belongs to, equal to its [`RcuWeakLock::id`].
    pub closed spec fn lock(self) -> Loc {
        self.token.id()
    }

    /// The view of the acquiring thread right after it took the lock.
    pub closed spec fn acquired_view(self) -> ThreadView {
        self.token@.1
    }

    pub proof fn tracked_resource(tracked &self) -> (tracked res: &R)
        ensures
            *res == self.resource(),
    {
        &self.resource
    }

    pub proof fn tracked_resource_mut(tracked &mut self) -> (tracked res: &mut R)
        ensures
            *res == old(self).resource(),
            *final(res) == final(self).resource(),
            final(self).lock() == old(self).lock(),
            final(self).acquired_view() == old(self).acquired_view(),
    {
        &mut self.resource
    }
}

/// A try-lock that hands a resource `R` over between threads through IRC11 views.
///
/// The flag is a [`PAtomicWeakPtr`] that is null when unlocked. It is never
/// dereferenced.
pub struct RcuWeakLock<R: 'static, P: WeakLockPredicate<R> + 'static> {
    atomic: PAtomicWeakPtr<u8>,
    tracked_state: Tracked<&'static LockInvariant<R, P>>,
}

impl<R: 'static, P: WeakLockPredicate<R> + 'static> RcuWeakLock<R, P> {
    #[verifier::type_invariant]
    closed spec fn type_inv(self) -> bool {
        self.atomic.loc() == self.tracked_state@.constant().0
    }
}

impl<R: 'static, P: WeakLockPredicate<R> + 'static> RcuWeakLock<R, P> {
    /// Identity shared with the guards of this lock.
    pub closed spec fn id(&self) -> Loc {
        self.tracked_state@.constant().1
    }

    /// The client key that [`WeakLockPredicate::inv`] is evaluated with.
    pub closed spec fn key(&self) -> P::Key {
        self.tracked_state@.constant().2
    }

    /// Creates an unlocked lock whose first acquirer observes `resource` as the
    /// caller does now.
    pub fn new(
        Tracked(resource): Tracked<R>,
        Ghost(key): Ghost<P::Key>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (res: Self)
        requires
            P::inv(key, resource),
            old(view)@.contains(P::required_view(resource)),
        ensures
            res.key() == key,
            final(view)@.contains(old(view)@),
    {
        // Start locked: the release store below is then the only unlocked
        // message, so no acquirer can read one that lacks the published view.
        let (atomic, Tracked(mut points_to), Tracked(initial), Ghost(initial_ts)) =
            PAtomicWeakPtr::<u8>::new(core::ptr::NonNull::<u8>::dangling().as_ptr());
        proof {
            let ghost before = view@;
            let tracked previous = *view;
            *view = previous.join(initial);
            ThreadView::join_contains(before, initial@);
            ThreadView::join_comm(before, initial@);
            assert(view@.contains(before));
            assert(view@.contains(initial@));
        }
        // The release store below publishes the view at which the resource was parked.
        let tracked (resource, parked) = ViewAt::new_incl(resource, *view);
        proof {
            *view = parked;
            points_to.get_timestamp_monotonic(view@, initial@);
        }
        let Ghost(stored) = atomic.store(
            core::ptr::null_mut(),
            Ordering::Release,
            Tracked(view),
            Tracked(ReleaseViewSeen::new()),
            Tracked(&mut points_to),
        );
        let tracked (owner, token) = GhostVarAuth::new((stored.timestamp, view@));
        let tracked state = LockState { points_to, owner, available: Some((resource, token)) };
        proof {
            assert(stored.timestamp > initial_ts);
            assert(state.points_to.hist().is_max_timestamp(stored.timestamp));
            assert(view@.contains(old(view)@));
            assert(view@.contains(P::required_view(resource.value())));
        }
        let tracked invariant = AtomicInvariant::new(
            (atomic.loc(), state.owner.id(), key),
            state,
            0,
        );
        Self { atomic, tracked_state: Tracked(tracked_static_ref(invariant)) }
    }

    // Invariant blocks may contain only one atomic instruction, so the field is
    // read outside them.
    fn raw_atomic(&self) -> (res: &PAtomicWeakPtr<u8>)
        ensures
            res.loc() == self.atomic.loc(),
        opens_invariants none
        no_unwind
    {
        &self.atomic
    }

    /// Tries once to take the lock and imports the last release's view on success.
    ///
    /// A failed attempt is relaxed and synchronizes with nothing.
    pub fn try_acquire(&self, Tracked(view): Tracked<&mut ViewSeen>) -> (res: (
        bool,
        Tracked<Option<WeakLockGuard<R>>>,
    ))
        ensures
            final(view)@.contains(old(view)@),
            res.0 == (res.1@ is Some),
            res.1@ matches Some(guard) ==> {
                &&& guard.lock() == self.id()
                &&& P::inv(self.key(), guard.resource())
                &&& final(view)@.contains(P::required_view(guard.resource()))
                &&& guard.acquired_view() == final(view)@
            },
    {
        proof {
            use_type_invariant(self);
        }
        let result;
        let atomic = self.raw_atomic();
        let locked = core::ptr::NonNull::<u8>::dangling().as_ptr();
        let unlocked = core::ptr::null_mut();
        vstd::invariant::open_atomic_invariant!(self.tracked_state.get() => state => {
            let ghost before = state.points_to;
            let update = atomic.compare_exchange(unlocked, locked,
                Ordering::AcqRel, Ordering::Relaxed, Tracked(view),
                Tracked(ReleaseViewSeen::new()), Tracked(&mut state.points_to));
            match update.0 { Ok(_) => {
                let tracked guard;
                proof {
                    assert(before.hist().value(update.2@.load_timestamp).addr() == 0);
                    assert(update.2@.load_timestamp == state.owner@.0);
                    let tracked (resource, mut token) = state.available.tracked_take();
                    state.owner.update(&mut token, (update.2@.load_timestamp + 1, view@));
                    ThreadView::contains_strict_contains(
                        update.2@.store_message_view, update.2@.load_message_view);
                    ThreadView::contains_trans(
                        view@, update.2@.store_message_view, update.2@.load_message_view);
                    ThreadView::contains_trans(
                        view@, update.2@.load_message_view, resource.thread_view());
                    ThreadView::contains_trans(
                        view@, update.2@.load_message_view, P::required_view(resource.value()));
                    let tracked resource = resource.into_inner(*view);
                    guard = WeakLockGuard { resource, token };
                    lemma_append_keeps_unlocked_followed(before.hist(), update.2@.load_timestamp,
                        update.2@.load_timestamp + 1, locked, update.2@.store_message_view);
                }
                result = (true, Tracked(Some(guard)));
            }, Err(_) => {
                result = (false, Tracked(None));
            } }
        });
        result
    }

    /// Returns the guard's resource and publishes the caller's view with it.
    pub fn release(
        &self,
        Tracked(guard): Tracked<WeakLockGuard<R>>,
        Tracked(view): Tracked<&mut ViewSeen>,
    )
        requires
            guard.lock() == self.id(),
            P::inv(self.key(), guard.resource()),
            old(view)@.contains(guard.acquired_view()),
            old(view)@.contains(P::required_view(guard.resource())),
        ensures
            final(view)@.contains(old(view)@),
    {
        proof {
            use_type_invariant(self);
        }
        let atomic = self.raw_atomic();
        let unlocked = core::ptr::null_mut();
        let tracked WeakLockGuard { resource, mut token } = guard;
        // The release store below publishes the view at which the resource was parked.
        let tracked (resource, parked) = ViewAt::new_incl(resource, *view);
        proof {
            *view = parked;
        }
        vstd::invariant::open_atomic_invariant!(self.tracked_state.get() => state => {
            proof {
                state.owner.agree(&token);
                state.points_to.get_timestamp_monotonic(view@, token@.1);
                // The guard's token is unique, so the newest message is a locked one.
                if let Some((_, other)) = &state.available {
                    state.owner.update(&mut token, (other@.0 + 1, other@.1));
                    state.owner.agree(other);
                    assert(false);
                }
            }
            let ghost before = state.points_to;
            let ghost newest = state.owner@.0;
            let Ghost(stored) = atomic.store(unlocked, Ordering::Release,
                Tracked(view), Tracked(ReleaseViewSeen::new()), Tracked(&mut state.points_to));
            proof {
                state.owner.update(&mut token, (stored.timestamp, view@));
                state.available = Some((resource, token));
                lemma_append_keeps_unlocked_followed(before.hist(), newest,
                    stored.timestamp, unlocked, stored.message_view);
            }
        });
    }
}

} // verus!
// Auxiliary lemmas.
verus! {

/// Appending a newer message keeps every older unlocked message followed, as
/// long as the old newest message was locked or the new one directly follows it.
proof fn lemma_append_keeps_unlocked_followed(
    history: AtomicHistory<*mut u8>,
    newest: nat,
    timestamp: nat,
    value: *mut u8,
    message_view: ThreadView,
)
    requires
        history.is_max_timestamp(newest),
        unlocked_is_followed(history, newest),
        newest < timestamp,
        history.value(newest).addr() != 0 || timestamp == newest + 1,
    ensures
        history.insert(timestamp, value, message_view).is_max_timestamp(timestamp),
        unlocked_is_followed(history.insert(timestamp, value, message_view), timestamp),
{
    let next = history.insert(timestamp, value, message_view);
    assert forall|ts: nat|
        next.contains_timestamp(ts) && ts != timestamp && #[trigger] next.value(ts).addr()
            == 0 implies next.contains_timestamp(ts + 1) by {
        assert(history.contains_timestamp(ts));
        assert(history.value(ts) == next.value(ts));
        if ts != newest {
            assert(history.contains_timestamp(ts + 1));
        }
    };
}

} // verus!
