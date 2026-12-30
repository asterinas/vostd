// SPDX-License-Identifier: MPL-2.0
//! Specifications for iterator operations not yet modeled by `vstd`.
use vstd::{
    laws_cmp::obeys_cmp,
    prelude::*,
    std_specs::{cmp::OrdSpec, iter::IteratorSpec},
};

use core::{
    cmp::Ordering,
    iter::{Filter, Skip, StepBy},
    slice::Iter,
};

verus! {

/// Consumes the iterator, returning its first minimum or `None` if empty.
///
/// Audited against Rust 1.100.0 (0ef1bc386), `library/core/src/iter/traits/iterator.rs`:
/// `min` calls `reduce(Ord::min)` and retains the first equal minimum for lawful `Ord`.
/// See <https://doc.rust-lang.org/1.100.0/core/iter/trait.Iterator.html#method.min>.
/// TODO: Upstream this model; remove it when equivalent vstd support is available.
#[verifier::external_trait_specification]
pub trait ExIteratorMin {
    type ExternalTraitSpecificationFor: Iterator;

    type Item;

    fn min(self) -> (ret: Option<Self::Item>) where Self: Sized, Self::Item: Ord
        ensures
            iterator_min_post(self, ret),
    ;
}

/// The postcondition is indirect so the external trait need not depend on its extension.
pub uninterp spec fn iterator_min_post<I, A>(iter: I, ret: Option<A>) -> bool;

/// Connects `Iterator::min` to the prophetic iterator model on successful return.
/// Like vstd's provided-method specs in `std_specs/iter.rs`, this model trusts
/// `obeys_prophetic_iter_laws()` to include consistency of consuming methods with
/// `next`. Constraining the underlying implementations remains a vstd TODO.
/// Membership and ordering guarantees additionally require vstd's comparison laws.
pub broadcast axiom fn axiom_iterator_min_postcondition<
    A: Ord,
    I: Iterator<Item = A> + IteratorSpec,
>(iter: I, ret: Option<A>)
    requires
        iter.obeys_prophetic_iter_laws(),
        #[trigger] iterator_min_post(iter, ret),
    ensures
        iter.produces().all(|p: bool| p),
        ret is None <==> iter.remaining().len() == 0,
        obeys_cmp::<A>() ==> (ret matches Some(least) ==> {
            &&& iter.remaining().contains(least)
            &&& iter.remaining().all(|item: A| least.cmp_spec(&item) != Ordering::Greater)
            &&& exists|j: int|
                0 <= j < iter.remaining().len() && iter.remaining()[j] == least && forall|k: int|
                    0 <= k < j ==> (#[trigger] iter.remaining()[k]).cmp_spec(&least)
                        == Ordering::Greater
        }),
;

/// Consumes the iterator, returning its last maximum or `None` if empty.
///
/// Audited against Rust 1.100.0 (0ef1bc386), `library/core/src/iter/traits/iterator.rs`:
/// `max` calls `reduce(Ord::max)` and retains the last equal maximum for lawful `Ord`.
/// See <https://doc.rust-lang.org/1.100.0/core/iter/trait.Iterator.html#method.max>.
/// TODO: Upstream this model; remove it when equivalent vstd support is available.
#[verifier::external_trait_specification]
pub trait ExIteratorMax {
    type ExternalTraitSpecificationFor: Iterator;

    type Item;

    fn max(self) -> (ret: Option<Self::Item>) where Self: Sized, Self::Item: Ord
        ensures
            iterator_max_post(self, ret),
    ;
}

/// The postcondition is indirect so the external trait need not depend on its extension.
pub uninterp spec fn iterator_max_post<I, A>(iter: I, ret: Option<A>) -> bool;

/// Connects `Iterator::max` to the prophetic iterator model on successful return.
/// Like vstd's provided-method specs in `std_specs/iter.rs`, this model trusts
/// `obeys_prophetic_iter_laws()` to include consistency of consuming methods with
/// `next`. Constraining the underlying implementations remains a vstd TODO.
/// Membership and ordering guarantees additionally require vstd's comparison laws.
pub broadcast axiom fn axiom_iterator_max_postcondition<
    A: Ord,
    I: Iterator<Item = A> + IteratorSpec,
>(iter: I, ret: Option<A>)
    requires
        iter.obeys_prophetic_iter_laws(),
        #[trigger] iterator_max_post(iter, ret),
    ensures
        iter.produces().all(|p: bool| p),
        ret is None <==> iter.remaining().len() == 0,
        obeys_cmp::<A>() ==> (ret matches Some(greatest) ==> {
            &&& iter.remaining().contains(greatest)
            &&& iter.remaining().all(|item: A| greatest.cmp_spec(&item) != Ordering::Less)
            &&& exists|j: int|
                0 <= j < iter.remaining().len() && iter.remaining()[j] == greatest && forall|k: int|

                    j < k < iter.remaining().len() ==> (#[trigger] iter.remaining()[k]).cmp_spec(
                        &greatest,
                    ) == Ordering::Less
        }),
;

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(I)]
pub struct ExStepBy<I>(StepBy<I>);

/// Marks construction of a stride adaptor with a nonzero step.
/// See <https://doc.rust-lang.org/1.100.0/core/iter/trait.Iterator.html#method.step_by>.
///
/// TODO: Upstream this model; remove it when equivalent vstd support is available.
#[verifier::external_trait_specification]
pub trait ExIteratorStepBy {
    type ExternalTraitSpecificationFor: Iterator;

    fn step_by(self, step: usize) -> (ret: StepBy<Self>) where Self: Sized
        requires
            step > 0,
        ensures
            step_by_post(self, step, ret),
    ;
}

pub uninterp spec fn step_by_post<I>(iter: I, step: usize, ret: StepBy<I>) -> bool;

/// Rust 1.100.0 `library/core/src/iter/adapters/step_by.rs` yields the first item and
/// then every second item of this skipped byte slice.
/// See <https://doc.rust-lang.org/1.100.0/core/iter/struct.StepBy.html>.
///
/// TODO: Upstream this model; remove it when equivalent vstd support is available.
pub broadcast axiom fn axiom_step_by_byte_pairs<'a>(
    iter: Skip<Iter<'a, u8>>,
    ret: StepBy<Skip<Iter<'a, u8>>>,
)
    requires
        #[trigger] step_by_post(iter, 2, ret),
        iter.obeys_prophetic_iter_laws(),
    ensures
        ret.obeys_prophetic_iter_laws(),
        ret.remaining().len() == (iter.remaining().len() + 1) / 2,
        ret.produces() == Seq::new(ret.remaining().len(), |i: int| true),
        forall|i: int|
            0 <= i < ret.remaining().len() ==> (#[trigger] ret.remaining()[i]) == iter.remaining()[i
                * 2],
;

/// Consumes the iterator, returning its last maximum according to `compare`, or `None` if empty.
///
/// Audited against Rust 1.100.0 (0ef1bc386), `library/core/src/iter/traits/iterator.rs`:
/// `max_by` calls `reduce(|x, y| if compare(&x, &y) == Ordering::Greater { x } else { y })`
/// and therefore retains the last maximal element for any total-preorder comparator.
/// See <https://doc.rust-lang.org/1.100.0/core/iter/trait.Iterator.html#method.max_by>.
///
/// TODO: Upstream this model to `vstd::std_specs::iter::ExIterator` (relaxing `compare.requires`
/// to yielded pairs once integrated there); remove it when equivalent vstd support is available.
#[verifier::external_trait_specification]
pub trait ExIteratorMaxBy {
    type ExternalTraitSpecificationFor: Iterator;

    type Item;

    fn max_by<F>(self, compare: F) -> (ret: Option<Self::Item>) where
        Self: Sized,
        F: FnMut(&Self::Item, &Self::Item) -> Ordering,

        requires
            forall|x: &Self::Item, y: &Self::Item| #[trigger] compare.requires((x, y)),
        ensures
            iterator_max_by_post(self, compare, ret),
    ;
}

/// The postcondition is indirect so the external trait need not depend on its extension.
pub uninterp spec fn iterator_max_by_post<I, F, A>(iter: I, compare: F, ret: Option<A>) -> bool;

/// Whether `ord` is a lawful total preorder on `elems` and every return value of `compare`
/// on elements of `elems` agrees with `ord`.
#[verifier::opaque]
#[verifier::prophetic]
pub open spec fn comparator_agrees_with_preorder<A, F: FnMut(&A, &A) -> Ordering>(
    elems: Seq<A>,
    compare: F,
    ord: spec_fn(A, A) -> Ordering,
) -> bool {
    &&& forall|i: int, j: int, o: Ordering|
        0 <= i < elems.len() && 0 <= j < elems.len() && #[trigger] compare.ensures(
            (&elems[i], &elems[j]),
            o,
        ) ==> o == ord(elems[i], elems[j])
    &&& forall|i: int|
        0 <= i < elems.len() ==> #[trigger] ord(elems[i], elems[i]) == Ordering::Equal
    &&& forall|i: int, j: int|
        0 <= i < elems.len() && 0 <= j < elems.len() ==> (#[trigger] ord(elems[i], elems[j])
            == Ordering::Greater <==> ord(elems[j], elems[i]) == Ordering::Less)
    &&& forall|i: int, j: int, k: int|
        0 <= i < elems.len() && 0 <= j < elems.len() && 0 <= k < elems.len() && #[trigger] ord(
            elems[i],
            elems[j],
        ) != Ordering::Less && #[trigger] ord(elems[j], elems[k]) != Ordering::Less ==> ord(
            elems[i],
            elems[k],
        ) != Ordering::Less
}

/// Connects `Iterator::max_by` to the prophetic iterator model on successful return.
/// Like `axiom_iterator_max_postcondition`, this trusts `obeys_prophetic_iter_laws()`
/// for consistency of consuming methods with `next`. Ordering optimality additionally
/// requires `comparator_agrees_with_preorder`.
/// Limited to two filters over a slice iterator: their Rust 1.100 `fold` and `try_fold`
/// implementations agree with `next`, and neither iterator overrides `max_by` or `reduce`.
pub broadcast axiom fn axiom_iterator_max_by_postcondition<
    'a,
    A,
    P1: FnMut(&&'a A) -> bool,
    P2: FnMut(&&'a A) -> bool,
    F: FnMut(&&'a A, &&'a A) -> Ordering,
>(iter: Filter<Filter<Iter<'a, A>, P1>, P2>, compare: F, ret: Option<&'a A>)
    requires
        iter.obeys_prophetic_iter_laws(),
        #[trigger] iterator_max_by_post(iter, compare, ret),
    ensures
        iter.produces().all(|p: bool| p),
        ret is None ==> iter.remaining().len() == 0,
        ret matches Some(greatest) ==> {
            &&& iter.remaining().contains(greatest)
            &&& forall|ord: spec_fn(&'a A, &'a A) -> Ordering| #[trigger]
                comparator_agrees_with_preorder(iter.remaining(), compare, ord) ==> {
                    &&& iter.remaining().all(|item: &'a A| ord(greatest, item) != Ordering::Less)
                    &&& exists|j: int|
                        0 <= j < iter.remaining().len() && iter.remaining()[j] == greatest
                            && forall|k: int|
                            j < k < iter.remaining().len() ==> ord(
                                greatest,
                                #[trigger] iter.remaining()[k],
                            ) == Ordering::Greater
                }
        },
;

} // verus!
