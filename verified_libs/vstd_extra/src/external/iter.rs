// SPDX-License-Identifier: MPL-2.0
//! Specifications for iterator operations not yet modeled by `vstd`.
use core::{
    cmp::Ordering,
    iter::{Map, Skip, StepBy, Sum},
    slice::Iter,
};
use vstd::{
    laws_cmp::obeys_cmp,
    prelude::*,
    std_specs::{
        cmp::OrdSpec,
        iter::{IteratorSpec, map_fun, map_iter},
    },
};

verus! {

#[verifier::external_trait_specification]
pub trait ExSum<A>: Sized {
    type ExternalTraitSpecificationFor: Sum<A>;
}

#[verifier::external_trait_specification]
pub trait ExIteratorSum {
    type ExternalTraitSpecificationFor: Iterator;

    type Item;

    fn sum<S>(self) -> (ret: S) where Self: Sized, S: Sum<Self::Item>
        requires
            iterator_sum_requires::<Self, S>(self),
        ensures
            iterator_sum_post(self, ret),
    ;
}

pub uninterp spec fn iterator_sum_requires<I, S>(iter: I) -> bool;

pub uninterp spec fn iterator_sum_post<I, S>(iter: I, ret: S) -> bool;

/// Rust 1.100.0 (`0ef1bc386`): `Iterator::sum` delegates to `usize::sum`.
/// The latter folds from zero in `iter/traits/accum.rs`; `Map::fold` applies the
/// closure once per slice element in order (`iter/adapters/map.rs`). For a
/// nonoverflowing sum the result is identical with or without overflow checks.
/// Every mapped value is a `usize`, so bounding the total bounds every prefix.
pub axiom fn axiom_sum_mapped_slice<'a, T, F: FnMut(&'a T) -> usize>(
    iter: Map<Iter<'a, T>, F>,
    value: spec_fn(&'a T) -> usize,
)
    requires
        map_iter(iter).obeys_prophetic_iter_laws(),
        map_iter(iter).remaining().all(
            |item: &'a T|
                map_fun(iter).requires((item,)) && forall|result: usize| #[trigger]
                    map_fun(iter).ensures((item,), result) ==> result == value(item),
        ),
        sum_usize_seq(map_iter(iter).remaining().map_values(value)) <= usize::MAX,
    ensures
        iterator_sum_requires::<Map<Iter<'a, T>, F>, usize>(iter),
        forall|ret: usize| #[trigger]
            iterator_sum_post(iter, ret) ==> ret == sum_usize_seq(
                map_iter(iter).remaining().map_values(value),
            ),
;

pub open spec fn sum_usize_seq(values: Seq<usize>) -> int {
    values.fold_left(0int, |sum: int, value: usize| sum + value)
}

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

/// Verus proxy for the standard library's array `IntoIter`.
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct ExArrayIntoIter<T, const N: usize>(core::array::IntoIter<T, N>);

/// The array iterator yields the array view from left to right and terminates.
/// See [`array::into_iter`](https://doc.rust-lang.org/std/primitive.array.html#method.into_iter).
pub assume_specification<T, const N: usize>[ <[T; N] as IntoIterator>::into_iter ](
    array: [T; N],
) -> (iter: <[T; N] as IntoIterator>::IntoIter)
    ensures
        IteratorSpec::obeys_prophetic_iter_laws(&iter),
        IteratorSpec::produces(&iter) == Seq::new(N as nat, |i: int| true),
        IteratorSpec::remaining(&iter) == array@,
        IteratorSpec::decrease(&iter) == Some(N as nat),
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

} // verus!
