// SPDX-License-Identifier: MPL-2.0
use vstd::{
    laws_cmp::{
        obeys_cmp, obeys_cmp_ord, obeys_cmp_partial_ord, obeys_partial_cmp_spec_properties,
    },
    laws_eq::obeys_eq_spec_properties,
    prelude::*,
    set_lib::{FiniteRange, range_set_properties},
    std_specs::{
        cmp::PartialOrdIs,
        iter::{IteratorSpec, filter_keep, filter_post, filter_postcondition},
    },
};
use vstd_extra::{
    external::{cmp::*, iter::*, range::*},
    range::{
        RangeExtraFns, finite_range_matches_ord, lemma_seq_range_union_contains, seq_range_union,
    },
};

use core::ops::Range;

/// Calculates the [difference] of two [`Range`]s, i.e., `a - b`.
///
/// This method will return 0, 1, or 2 ranges. All returned ranges are
/// guaranteed to be non-empty and non-overlapping. The returned ranges
/// will be sorted in ascending order.
///
/// [difference]: https://en.wikipedia.org/wiki/Set_(mathematics)#Set_difference
#[verus_verify(spinoff_prover, rlimit(50))]
#[verus_spec(ret =>
    requires
        obeys_cmp::<T>(),
        finite_range_matches_ord::<T>(),
        forall |x: T, y: T| #[trigger] cloned::<T>(x,y) ==> x == y,
    ensures
        ret.obeys_prophetic_iter_laws(),
        ret.produces().all(|p: bool| p) ==> {
            &&& ret.remaining() == range_difference_spec(*a, *b)
            &&& ret.remaining().len() <= 2
            &&& ret.remaining().all(
                |range: Range<T>| range.start.is_lt(&range.end),
            )
            &&& forall|i: int|
                0 <= i < ret.remaining().len() - 1 ==> (
                #[trigger] ret.remaining()[i]).end.is_le(&ret.remaining()[i + 1].start)
            &&& seq_range_union(ret.remaining()) == a.view_set().difference(b.view_set())
        },
)]
pub(crate) fn range_difference<T: Ord + Copy + FiniteRange>(
    a: &Range<T>,
    b: &Range<T>,
) -> impl Iterator<Item = Range<T>> + use<T> {
    use core::cmp::{max, min};

    proof! {
        reveal(obeys_cmp_partial_ord);
        reveal(obeys_cmp_ord);
        reveal(obeys_partial_cmp_spec_properties);
        reveal_with_fuel(Seq::filter_index, 3);
    }
    let r = if b.is_empty() {
        [a.clone(), b.clone()]
    } else {
        [a.start..min(a.end, b.start), max(a.start, b.end)..a.end]
    };

    // Original execution: `r.into_iter().filter(|v| !v.is_empty())`.
    // Name the operands to instantiate `filter_postcondition` explicitly.
    let iter = r.into_iter();
    let pred = #[verus_spec(keep: bool =>
        ensures
            keep == v.start.is_lt(&v.end),
    )]
    |v: &Range<T>| !v.is_empty();
    proof! {
        lemma_range_difference_set(*a, *b);
        assert forall|ret: core::iter::Filter<_, _>|
            #[trigger] filter_post(iter, pred, ret) implies {
                &&& ret.obeys_prophetic_iter_laws()
                &&& ret.produces().all(|p: bool| p) ==>
                    ret.remaining() == range_difference_spec(*a, *b)
            } by {
            filter_postcondition(iter, pred, ret);
            lemma_filter_laws(iter, pred, ret);
        }
    }
    iter.filter(pred)
}

/// Calculates the intersection of two [`Range`]s.
#[cfg(all(target_arch = "x86_64", feature = "cvm_guest"))]
#[verus_spec(
    requires
        obeys_cmp::<T>(),
    returns {
        let start = spec_ord_max(a.start, b.start);
        let end = spec_ord_min(a.end, b.end);
        if start.is_lt(&end) {
            Some(Range { start, end })
        } else {
            None
        }
    },
)]
pub(crate) fn range_intersection<T: Ord + Copy>(a: &Range<T>, b: &Range<T>) -> Option<Range<T>> {
    proof! {
        reveal(obeys_cmp_partial_ord);
        reveal(obeys_cmp_ord);
    }
    let start = a.start.max(b.start);
    let end = a.end.min(b.end);
    /* vstd does not specify `bool::then_some`.
     * Origin Rust: (start < end).then_some(start..end)
     */
    if start < end { Some(start..end) } else { None }
}

verus! {

/// Operational spec of `range_difference`.
pub open spec fn range_difference_spec<T: Ord>(a: Range<T>, b: Range<T>) -> Seq<Range<T>> {
    let left = if !b.start.is_lt(&b.end) {
        a
    } else {
        Range { start: a.start, end: spec_ord_min(a.end, b.start) }
    };
    let right = if !b.start.is_lt(&b.end) {
        b
    } else {
        Range { start: spec_ord_max(a.start, b.end), end: a.end }
    };
    if left.start.is_lt(&left.end) {
        if right.start.is_lt(&right.end) {
            seq![left, right]
        } else {
            seq![left]
        }
    } else if right.start.is_lt(&right.end) {
        seq![right]
    } else {
        Seq::empty()
    }
}

pub(crate) proof fn lemma_range_difference_set<T: FiniteRange + Ord>(a: Range<T>, b: Range<T>)
    requires
        obeys_cmp::<T>(),
        finite_range_matches_ord::<T>(),
    ensures
        seq_range_union(range_difference_spec(a, b)) == a.view_set().difference(b.view_set()),
{
    broadcast use range_set_properties;

    reveal(obeys_partial_cmp_spec_properties);
    reveal(obeys_cmp_ord);
    reveal(obeys_eq_spec_properties);
    let s = range_difference_spec(a, b);
    assert forall|x: T| #[trigger]
        seq_range_union(s).contains(x) <==> ((s.len() >= 1 && s[0].view_set().contains(x)) || (
        s.len() == 2 && s[1].view_set().contains(x))) by {
        lemma_seq_range_union_contains(s, x);
        let pred = |r: Range<T>| r.view_set().contains(x);
        if s.any(pred) {
            let i = choose|i: int| #![auto] 0 <= i < s.len() && pred(s[i]);
            assert(i == 0 || i == 1);
        }
    }
    assert forall|x: T|
        #![trigger a.view_set().contains(x)]
        seq_range_union(s).contains(x) <==> a.view_set().difference(b.view_set()).contains(x) by {}
}

proof fn lemma_filter_laws<I: Iterator, P: FnMut(&I::Item) -> bool>(
    iter: I,
    pred: P,
    ret: core::iter::Filter<I, P>,
)
    requires
        iter.obeys_prophetic_iter_laws(),
        filter_post(iter, pred, ret),
    ensures
        ret.obeys_prophetic_iter_laws(),
{
    filter_postcondition(iter, pred, ret);
}

} // verus!
#[cfg(ktest)]
#[expect(clippy::single_range_in_vec_init)]
mod test {
    use super::*;
    use crate::prelude::ktest;

    #[track_caller]
    fn assert_range_difference<const N: usize>(
        a: Range<usize>,
        b: Range<usize>,
        expected: [Range<usize>; N],
    ) {
        let mut res = range_difference(&a, &b);
        expected
            .into_iter()
            .for_each(|val| assert_eq!(res.next(), Some(val)));
        assert!(res.next().is_none());
    }

    #[ktest]
    fn range_difference_contained() {
        assert_range_difference(0..10, 3..7, [0..3, 7..10]);
    }
    #[ktest]
    fn range_difference_all_same() {
        assert_range_difference(0..10, 0..10, []);
    }
    #[ktest]
    fn range_difference_left_same() {
        assert_range_difference(0..10, 0..5, [5..10]);
    }
    #[ktest]
    fn range_difference_right_same() {
        assert_range_difference(0..10, 5..10, [0..5]);
    }
    #[ktest]
    fn range_difference_b_empty() {
        assert_range_difference(0..10, 0..0, [0..10]);
    }
    #[ktest]
    fn range_difference_a_empty() {
        assert_range_difference(0..0, 0..10, []);
    }
    #[ktest]
    fn range_difference_all_empty() {
        assert_range_difference(0..0, 0..0, []);
    }
    #[ktest]
    fn range_difference_left_intersected() {
        assert_range_difference(5..10, 0..6, [6..10]);
    }
    #[ktest]
    fn range_difference_right_intersected() {
        assert_range_difference(5..10, 6..12, [5..6]);
    }
}

#[cfg(all(target_arch = "x86_64", feature = "cvm_guest"))]
/* #[cfg(ktest)] */
mod range_intersection_tests {
    use vstd::{laws_eq::obeys_concrete_eq, prelude::*};
    use vstd_extra::external::range::axiom_range_obeys_concrete_eq;

    use super::range_intersection;

    /* #[ktest] */
    #[verus_verify]
    fn range_intersection_overlapping() {
        proof! {
            axiom_range_obeys_concrete_eq::<i32>();
            reveal(obeys_concrete_eq);
        }
        assert_eq!(range_intersection(&(0..10), &(5..15)), Some(5..10));
    }
    /* #[ktest] */
    #[verus_verify]
    fn range_intersection_contained() {
        proof! {
            axiom_range_obeys_concrete_eq::<i32>();
            reveal(obeys_concrete_eq);
        }
        assert_eq!(range_intersection(&(0..10), &(3..7)), Some(3..7));
    }
    /* #[ktest] */
    #[verus_verify]
    fn range_intersection_disjoint() {
        proof! {
            axiom_range_obeys_concrete_eq::<i32>();
            reveal(obeys_concrete_eq);
        }
        assert_eq!(range_intersection(&(0..5), &(5..10)), None);
        assert_eq!(range_intersection(&(6..10), &(0..5)), None);
    }
    /* #[ktest] */
    #[verus_verify]
    fn range_intersection_empty() {
        proof! {
            axiom_range_obeys_concrete_eq::<i32>();
            reveal(obeys_concrete_eq);
        }
        assert_eq!(range_intersection(&(3..3), &(0..10)), None);
        assert_eq!(range_intersection(&(0..10), &(3..3)), None);
    }
}
