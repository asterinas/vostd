use vstd::{
    laws_eq::obeys_concrete_eq,
    prelude::*,
    std_specs::cmp::{PartialOrdIs, PartialOrdSpec},
};

use core::ops::{Range, RangeInclusive};

verus! {

/// Rust derives `PartialEq` for `Range` by comparing its start and end fields
/// (Rust 1.100.0, `library/core/src/ops/range.rs`).
pub axiom fn axiom_range_obeys_concrete_eq<T: PartialEq>()
    requires
        obeys_concrete_eq::<T>(),
    ensures
        obeys_concrete_eq::<Range<T>>(),
;

/// `Range::clone` clones each field via `Idx::clone`.
pub assume_specification<Idx: Clone>[ Range::<Idx>::clone ](range: &Range<Idx>) -> (res: Range<Idx>)
    ensures
        cloned::<Idx>(range.start, res.start),
        cloned::<Idx>(range.end, res.end),
;

/// See [`Range::is_empty`](https://doc.rust-lang.org/std/ops/struct.Range.html#method.is_empty).
pub assume_specification<Idx: PartialOrd<Idx>>[ Range::<Idx>::is_empty ](r: &Range<Idx>) -> (res:
    bool) where Idx: PartialOrd<Idx>
    ensures
        <Idx as PartialOrdSpec<Idx>>::obeys_partial_cmp_spec() ==> res == !r.start.is_lt(&r.end),
;

pub assume_specification<Idx>[ RangeInclusive::start ](r: &RangeInclusive<Idx>) -> (ret: &Idx)
    ensures
        *ret == r@.start,
    no_unwind
;

pub assume_specification<Idx>[ RangeInclusive::end ](r: &RangeInclusive<Idx>) -> (ret: &Idx)
    ensures
        *ret == r@.end,
    no_unwind
;

} // verus!
