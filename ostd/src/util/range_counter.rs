// SPDX-License-Identifier: MPL-2.0
//! A data structure that tracks a contiguous range of counters.
// TODO: A segment tree can optimize every operations to `O(log(range size))`.
// We just keep it simple for now, since it should just be used for small
// ranges like DMA and I/O memory.
use vstd::{
    prelude::*,
    std_specs::{btree::btree_map_wf, iter::IteratorSpec},
};
use vstd_extra::ownership::Inv;

use alloc::{collections::btree_map::BTreeMap, vec::Vec};
use core::ops::Range;

/// A contiguous range of counters.
#[verus_verify]
pub(crate) struct RangeCounter {
    counters: BTreeMap<usize, usize>,
}

#[verus_verify]
impl RangeCounter {
    /// Creates a new [`RangeCounter`].
    ///
    /// The default value for all counters is zero.
    #[verus_spec(ret => ensures ret.inv(), forall|i: usize| #[trigger] ret.count(i) == 0)]
    pub(crate) const fn new() -> Self {
        Self {
            counters: BTreeMap::new(),
        }
    }

    /// Returns the counter at the index.
    /* #[cfg(ktest)] */
    #[verifier::allow_in_spec]
    #[verus_spec(requires self.inv(), returns self.count(index))]
    pub(crate) fn get(&self, index: usize) -> usize {
        self.counters.get(&index).cloned().unwrap_or(0)
    }

    /// Adds one new count for all counters in the range.
    ///
    /// Returns ranges that the counter has updated from zero to one.
    ///
    /// # Panics
    ///
    /// Panics if the range has a negative size.
    #[verus_spec(ret =>
        requires
            old(self).inv(),
            range.start <= range.end,
            range.remaining().all(|i: usize| old(self).get(i) < usize::MAX),
        ensures
            final(self).inv(),
            forall|i: usize| #[trigger] final(self).count(i) == (if range.start <= i < range.end {
                old(self).count(i) + 1
            } else { old(self).count(i) as int }),
            ret.obeys_prophetic_iter_laws(),
            ret.decrease() is Some,
            ret.produces() == Seq::new(ret.remaining().len(), |_: int| true),
            ret.remaining() == {
                let (runs, pending) = scan_runs(|i| old(self).get(i), 0, range.start, range.end);
                finish_run(runs, pending, range.end)
            },
    )]
    pub(crate) fn add(&mut self, range: &Range<usize>) -> impl Iterator<Item = Range<usize>> {
        assert!(range.start <= range.end);
        let mut updated_ranges = Vec::new();
        let mut reported_end = range.start;

        #[verus_spec(iter =>
            invariant
                range.remaining().all(|i: usize| old(self).get(i) < usize::MAX),
                self.inv(),
                forall|k: usize| self.count(k) ==
                    (if range.start <= k < range.start + iter.index() {
                        #[trigger] old(self).count(k) + 1
                    } else { old(self).count(k) as int }),
                (updated_ranges@, reported_end) == scan_runs(|k| old(self).get(k),
                    0, range.start, (range.start + iter.index()) as usize),
        )]
        for i in range.clone() {
            proof! {
                assert(i == range.start + iter.index());
                assert((range.start..(i + 1) as usize).remaining().drop_last() == (range.start..i).remaining());
                assert(self.count(i) == old(self).count(i));
            }
            let counter = self.counters.entry(i).or_insert(0);
            if *counter != 0 {
                if reported_end < i {
                    updated_ranges.push(reported_end..i);
                }
                reported_end = i + 1;
            }
            *counter += 1;
        }
        if reported_end < range.end {
            updated_ranges.push(reported_end..range.end);
        }

        updated_ranges.into_iter()
    }

    /// Removes one count for all counters in the range.
    ///
    /// Returns ranges that the counter has updated from one to zero.
    ///
    /// # Panics
    ///
    /// Panics if
    ///  - the range has a negative size, or
    ///  - the range contains a counter that is already zero.
    #[verus_spec(ret =>
        requires
            old(self).inv(),
            range.start <= range.end,
            range.remaining().all(|i: usize| old(self).get(i) > 0),
        ensures
            final(self).inv(),
            forall|i: usize| #[trigger] final(self).count(i) == (if range.start <= i < range.end {
                old(self).count(i) - 1
            } else { old(self).count(i) as int }),
            ret.obeys_prophetic_iter_laws(),
            ret.decrease() is Some,
            ret.produces() == Seq::new(ret.remaining().len(), |_: int| true),
            ret.remaining() == {
                let (runs, pending) = scan_runs(|i| old(self).get(i), 1, range.start, range.end);
                finish_run(runs, pending, range.end)
            },
    )]
    pub(crate) fn remove(&mut self, range: &Range<usize>) -> impl Iterator<Item = Range<usize>> {
        assert!(range.start <= range.end);
        let mut updated_ranges = Vec::new();
        let mut reported_end = range.start;

        #[verus_spec(iter =>
            invariant
                range.remaining().all(|i: usize| old(self).get(i) > 0),
                self.inv(),
                forall|k: usize| self.count(k) ==
                    (if range.start <= k < range.start + iter.index() {
                        #[trigger] old(self).count(k) - 1
                    } else { old(self).count(k) as int }),
                (updated_ranges@, reported_end) == scan_runs(|k| old(self).get(k),
                    1, range.start, (range.start + iter.index()) as usize),
        )]
        for i in range.clone() {
            proof! {
                assert(i == range.start + iter.index());
                assert((range.start..(i + 1) as usize).remaining().drop_last() == (range.start..i).remaining());
                assert(self.count(i) == old(self).count(i));
            }
            let counter = self.counters.get_mut(&i).expect("Removing a zero counter");
            if *counter > 1 {
                if reported_end < i {
                    updated_ranges.push(reported_end..i);
                }
                reported_end = i + 1;
            }
            *counter -= 1;
            if *counter == 0 {
                self.counters.remove(&i);
            }
        }
        if reported_end < range.end {
            updated_ranges.push(reported_end..range.end);
        }

        updated_ranges.into_iter()
    }
}

/* #[cfg(ktest)] */
mod test {
    use alloc::vec;
    use vstd::laws_eq::obeys_concrete_eq;
    use vstd_extra::external::range::axiom_range_obeys_concrete_eq;

    use super::*;
    /* use crate::prelude::*; */

    /// A macro to check counter values for multiple ranges.
    ///
    /// # Examples
    ///
    /// ```ignore
    /// check_counter_values!(counter, [15..20, 1], [20..30, 2], [30..35, 1])
    /// ```
    macro_rules! check_counter_values {
        ($counter:expr, $([$range:expr, $expected:expr]),* $(,)?) => {
            $(
                verus_exec_expr! {
                    #[verifier::loop_isolation(false)]
                    for i in $range {
                        assert_eq!($counter.get(i), $expected,
                            "Counter at index {} should be {}, but got {}",
                            i, $expected, $counter.get(i));
                    }
                }
            )*
        };
    }

    /* #[ktest] */
    #[verus_verify]
    fn add_remove_range() {
        proof! {
            axiom_range_obeys_concrete_eq::<usize>();
            reveal(obeys_concrete_eq);
            reveal_with_fuel(Seq::fold_left, 6);
        }
        let mut counter = RangeCounter::new();
        let range = 0..5;

        assert_eq!(counter.add(&range).collect::<Vec<_>>(), vec![range.clone()]);
        check_counter_values!(counter, [range.clone(), 1]);

        assert_eq!(
            counter.remove(&range).collect::<Vec<_>>(),
            vec![range.clone()]
        );
        check_counter_values!(counter, [range, 0]);
    }

    /* #[ktest] */
    #[verus_verify]
    fn add_remove_overlapping_beginning() {
        proof! {
            axiom_range_obeys_concrete_eq::<usize>();
            reveal(obeys_concrete_eq);
            reveal_with_fuel(Seq::fold_left, 11);
        }
        let mut counter = RangeCounter::new();
        let range1 = 10..15;
        let range2 = 3..13;

        assert_eq!(
            counter.add(&range1).collect::<Vec<_>>(),
            vec![range1.clone()]
        );
        assert_eq!(counter.add(&range2).collect::<Vec<_>>(), vec![3..10]);

        check_counter_values!(counter, [3..10, 1], [10..13, 2], [13..15, 1]);

        assert_eq!(counter.remove(&range2).collect::<Vec<_>>(), vec![3..10]);

        check_counter_values!(counter, [3..10, 0], [10..13, 1], [13..15, 1]);
    }

    /* #[ktest] */
    #[verus_verify]
    fn add_remove_overlapping_end() {
        proof! {
            axiom_range_obeys_concrete_eq::<usize>();
            reveal(obeys_concrete_eq);
            reveal_with_fuel(Seq::fold_left, 7);
        }
        let mut counter = RangeCounter::new();
        let range1 = 10..15;
        let range2 = 12..18;

        assert_eq!(
            counter.add(&range1).collect::<Vec<_>>(),
            vec![range1.clone()]
        );
        assert_eq!(counter.add(&range2).collect::<Vec<_>>(), vec![15..18]);

        check_counter_values!(counter, [10..12, 1], [12..15, 2], [15..18, 1]);

        assert_eq!(counter.remove(&range2).collect::<Vec<_>>(), vec![15..18]);

        check_counter_values!(counter, [10..12, 1], [12..15, 1], [15..18, 0]);
    }

    /* #[ktest] */
    #[verus_verify]
    fn add_remove_covering() {
        proof! {
            axiom_range_obeys_concrete_eq::<usize>();
            reveal(obeys_concrete_eq);
            reveal_with_fuel(Seq::fold_left, 21);
        }
        let mut counter = RangeCounter::new();
        let range1 = 20..30;
        let range2 = 15..35;

        assert_eq!(
            counter.add(&range1).collect::<Vec<_>>(),
            vec![range1.clone()]
        );
        assert_eq!(
            counter.add(&range2).collect::<Vec<_>>(),
            vec![15..20, 30..35]
        );

        check_counter_values!(counter, [15..20, 1], [20..30, 2], [30..35, 1]);

        assert_eq!(
            counter.remove(&range2).collect::<Vec<_>>(),
            vec![15..20, 30..35]
        );

        check_counter_values!(counter, [15..20, 0], [20..30, 1], [30..35, 0]);
    }

    /* #[ktest] */
    #[verus_verify]
    fn add_remove_partial_overlap() {
        proof! {
            axiom_range_obeys_concrete_eq::<usize>();
            reveal(obeys_concrete_eq);
            reveal_with_fuel(Seq::fold_left, 11);
        }
        let mut counter = RangeCounter::new();
        let range1 = 5..15;
        let range2 = 10..20;
        let remove_range = 8..12;

        assert_eq!(
            counter.add(&range1).collect::<Vec<_>>(),
            vec![range1.clone()]
        );
        assert_eq!(counter.add(&range2).collect::<Vec<_>>(), vec![15..20]);

        check_counter_values!(counter, [5..10, 1], [10..15, 2], [15..20, 1]);

        assert_eq!(
            counter.remove(&remove_range).collect::<Vec<_>>(),
            vec![8..10]
        );

        check_counter_values!(
            counter,
            [5..8, 1],
            [8..10, 0],
            [10..12, 1],
            [12..15, 2],
            [15..20, 1]
        );
    }
}

verus! {

impl RangeCounter {
    pub(crate) closed spec fn count(&self, index: usize) -> usize {
        self.counters@.get(index).unwrap_or(0)
    }
}

/// Flush the pending nonempty run at a boundary.
pub(crate) open spec fn finish_run(runs: Seq<Range<usize>>, start: usize, end: usize) -> Seq<
    Range<usize>,
> {
    if start < end {
        runs.push(start..end)
    } else {
        runs
    }
}

/// Completed runs and the start of the pending run in the scanned prefix.
/// A position belongs to a run exactly when its old count equals `threshold`.
pub(crate) open spec fn scan_runs(
    count: spec_fn(usize) -> usize,
    threshold: usize,
    start: usize,
    end: usize,
) -> (Seq<Range<usize>>, usize) {
    (start..end).remaining().fold_left(
        (Seq::empty(), start),
        |state: (Seq<Range<usize>>, usize), i: usize|
            {
                if count(i) == threshold {
                    state
                } else {
                    (finish_run(state.0, state.1, i), (i + 1) as usize)
                }
            },
    )
}

impl Inv for RangeCounter {
    closed spec fn inv(self) -> bool {
        btree_map_wf(&self.counters)
    }
}

} // verus!
