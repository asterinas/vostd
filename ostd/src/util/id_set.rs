// SPDX-License-Identifier: MPL-2.0
//! A fixed-size set of unique IDs.
//!
//! This module introduces two abstract data collection types.
//! The first one is [`IdSet<I>`],
//! a set that contains at most `I::cardinality()` items,
//! each of which represents a unique ID of type `I`.
//! The second one is [`AtomicIdSet<I>`],
//! the atomic version of `IdSet<I>`.
//!
//! The type parameter `I` implements the [`Id`] trait,
//! which abstracts any ID type whose instances
//! can be 1:1 mapped to the integers from 0 to `Id::cardinality()` (exclusive).
//! The ID type is required to implement `Into<u32>` and `TryFrom<u32>`.
//!
//! One use case of `IdSet<I>` inside OSTD is
//! to implement a set of CPU IDs.
//! [`crate::cpu::CpuSet`] has been simply defined
//! as a type alias for `IdSet<CpuId>`.
use vstd::{
    arithmetic::{
        div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse},
        power::pow,
        power2::{lemma_pow2_unfold, pow2},
    },
    atomic_ghost::{AtomicInvariantPredicate, AtomicU64, atomic_with_ghost},
    prelude::*,
    set::group_set_lemmas,
    set_lib::{lemma_set_disjoint_lens, range_set_properties},
    std_specs::{
        bits::{axiom_u64_count_ones, axiom_u64_trailing_zeros, nat_count_ones},
        cmp::PartialEqSpec,
        convert::{FromSpecImpl, IntoSpec},
        iter::{FromIteratorSpec, IteratorSpec, map_iter, map_postcondition},
    },
};
use vstd_extra::{
    bits::{group_u64_bit_algebra, lemma_u64_and_zero, u64_bit_is_set},
    external::{
        iter::{axiom_sum_mapped_slice, sum_usize_seq},
        smallvec::{
            axiom_smallvec_array_size_of_array, axiom_smallvec_from_iter_ensures,
            group_smallvec_models, obeys_smallvec_array, smallvec_view,
        },
    },
    ownership::Inv,
};

use core::{
    fmt::Debug,
    marker::PhantomData,
    ops::{Bound, Range, RangeFrom, RangeFull, RangeTo, RangeToInclusive},
    //sync::atomic::{AtomicU64, Ordering},
};

use bitvec::{order::Lsb0, view::BitView};
use smallvec::SmallVec;

use crate::const_assert;

verus! {

/// A trait to abstract an ID type.
///
/// # Safety
///
/// There must be a 1:1 mapping between this ID type and
/// the integers from 0 to `Self::cardinality()` (exclusive).
/// This implies that the implementation must ensure that
/// if one invokes `Into::<u32>::into()` for an `Id` value,
/// then the returned integer always falls within `0..Id::cardinality()`.
/// Furthermore, the implementation must ensure that
/// for any `id_value` of type `MyId: Id`,
/// the following assertion always succeed
///
/// ```rust
/// assert!(id_value == MyId::new(id_value.into()));
/// ```
///
/// There are also constraints on the implementation of `self::cardinality`.
/// For one thing, the cardinality of the ID type must not change, i.e.,
/// different calls to `self::cardinality` return the same value.
/// In addition, the value of a cardinality must be greater than zero.
#[verus_verify]
pub unsafe trait Id: Copy + Clone + Debug + Eq + Into<u32> + PartialEq {
    spec fn cardinality_spec() -> u32;

    /// Creates an ID instance given a raw ID number.
    ///
    /// # Panics
    ///
    /// The given number must be less than `Self::cardinality()`.
    /// Otherwise, this method would panic.
    fn new(raw_id: u32) -> (ret: Self)
        requires
            raw_id < Self::cardinality(),
        ensures
            ret.into_spec() == raw_id,
    {
        assert!(raw_id < Self::cardinality());
        // SAFETY: The raw ID is a valid one.
        unsafe { Self::new_unchecked(raw_id) }
    }

    /// Creates an ID instance given a raw ID number.
    ///
    /// # Safety
    ///
    /// The given number must be less than `Self::cardinality()`.
    unsafe fn new_unchecked(raw_id: u32) -> (ret: Self)
        requires
            raw_id < Self::cardinality(),
        ensures
            ret.into_spec() == raw_id,
    ;

    /// The number of unique IDs representable by this type.
    #[verifier::when_used_as_spec(cardinality_spec)]
    fn cardinality() -> (ret: u32)
        ensures
            ret > 0,
        returns
            Self::cardinality_spec(),
    ;

    /// Returns an [`usize`] from the [`Id`]'s corresponding [`u32`].
    fn as_usize(self) -> usize
        returns
            self.into_spec() as usize,
    {
        proof {
            self.lemma_id_requirements();
        }
        Into::<u32>::into(self) as usize
    }

    /// Establishes the raw-number bounds and equality requirements for this ID.
    proof fn lemma_id_requirements(self)
        ensures
            Self::obeys_into_spec(),
            self.into_spec() < Self::cardinality(),
            Self::obeys_eq_spec(),
            forall|other: Self|
                self.into_spec() == other.into_spec() ==> #[trigger] self.eq_spec(&other),
    ;
}

} // verus!
/// A set of IDs.
///
/// # Examples
///
/// Assume that you have a type named `MyId`,
/// which represents a set of IDs from 0 to 10 (exclusive).
///
/// ```
/// #[derive(Clone, Copy, Debug, Eq, PartialEq)]
/// pub struct MyId(u32);
///
/// // SAFETY: `MyId` maintains the 1:1 mapping invariant for 0..10.
/// unsafe impl Id for MyId {
///     fn new_unchecked(raw_id: u32) -> Self { Self(raw_id) }
///     fn cardinality() -> u32 { 10 } // Fixed cardinality for this example
/// }
/// impl From<MyId> for u32 { fn from(id: MyId) -> u32 { id.0 } }
/// ```
///
/// Now you can use `IdSet<MyId>` as a container for `MyID`s.
///
/// ```
/// let mut my_id_set: IdSet<MyId> = IdSet::new_empty();
///
/// let id0 = MyId::new(0);
/// my_id_set.add(id0);
/// assert!(my_id_set.contains(id0));
/// assert_eq!(my_id_set.count(), 1);
///
/// let id5 = MyId::new(5);
/// my_id_set.add(id5);
/// assert!(my_id_set.contains(id5));
/// assert_eq!(my_id_set.count(), 2);
///
/// my_id_set.remove(id0);
/// assert!(!my_id_set.contains(id0));
/// assert_eq!(my_id_set.count(), 1);
///
/// let full_set = IdSet::<MyId>::new_full();
/// assert_eq!(full_set.count(), 10);
/// assert!(full_set.contains(MyId::new(9)));
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
#[verifier::allow(autoderive_clone_without_spec)]
#[verus_verify]
pub struct IdSet<I> {
    bits: SmallVec<[InnerPart; NR_PARTS_NO_ALLOC]>,
    phantom: PhantomData<I>,
}

type InnerPart = u64;

#[verus_verify]
const BITS_PER_PART: usize = InnerPart::BITS as usize;
#[verus_verify]
const NR_PARTS_NO_ALLOC: usize = 2;

#[verus_spec(returns ((id.into_spec() as int) / 64) as usize)]
fn part_idx<I: Id>(id: I) -> usize {
    proof! { id.lemma_id_requirements(); }
    (id.into() as usize) / BITS_PER_PART
}

#[verus_spec(ret =>
    ensures ret < BITS_PER_PART,
    returns ((id.into_spec() as int) % 64) as usize,
)]
fn bit_idx<I: Id>(id: I) -> usize {
    proof! { id.lemma_id_requirements(); }
    (id.into() as usize) % BITS_PER_PART
}

#[verifier::when_used_as_spec(parts_for_ids_spec)]
#[verus_spec(returns parts_for_ids_spec::<I>())]
fn parts_for_ids<I: Id>() -> usize {
    (I::cardinality() as usize).div_ceil(BITS_PER_PART)
}

verus! {

broadcast use {
    axiom_u64_count_ones,
    axiom_smallvec_array_size_of_array,
    axiom_smallvec_from_iter_ensures,
    group_smallvec_models,
    group_u64_bit_algebra,
    vstd::layout::layout_of_primitives,
    vstd::std_specs::iter::group_iter_axioms,
};

impl<I: Id> View for IdSet<I> {
    type V = Set<int>;

    closed spec fn view(&self) -> Set<int> {
        Self::full_spec().filter(|i: int| bit_at(smallvec_view(&self.bits), i))
    }
}

impl<I: Id> IdSet<I> {
    /// The set of all valid IDs.
    pub open spec fn full_spec() -> Set<int> {
        Set::range(0, I::cardinality() as int)
    }

    pub closed spec fn num_parts(&self) -> nat {
        smallvec_view(&self.bits).len()
    }
}

impl<I: Id> Inv for IdSet<I> {
    closed spec fn inv(self) -> bool {
        &&& smallvec_view(&self.bits).len() == parts_for_ids::<I>()
        &&& forall|i: int|
            I::cardinality() <= i < 64 * smallvec_view(&self.bits).len() ==> !bit_at(
                smallvec_view(&self.bits),
                i,
            )
    }
}

} // verus!
#[verus_verify]
impl<I: Id> IdSet<I> {
    /// Creates a new `IdSet` with all IDs in the system.
    #[verus_spec(ret =>
        ensures ret.inv(), ret@ == Self::full_spec(),
    )]
    pub fn new_full() -> Self {
        let mut bits = Self::with_bit_pattern(!0);
        Self::clear_invalid_id_bits(&mut bits);
        proof! {
            let words = smallvec_view(&bits);
            assert(Self::full_spec().filter(|i: int| bit_at(words, i)) =~= Self::full_spec());
        }
        Self {
            bits,
            phantom: PhantomData,
        }
    }

    /// Creates a new `IdSet` with no IDs in the system.
    #[verus_spec(ret => ensures ret.inv(), ret@ == Set::<int>::empty())]
    pub fn new_empty() -> Self {
        let bits = Self::with_bit_pattern(0);
        proof! {
            let words = smallvec_view(&bits);
            assert forall|i: int| 0 <= i < 64 * words.len() implies !bit_at(words, i) by {
                assert(words[i / 64] == 0);
                lemma_u64_and_zero(1u64 << ((i % 64) as usize));
            }
            assert(Self::full_spec().filter(|i: int| bit_at(words, i)) =~= Set::<int>::empty());
        }
        Self {
            bits,
            phantom: PhantomData,
        }
    }

    /// Creates a new bitmap with each of its parts filled with the given bits.
    ///
    /// Depending on the bit pattern and the number of IDs,
    /// the resulting bitmap may end with some invalid bits.
    #[verus_spec(ret =>
        ensures smallvec_view(&ret) == Seq::new(parts_for_ids::<I>() as nat, |i: int| part_bits),
    )]
    fn with_bit_pattern(part_bits: InnerPart) -> SmallVec<[InnerPart; NR_PARTS_NO_ALLOC]> {
        let num_parts = parts_for_ids::<I>();
        let mut bits = SmallVec::with_capacity(num_parts);
        bits.resize(num_parts, part_bits);
        proof! {
            assert(smallvec_view(&bits) =~= Seq::new(num_parts as nat, |i: int| part_bits));
        }
        bits
    }

    #[verus_spec(
        requires smallvec_view(bits) == Seq::new(parts_for_ids::<I>() as nat, |i: int| !0u64),
        ensures
            smallvec_view(final(bits)).len() == parts_for_ids::<I>(),
            forall|i: int| 0 <= i < 64 * smallvec_view(final(bits)).len()
                ==> bit_at(smallvec_view(final(bits)), i) == (i < I::cardinality()),
    )]
    fn clear_invalid_id_bits(bits: &mut SmallVec<[InnerPart; NR_PARTS_NO_ALLOC]>) {
        let num_ids = I::cardinality() as usize;
        if !num_ids.is_multiple_of(BITS_PER_PART) {
            let num_parts = parts_for_ids::<I>();
            bits[num_parts - 1] &= (1 << (num_ids % BITS_PER_PART)) - 1;
        }
        proof! {
            let words = smallvec_view(bits);
            assert forall|i: int| 0 <= i < 64 * words.len()
                implies bit_at(words, i) == (i < num_ids) by {
                let j = i / 64;
                let mask = full_word(num_ids as int, words.len() as int, j);
                assert((!0u64 & mask) == mask) by (bit_vector);
                assert(words[j] == mask);
                lemma_full_word_bit(num_ids as int, j, i);
            }
        }
    }

    /// Adds an ID to the set.
    #[verus_spec(
        requires self.inv(),
        ensures final(self).inv(), final(self)@ == old(self)@.insert(id.into_spec() as int),
    )]
    pub fn add(&mut self, id: I) {
        proof! { id.lemma_id_requirements(); }
        let part_idx = part_idx(id);
        let bit_idx = bit_idx(id);
        proof! {
            assert(part_idx < smallvec_view(&self.bits).len());
        }
        if part_idx >= self.bits.len() {
            self.bits.resize(part_idx + 1, 0);
        }
        self.bits[part_idx] |= 1 << bit_idx;
        proof! {
            let before = smallvec_view(&old(self).bits);
            let after = smallvec_view(&self.bits);
            assert forall|i: int| 0 <= i < 64 * before.len() implies
                bit_at(after, i) == (i == id.into_spec() || bit_at(before, i)) by {
                lemma_fundamental_div_mod(i, 64);
                lemma_fundamental_div_mod(id.into_spec() as int, 64);
                assert(i == id.into_spec() <==> i / 64 == part_idx && i % 64 == bit_idx);
            }
            assert(self@ =~= old(self)@.insert(id.into_spec() as int));
        }
    }

    /// Removes an ID from the set.
    #[verus_spec(
        requires self.inv(),
        ensures final(self).inv(), final(self)@ == old(self)@.remove(id.into_spec() as int),
    )]
    pub fn remove(&mut self, id: I) {
        proof! { id.lemma_id_requirements(); }
        let part_idx = part_idx(id);
        let bit_idx = bit_idx(id);
        if part_idx < self.bits.len() {
            self.bits[part_idx] &= !(1 << bit_idx);
        }
        proof! {
            let before = smallvec_view(&old(self).bits);
            let after = smallvec_view(&self.bits);
            assert forall|i: int| 0 <= i < 64 * before.len() implies
                bit_at(after, i) == (i != id.into_spec() && bit_at(before, i)) by {
                lemma_fundamental_div_mod(i, 64);
                lemma_fundamental_div_mod(id.into_spec() as int, 64);
                assert(i == id.into_spec() <==> i / 64 == part_idx && i % 64 == bit_idx);
            }
            assert(self@ =~= old(self)@.remove(id.into_spec() as int));
        }
    }

    /// Returns true if the set contains the specified ID.
    #[verus_spec(requires self.inv(), returns self@.contains(id.into_spec() as int))]
    pub fn contains(&self, id: I) -> bool {
        proof! { id.lemma_id_requirements(); }
        let part_idx = part_idx(id);
        let bit_idx = bit_idx(id);
        part_idx < self.bits.len() && (self.bits[part_idx] & (1 << bit_idx)) != 0
    }

    /// Returns the number of IDs in the set.
    #[verus_spec(requires self.inv(), returns self@.len() as usize)]
    pub fn count(&self) -> usize {
        /* Bind the iterator so the proof can establish the slice-map sum precondition.
         * Origin Rust: self.bits.iter().map(|part| part.count_ones() as usize).sum()
         */
        let parts = self.bits.iter();
        let count_bits = #[verus_spec(ret: usize => ensures ret == part.count_ones())]
        |part: &u64| part.count_ones() as usize;
        let counts = parts.map(count_bits);
        proof! {
            broadcast use {range_set_properties, group_set_lemmas};

            map_postcondition(parts, count_bits, counts);
            let words = smallvec_view(&self.bits);
            let items = map_iter(counts).remaining();
            let value = |part: &u64| part.count_ones() as usize;
            assert(items.map_values(value) =~= words.map_values(
                |word: u64| word.count_ones() as usize,
            ));
            lemma_bitmap_cardinality(words);
            assert(self@ == bitmap_members(words));
            axiom_sum_mapped_slice(counts, value);
        }
        counts.sum()
    }

    /// Returns true if the set is empty.
    #[verus_spec(requires self.inv(), returns self@ == Set::<int>::empty())]
    pub fn is_empty(&self) -> bool {
        /* Bind the result so the proof can use the iterator's success and failure cases.
         * Origin Rust: self.bits.iter().all(|part| *part == 0)
         */
        let empty = self.bits.iter().all(
            #[verus_spec(ret: bool => ensures ret == (*part == 0))]
            |part: &u64| *part == 0,
        );
        proof! {
            let words = smallvec_view(&self.bits);
            if empty {
                assert forall|i: int| 0 <= i < I::cardinality() implies !bit_at(words, i) by {
                    assert(*words.as_ref()[i / 64] == 0);
                    lemma_u64_and_zero(1u64 << ((i % 64) as usize));
                }
                assert(self@ =~= Set::<int>::empty());
            } else {
                let j = choose|j: int| 0 <= j < words.len() && *words.as_ref()[j] != 0;
                let bit = lemma_differing_bit(words[j], 0);
                let i = j * 64 + bit;
                lemma_fundamental_div_mod_converse(i, 64, j, bit);
                lemma_u64_and_zero(1u64 << (bit as usize));
                assert(bit_at(words, i));
                assert(self@.contains(i));
            }
        }
        empty
    }

    /// Returns true if the set is full.
    #[verus_spec(
        requires self.inv(),
        returns self@ == Self::full_spec(),
    )]
    pub fn is_full(&self) -> bool {
        let num_ids = I::cardinality() as usize;
        proof! {
            let words = smallvec_view(&self.bits);
            assert(words.len() > 0);
            assert forall|j: int| 0 <= j < words.len() implies
                words[j] == #[trigger] full_word(num_ids as int, words.len() as int, j)
                    || self@ != Self::full_spec() by {
                let expected = full_word(num_ids as int, words.len() as int, j);
                if words[j] != expected {
                    let b = lemma_differing_bit(words[j], expected);
                    let i = j * 64 + b;
                    lemma_fundamental_div_mod_converse(i, 64, j, b);
                    lemma_full_word_bit(num_ids as int, j, i);
                    if i >= num_ids {
                        assert(!bit_at(words, i));
                    }
                    assert(i < num_ids && !bit_at(words, i));
                    assert(!self@.contains(i));
                }
            }
            if forall|j: int| 0 <= j < words.len() ==> #[trigger] words[j]
                == full_word(num_ids as int, words.len() as int, j) {
                assert forall|i: int| 0 <= i < num_ids implies bit_at(words, i) by {
                    lemma_full_word_bit(num_ids as int, i / 64, i);
                    assert(words[i / 64] == full_word(num_ids as int, words.len() as int, i / 64));
                }
                assert(self@ =~= Self::full_spec());
            }
        }
        self.bits.iter().enumerate().all(
            #[verus_spec(ret: bool =>
                ensures ret == (*part == full_word(
                    num_ids as int, self.num_parts() as int, idx as int,
                )),
            )]
            |(idx, part): (usize, &InnerPart)| {
                if idx == self.bits.len() - 1 && !num_ids.is_multiple_of(BITS_PER_PART) {
                    *part == (1 << (num_ids % BITS_PER_PART)) - 1
                } else {
                    *part == !0
                }
            },
        )
    }

    /// Adds all IDs to the set.
    #[verus_spec(
        requires self.inv(),
        ensures final(self).inv(), final(self)@ == Self::full_spec(),
    )]
    pub fn add_all(&mut self) {
        self.bits.fill(!0);
        proof! {
            assert(smallvec_view(&self.bits) =~= Seq::new(
                parts_for_ids::<I>() as nat, |i: int| !0u64,
            ));
        }
        Self::clear_invalid_id_bits(&mut self.bits);
        proof! {
            assert(self@ =~= Self::full_spec());
        }
    }

    /// Removes all IDs from the set.
    #[verus_spec(requires self.inv(), ensures final(self).inv(), final(self)@ == Set::<int>::empty())]
    pub fn clear(&mut self) {
        self.bits.fill(0);
        proof! {
            let words = smallvec_view(&self.bits);
            assert forall|i: int| 0 <= i < 64 * words.len() implies !bit_at(words, i) by {
                assert(words[i / 64] == 0);
                lemma_u64_and_zero(1u64 << ((i % 64) as usize));
            }
            assert(self@ =~= Set::<int>::empty());
        }
    }
}

impl<I: Id> IdSet<I> {
    /// Iterates over all IDs in the set.
    ///
    /// The iteration is guaranteed to be in ascending order.
    #[inline]
    pub fn iter(&self) -> impl Iterator<Item = I> + '_ {
        self.iter_in(..)
    }

    /// Iterates over the IDs in the set within the specified range.
    ///
    /// The iteration is guaranteed to be in ascending order.
    /// Only IDs that are both in the set and within the specified range will be returned.
    pub fn iter_in<S: IdSetSlicer<I>>(&self, slicer: S) -> impl Iterator<Item = I> + '_ {
        let (start, end) = slicer.to_range_bounds();

        self.bits.view_bits::<Lsb0>()[start..end]
            .iter_ones()
            .map(move |offset| {
                // SAFETY: `offset` is relative to the slice `[start..end]`,
                // therefore `start + offset` is the absolute index of the bit.
                // Since `offset` only iterates over relative positions of bit 1s, the
                // resulting absolute index must refer to an active bit in `self.bits`.
                unsafe { I::new_unchecked((start + offset) as u32) }
            })
    }
}

verus! {

/// A trait that unifies all types that slice a portion of [`IdSet`].
#[verus_verify]
pub trait IdSetSlicer<I: Id> {
    spec fn to_range_bounds_spec(self) -> (usize, usize);

    /// Converts the index type to inclusive start and exclusive end bounds.
    ///
    /// Returns `(start, end)` where:
    /// - `start`: inclusive lower bound
    /// - `end`: exclusive upper bound
    #[verifier::when_used_as_spec(to_range_bounds_spec)]
    fn to_range_bounds(self) -> (usize, usize)
        returns
            self.to_range_bounds_spec(),
    ;
}

// In the following implementations of `IdSetSlicer`, the `Id` values are upcast
// from `u32` to `usize`. So adding one is guaranteed to *not* overflow.
#[verus_verify]
impl<I: Id> IdSetSlicer<I> for RangeTo<I> {
    open spec fn to_range_bounds_spec(self) -> (usize, usize) {
        (0, self.end.into_spec() as usize)
    }

    fn to_range_bounds(self) -> (usize, usize) {
        (0, self.end.as_usize())
    }
}

#[verus_verify]
impl<I: Id> IdSetSlicer<I> for RangeFrom<I> {
    open spec fn to_range_bounds_spec(self) -> (usize, usize) {
        (self.start.into_spec() as usize, I::cardinality() as usize)
    }

    fn to_range_bounds(self) -> (usize, usize) {
        (self.start.as_usize(), I::cardinality() as usize)
    }
}

#[verus_verify]
impl<I: Id> IdSetSlicer<I> for Range<I> {
    open spec fn to_range_bounds_spec(self) -> (usize, usize) {
        (self.start.into_spec() as usize, self.end.into_spec() as usize)
    }

    fn to_range_bounds(self) -> (usize, usize) {
        (self.start.as_usize(), self.end.as_usize())
    }
}

#[verus_verify]
impl<I: Id> IdSetSlicer<I> for RangeFull {
    open spec fn to_range_bounds_spec(self) -> (usize, usize) {
        (0, I::cardinality() as usize)
    }

    fn to_range_bounds(self) -> (usize, usize) {
        (0, I::cardinality() as usize)
    }
}

#[verus_verify]
impl<I: Id> IdSetSlicer<I> for RangeToInclusive<I> {
    open spec fn to_range_bounds_spec(self) -> (usize, usize) {
        (0, (self.end.into_spec() + 1) as usize)
    }

    fn to_range_bounds(self) -> (usize, usize) {
        proof {
            self.end.lemma_id_requirements();
        }
        (0, self.end.as_usize() + 1)
    }
}

#[verus_verify]
impl<I: Id> IdSetSlicer<I> for (Bound<I>, Bound<I>) {
    open spec fn to_range_bounds_spec(self) -> (usize, usize) {
        let (start, end) = self;
        (
            match start {
                Bound::Included(id) => id.into_spec() as usize,
                Bound::Excluded(id) => (id.into_spec() + 1) as usize,
                Bound::Unbounded => 0,
            },
            match end {
                Bound::Included(id) => (id.into_spec() + 1) as usize,
                Bound::Excluded(id) => id.into_spec() as usize,
                Bound::Unbounded => I::cardinality() as usize,
            },
        )
    }

    fn to_range_bounds(self) -> (usize, usize) {
        let (start_bound, end_bound) = self;
        proof {
            if let Bound::Excluded(id) = start_bound {
                id.lemma_id_requirements();
            }
            if let Bound::Included(id) = end_bound {
                id.lemma_id_requirements();
            }
        }
        let start = match start_bound {
            Bound::Included(id) => id.as_usize(),
            Bound::Excluded(id) => id.as_usize() + 1,
            Bound::Unbounded => 0,
        };
        let end = match end_bound {
            Bound::Included(id) => id.as_usize() + 1,
            Bound::Excluded(id) => id.as_usize(),
            Bound::Unbounded => I::cardinality() as usize,
        };
        (start, end)
    }
}

} // verus!
#[verus_verify]
impl<I: Id> From<I> for IdSet<I> {
    #[verus_spec(ret => ensures ret.inv(), ret@ == Set::empty().insert(id.into_spec() as int))]
    fn from(id: I) -> Self {
        let mut set = Self::new_empty();
        set.add(id);
        set
    }
}

#[verus_verify]
impl<I: Id> Default for IdSet<I> {
    #[verus_spec(ret => ensures ret.inv(), ret@ == Set::<int>::empty())]
    fn default() -> Self {
        Self::new_empty()
    }
}

/// A set of IDs that may be accessed concurrently.
///
/// `AtomicIdSet` is backed by an array of `AtomicU64`.
/// This allows individual ID bits to be added, removed, or tested atomically.
/// But operations that span multiple `AtomicU64` values are non-atomic.
// #[derive(Debug)]
#[verus_verify]
pub struct AtomicIdSet<I> {
    bits: SmallVec<[AtomicInnerPart; NR_PARTS_NO_ALLOC]>,
    phantom: PhantomData<I>,
}

// TODO: Restore configurable ordering using the IRC11 atomic model.
type AtomicInnerPart = AtomicU64<int, (), AtomicIdWordInvariant>;
const_assert!(size_of::<AtomicInnerPart>() == size_of::<InnerPart>());

verus! {

ghost struct AtomicIdWordInvariant;

impl AtomicInvariantPredicate<int, u64, ()> for AtomicIdWordInvariant {
    closed spec fn atomic_inv(valid_bits: int, word: u64, state: ()) -> bool {
        word_padding_clear(valid_bits, word)
    }
}

global layout AtomicInnerPart is size == 8, align == 8;

type AtomicInnerParts = [AtomicInnerPart; NR_PARTS_NO_ALLOC];

global layout AtomicInnerParts is size == 16, align == 8;

impl<I: Id> FromSpecImpl<I> for IdSet<I> {
    // The From contract above describes the set view. The backing allocation
    // does not have a spec constructor that identifies the entire Rust value.
    open spec fn obeys_from_spec() -> bool {
        false
    }

    closed spec fn from_spec(id: I) -> Self {
        arbitrary()
    }
}

impl<I: Id> AtomicIdSet<I> {
    pub closed spec fn num_parts(&self) -> nat {
        smallvec_view(&self.bits).len()
    }
}

impl<I: Id> Inv for AtomicIdSet<I> {
    closed spec fn inv(self) -> bool {
        &&& self.num_parts() == parts_for_ids::<I>()
        &&& forall|i: int|
            0 <= i < self.num_parts() ==> {
                let word = #[trigger] smallvec_view(&self.bits)[i];
                &&& word.well_formed()
                &&& word.constant() == I::cardinality() - 64 * i
            }
    }
}

} // verus!
#[verus_verify]
impl<I: Id> AtomicIdSet<I> {
    /// Creates a new `AtomicIdSet` from an `IdSet`.
    /* TODO: Restore configurable ordering using the IRC11 atomic model.
     * Origin Rust: pub fn new(value: IdSet<I>) -> Self {
     *     let bits = value.bits.into_iter().map(AtomicU64::new).collect();
     *     Self {
     *         bits,
     *         phantom: PhantomData,
     *     }
     * }
     */
    #[verus_spec(ret =>
        requires value.inv(),
        ensures ret.inv(), ret.num_parts() == value.num_parts(),
    )]
    pub fn new(value: IdSet<I>) -> Self {
        proof_decl! {
            let ghost source = value;
        }
        let mut bits: SmallVec<[AtomicInnerPart; NR_PARTS_NO_ALLOC]> =
            SmallVec::with_capacity(value.bits.len());
        #[verus_spec(it =>
            invariant
                source.inv(),
                it.seq() == smallvec_view(&source.bits),
                it.iter.obeys_prophetic_iter_laws(),
                smallvec_view(&bits).len() == it.index(),
                forall|i: int| 0 <= i < smallvec_view(&bits).len() ==> {
                    let part = #[trigger] smallvec_view(&bits)[i];
                    part.well_formed() && part.constant() == I::cardinality() - 64 * i
                },
        )]
        for word in value.bits {
            proof_decl! {
                let ghost index = it.index();
            }
            proof! {
                assert(word == it.seq()[index]);
                lemma_id_word_padding(&source, index);
            }
            let part = verus_exec_expr! {
                AtomicInnerPart::new(Ghost(I::cardinality() - 64 * index), word, Tracked(()))
            };
            bits.push(part);
        }
        Self {
            bits,
            phantom: PhantomData,
        }
    }

    /// Loads the value of the set with the given ordering.
    ///
    /// This operation is not atomic. When racing with a [`Self::store`]
    /// operation, this load may return a set that contains a portion of the
    /// new value and a portion of the old value. Load on each specific
    /// word is atomic, and follows the specified ordering.
    ///
    /// Note that load with [`Ordering::Release`] is a valid operation, which
    /// is different from the normal atomic operations. When coupled with
    /// [`Ordering::Release`], it actually performs `fetch_or(0, Release)`.
    /* TODO: Restore configurable ordering using the IRC11 atomic model.
     * Origin Rust: pub fn load(&self, ordering: Ordering) -> IdSet<I> {
     *     let bits = self
     *         .bits
     *         .iter()
     *         .map(|part| match ordering {
     *             Ordering::Release => part.fetch_or(0, ordering),
     *             _ => part.load(ordering),
     *         })
     *         .collect();
     *     IdSet {
     *         bits,
     *         phantom: PhantomData,
     *     }
     * }
     */
    #[verus_spec(ret =>
        requires self.inv(),
        ensures ret.inv(), ret.num_parts() == self.num_parts(),
    )]
    pub fn load(&self) -> IdSet<I> {
        let parts = self.bits.iter();
        let load_word = #[verus_spec(ret: InnerPart =>
            requires part.well_formed(),
            ensures word_padding_clear(part.constant(), ret),
        )]
        |part: &AtomicInnerPart| {
            atomic_with_ghost!(
                part => load();
                returning loaded;
                ghost state => { assert(word_padding_clear(part.constant(), loaded)); }
            )
        };
        let loaded = parts.map(load_word);
        proof! {
            map_postcondition(parts, load_word, loaded);
            lemma_mapped_iterator_laws(loaded);
        }
        let bits: SmallVec<[InnerPart; NR_PARTS_NO_ALLOC]> = loaded.collect();
        proof! {
            lemma_collected_words(loaded, bits);
            let words = smallvec_view(&bits);
            assert forall|i: int| I::cardinality() <= i < 64 * words.len()
                implies !bit_at(words, i) by {
                lemma_fundamental_div_mod(i, 64);
                let index = i / 64;
                assert(loaded.produces()[index]);
                assert(load_word.ensures((parts.remaining()[index],), loaded.remaining()[index]));
                assert(word_padding_clear(I::cardinality() - 64 * index, words[index]));
            }
        }
        IdSet {
            bits,
            phantom: PhantomData,
        }
    }

    /// Stores a new value to the set with the given ordering.
    ///
    /// This operation is not atomic. When racing with a [`Self::load`]
    /// operation, that load may return a set that contains a portion of the
    /// new value and a portion of the old value. Load on each specific
    /// word is atomic, and follows the specified ordering.
    /* TODO: Restore configurable ordering using the IRC11 atomic model.
     * Origin Rust: pub fn store(&self, value: &IdSet<I>, ordering: Ordering) {
     *     for (part, new_part) in self.bits.iter().zip(value.bits.iter()) {
     *         part.store(*new_part, ordering);
     *     }
     * }
     */
    #[verus_spec(requires self.inv(), value.inv())]
    pub fn store(&self, value: &IdSet<I>) {
        #[verus_spec(it =>
            invariant
                self.inv(),
                value.inv(),
                it.seq() == smallvec_view(&self.bits).as_ref().zip_truncate(
                    smallvec_view(&value.bits).as_ref(),
                ),
        )]
        for (part, new_part) in self.bits.iter().zip(value.bits.iter()) {
            proof! {
                let i = it.index();
                assert((part, new_part) == it.seq()[i]);
                lemma_id_word_padding(value, i);
            }
            atomic_with_ghost!(
                part => store(*new_part);
                ghost state => {}
            );
        }
    }

    /// Atomically adds an ID with the given ordering.
    /* TODO: Restore configurable ordering using the IRC11 atomic model.
     * Origin Rust: pub fn add(&self, id: I, ordering: Ordering) {
     *     let part_idx = part_idx(id);
     *     let bit_idx = bit_idx(id);
     *     if part_idx < self.bits.len() {
     *         self.bits[part_idx].fetch_or(1 << bit_idx, ordering);
     *     }
     * }
     */
    #[verus_spec(requires self.inv())]
    pub fn add(&self, id: I) {
        let part_idx = part_idx(id);
        let bit_idx = bit_idx(id);
        if part_idx < self.bits.len() {
            atomic_with_ghost!(
                self.bits[part_idx] => fetch_or(1u64 << bit_idx);
                update before -> after;
                ghost state => {
                    id.lemma_id_requirements();
                    lemma_fundamental_div_mod(id.into_spec() as int, 64);
                    assert forall|b: int| 0 <= b < 64 && I::cardinality() - 64 * part_idx <= b
                        implies !u64_bit_is_set(after, b) by {
                        assert(bit_idx != b);
                        assert(!u64_bit_is_set(before, b));
                    }
                }
            );
        }
    }

    /// Atomically removes an ID with the given ordering.
    /* TODO: Restore configurable ordering using the IRC11 atomic model.
     * Origin Rust: pub fn remove(&self, id: I, ordering: Ordering) {
     *     let part_idx = part_idx(id);
     *     let bit_idx = bit_idx(id);
     *     if part_idx < self.bits.len() {
     *         self.bits[part_idx].fetch_and(!(1 << bit_idx), ordering);
     *     }
     * }
     */
    #[verus_spec(requires self.inv())]
    pub fn remove(&self, id: I) {
        let part_idx = part_idx(id);
        let bit_idx = bit_idx(id);
        if part_idx < self.bits.len() {
            atomic_with_ghost!(
                self.bits[part_idx] => fetch_and(!(1u64 << bit_idx));
                update before -> after;
                ghost state => {
                    id.lemma_id_requirements();
                    lemma_fundamental_div_mod(id.into_spec() as int, 64);
                    assert forall|b: int| 0 <= b < 64 && I::cardinality() - 64 * part_idx <= b
                        implies !u64_bit_is_set(after, b) by {
                        assert(bit_idx != b);
                        assert(!u64_bit_is_set(before, b));
                    }
                }
            );
        }
    }

    /// Atomically checks if the set contains the specified ID.
    /* TODO: Restore configurable ordering using the IRC11 atomic model.
     * Origin Rust: pub fn contains(&self, id: I, ordering: Ordering) -> bool {
     *     let part_idx = part_idx(id);
     *     let bit_idx = bit_idx(id);
     *     part_idx < self.bits.len() && (self.bits[part_idx].load(ordering) & (1 << bit_idx)) != 0
     * }
     */
    #[verus_spec(ret =>
        requires self.inv(),
        ensures id.into_spec() / 64 >= self.num_parts() ==> !ret,
    )]
    pub fn contains(&self, id: I) -> bool {
        let part_idx = part_idx(id);
        let bit_idx = bit_idx(id);
        part_idx < self.bits.len() && (self.bits[part_idx].load() & (1 << bit_idx)) != 0
    }
}

// #[cfg(ktest)]
mod id_set_tests {
    use vstd::std_specs::cmp::PartialEqSpecImpl;

    // use alloc::vec;

    use super::*;
    // use crate::prelude::*;

    /// A mock ID type for testing `IdSet`.
    /// `C` is the cardinality of this ID type.
    #[verus_verify]
    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    struct MockId<const C: u32>(u32);

    // type definition inside functions is not supported
    type TestId<const C: u32> = MockId<C>;

    verus! {

unsafe impl<const C: u32> Id for MockId<C> {
    closed spec fn cardinality_spec() -> u32 {
        C
    }

    unsafe fn new_unchecked(raw_id: u32) -> Self {
        MockId(raw_id)
    }

    fn cardinality() -> u32 {
        proof {
            // Trusted: The tests instantiate MockId only with nonzero cardinalities.
            assume(C > 0);
        }
        C
    }

    proof fn lemma_id_requirements(self) {
        assume(self.0 < C);
    }
}

impl<const C: u32> FromSpecImpl<MockId<C>> for u32 {
    closed spec fn obeys_from_spec() -> bool {
        true
    }

    closed spec fn from_spec(id: MockId<C>) -> u32 {
        id.0
    }
}

impl<const C: u32> PartialEqSpecImpl for MockId<C> {
    closed spec fn obeys_eq_spec() -> bool {
        true
    }

    closed spec fn eq_spec(&self, other: &Self) -> bool {
        self == other
    }
}

} // verus!
    #[verus_verify]
    impl<const C: u32> From<MockId<C>> for u32 {
        fn from(id: MockId<C>) -> u32 {
            id.0
        }
    }

    // Test cases for `IdSet` with various cardinalities

    // #[ktest]
    #[verus_spec]
    fn id_set_empty() {
        // type TestId = MockId<10>; // Cardinality 10
        let set: IdSet<TestId<10>> = IdSet::new_empty();
        assert!(set.is_empty());
        assert_eq!(set.count(), 0);
        #[verus_spec(invariant set.inv(), set@ == Set::<int>::empty())]
        for i in 0..10 {
            assert!(!set.contains(TestId::<10>::new(i)));
        }
    }

    // #[ktest]
    #[verus_spec]
    fn id_set_full() {
        // type TestId = MockId<10>; // Cardinality 10
        let set: IdSet<TestId<10>> = IdSet::new_full();
        assert!(!set.is_empty());
        assert_eq!(set.count(), 10);
        #[verus_spec(invariant set.inv(), set@ == IdSet::<TestId<10>>::full_spec())]
        for i in 0..10 {
            proof! { range_set_properties(0int, 10int); }
            assert!(set.contains(TestId::<10>::new(i)));
        }
    }

    // #[ktest]
    #[verus_spec]
    fn id_set_add_remove() {
        // type TestId = MockId<64>; // Cardinality 64 (one InnerPart)
        let mut set: IdSet<TestId<64>> = IdSet::new_empty();

        assert!(set.is_empty());

        set.add(TestId::<64>::new(0));
        assert!(set.contains(TestId::<64>::new(0)));
        assert_eq!(set.count(), 1);
        assert!(!set.is_empty());

        set.add(TestId::<64>::new(63));
        assert!(set.contains(TestId::<64>::new(63)));
        assert_eq!(set.count(), 2);

        set.add(TestId::<64>::new(32));
        assert!(set.contains(TestId::<64>::new(32)));
        assert_eq!(set.count(), 3);

        set.remove(TestId::<64>::new(0));
        assert!(!set.contains(TestId::<64>::new(0)));
        assert_eq!(set.count(), 2);

        set.remove(TestId::<64>::new(63));
        assert!(!set.contains(TestId::<64>::new(63)));
        assert_eq!(set.count(), 1);

        set.remove(TestId::<64>::new(32));
        assert!(!set.contains(TestId::<64>::new(32)));
        assert_eq!(set.count(), 0);
        proof! { assert(set@ =~= Set::<int>::empty()); }
        assert!(set.is_empty());

        // Removing a non-existent ID should not panic or change the set
        set.remove(TestId::<64>::new(1));
        proof! { assert(set@ =~= Set::<int>::empty()); }
        assert!(set.is_empty());
    }

    // #[ktest]
    #[verus_spec]
    fn id_set_add_remove_multi_part() {
        // type TestId = MockId<128>; // Cardinality 128 (two InnerParts)
        let mut set: IdSet<TestId<128>> = IdSet::new_empty();

        set.add(TestId::<128>::new(0));
        set.add(TestId::<128>::new(63)); // Last bit of first part
        set.add(TestId::<128>::new(64)); // First bit of second part
        set.add(TestId::<128>::new(127)); // Last bit of second part

        assert_eq!(set.count(), 4);
        assert!(set.contains(TestId::<128>::new(0)));
        assert!(set.contains(TestId::<128>::new(63)));
        assert!(set.contains(TestId::<128>::new(64)));
        assert!(set.contains(TestId::<128>::new(127)));

        set.remove(TestId::<128>::new(63));
        assert!(!set.contains(TestId::<128>::new(63)));
        assert_eq!(set.count(), 3);

        set.remove(TestId::<128>::new(64));
        assert!(!set.contains(TestId::<128>::new(64)));
        assert_eq!(set.count(), 2);
    }

    // #[ktest]
    #[verus_spec]
    fn id_set_add_all_clear() {
        // type TestId = MockId<70>; // Cardinality 70 (spans two parts, second part not full)
        let mut set: IdSet<TestId<70>> = IdSet::new_empty();

        set.add_all();
        assert_eq!(set.count(), 70);
        assert!(set.is_full());
        #[verus_spec(invariant set.inv(), set@ == IdSet::<TestId<70>>::full_spec())]
        for i in 0..70 {
            proof! { range_set_properties(0int, 70int); }
            assert!(set.contains(TestId::<70>::new(i)));
        }

        set.clear();
        assert!(set.is_empty());
        assert_eq!(set.count(), 0);
        #[verus_spec(invariant set.inv(), set@ == Set::<int>::empty())]
        for i in 0..70 {
            assert!(!set.contains(TestId::<70>::new(i)));
        }
    }

    #[cfg(ktest)]
    #[ktest]
    fn id_set_iter() {
        type TestId = MockId<5>; // Cardinality 5
        let mut set: IdSet<TestId> = IdSet::new_empty();

        set.add(TestId::new(2));
        set.add(TestId::new(0));
        set.add(TestId::new(4));

        let collected_ids: Vec<TestId> = set.iter().collect();
        assert_eq!(
            collected_ids,
            vec![TestId::new(0), TestId::new(2), TestId::new(4)]
        );

        set.clear();
        let collected_ids: Vec<TestId> = set.iter().collect();
        assert!(collected_ids.is_empty());
    }

    #[cfg(ktest)]
    #[ktest]
    fn id_set_iter_full() {
        type TestId = MockId<3>; // Cardinality 3
        let set: IdSet<TestId> = IdSet::new_full();
        let collected_ids: Vec<TestId> = set.iter().collect();
        assert_eq!(
            collected_ids,
            vec![TestId::new(0), TestId::new(1), TestId::new(2)]
        );
    }

    #[cfg(ktest)]
    #[ktest]
    fn id_set_iter_multi_part() {
        type TestId = MockId<100>; // Cardinality 100
        let mut set: IdSet<TestId> = IdSet::new_empty();
        set.add(TestId::new(1));
        set.add(TestId::new(65));
        set.add(TestId::new(99));
        set.add(TestId::new(0));
        set.add(TestId::new(63));

        let collected_ids: Vec<TestId> = set.iter().collect();
        assert_eq!(
            collected_ids,
            vec![
                TestId::new(0),
                TestId::new(1),
                TestId::new(63),
                TestId::new(65),
                TestId::new(99)
            ]
        );
    }

    // #[ktest]
    #[verus_spec]
    fn id_set_from_id() {
        // type TestId = MockId<10>;
        let id = TestId::<10>::new(5);
        let set: IdSet<TestId<10>> = id.into();
        assert_eq!(set.count(), 1);
        assert!(set.contains(id));
        assert!(!set.contains(TestId::<10>::new(0)));
    }

    // #[ktest]
    #[verus_spec]
    fn id_set_cardinality_one() {
        // type TestId = MockId<1>; // Cardinality 1
        let mut set: IdSet<TestId<1>> = IdSet::new_empty();
        assert!(set.is_empty());
        assert_eq!(set.count(), 0);

        set.add(TestId::<1>::new(0));
        assert!(set.contains(TestId::<1>::new(0)));
        assert_eq!(set.count(), 1);
        proof! {
            range_set_properties(0int, 1int);
            assert(set@ =~= IdSet::<TestId<1>>::full_spec());
        }
        assert!(set.is_full());

        set.remove(TestId::<1>::new(0));
        assert!(!set.contains(TestId::<1>::new(0)));
        assert_eq!(set.count(), 0);
        proof! { assert(set@ =~= Set::<int>::empty()); }
        assert!(set.is_empty());

        let full_set = IdSet::<TestId<1>>::new_full();
        assert!(full_set.contains(TestId::<1>::new(0)));
        assert_eq!(full_set.count(), 1);
    }

    // #[ktest]
    #[verus_spec]
    fn id_set_exact_part_boundary() {
        // type TestId = MockId<64>; // Cardinality exactly one full part
        let mut set: IdSet<TestId<64>> = IdSet::new_empty();

        set.add(TestId::<64>::new(0));
        set.add(TestId::<64>::new(63));
        assert_eq!(set.count(), 2);

        let full_set = IdSet::<TestId<64>>::new_full();
        assert!(full_set.is_full());
        assert_eq!(full_set.count(), 64);
        #[verus_spec(invariant full_set.inv(), full_set@ == IdSet::<TestId<64>>::full_spec())]
        for i in 0..64 {
            proof! { range_set_properties(0int, 64int); }
            assert!(full_set.contains(TestId::<64>::new(i)));
        }
    }

    // #[ktest]
    #[verus_spec]
    fn id_set_just_over_part_boundary() {
        // type TestId = MockId<65>; // Cardinality just over one part
        let mut set: IdSet<TestId<65>> = IdSet::new_empty();

        set.add(TestId::<65>::new(0));
        set.add(TestId::<65>::new(63)); // End of first part
        set.add(TestId::<65>::new(64)); // Start of second part
        assert_eq!(set.count(), 3);

        let full_set = IdSet::<TestId<65>>::new_full();
        assert!(full_set.is_full());
        assert_eq!(full_set.count(), 65);
        #[verus_spec(invariant full_set.inv(), full_set@ == IdSet::<TestId<65>>::full_spec())]
        for i in 0..65 {
            proof! { range_set_properties(0int, 65int); }
            assert!(full_set.contains(TestId::<65>::new(i)));
        }
    }

    // #[ktest]
    #[verus_spec]
    fn id_set_is_full_with_less_than_full_last_part() {
        // type TestId = MockId<70>; // Cardinality 70 (64 in first part, 6 in second)
        let mut set: IdSet<TestId<70>> = IdSet::new_full();

        assert!(set.is_full());
        assert_eq!(set.count(), 70);

        // Remove one ID from the last part
        set.remove(TestId::<70>::new(69));
        assert!(!set.is_full());
        assert_eq!(set.count(), 69);

        // Add it back
        set.add(TestId::<70>::new(69));
        assert!(set.is_full());
        assert_eq!(set.count(), 70);
    }

    // #[ktest]
    #[verus_spec]
    fn id_set_default() {
        // type TestId = MockId<10>;
        let set: IdSet<TestId<10>> = Default::default();
        assert!(set.is_empty());
        assert_eq!(set.count(), 0);
    }

    #[cfg(ktest)]
    #[ktest]
    fn iter_in_range() {
        type TestId = MockId<7>;
        let mut set: IdSet<TestId> = IdSet::new_empty();
        set.add(TestId::new(0));
        set.add(TestId::new(1));
        set.add(TestId::new(2));
        set.add(TestId::new(5));
        set.add(TestId::new(6));

        let collected_ids: Vec<TestId> = set.iter_in(TestId::new(1)..TestId::new(5)).collect();
        assert_eq!(collected_ids, vec![TestId::new(1), TestId::new(2)],);
    }

    #[cfg(ktest)]
    #[ktest]
    fn iter_in_range_to() {
        type TestId = MockId<7>;
        let mut set: IdSet<TestId> = IdSet::new_empty();
        set.add(TestId::new(0));
        set.add(TestId::new(1));
        set.add(TestId::new(2));
        set.add(TestId::new(5));
        set.add(TestId::new(6));

        let collected_ids: Vec<TestId> = set.iter_in(..TestId::new(5)).collect();
        assert_eq!(
            collected_ids,
            vec![TestId::new(0), TestId::new(1), TestId::new(2)],
        );
    }

    #[cfg(ktest)]
    #[ktest]
    fn iter_in_range_to_inclusive() {
        type TestId = MockId<7>;
        let mut set: IdSet<TestId> = IdSet::new_empty();
        set.add(TestId::new(0));
        set.add(TestId::new(1));
        set.add(TestId::new(2));
        set.add(TestId::new(5));
        set.add(TestId::new(6));

        let collected_ids: Vec<TestId> = set.iter_in(..=TestId::new(5)).collect();
        assert_eq!(
            collected_ids,
            vec![
                TestId::new(0),
                TestId::new(1),
                TestId::new(2),
                TestId::new(5)
            ],
        );
    }

    #[cfg(ktest)]
    #[ktest]
    fn iter_in_range_from() {
        type TestId = MockId<7>;
        let mut set: IdSet<TestId> = IdSet::new_empty();
        set.add(TestId::new(0));
        set.add(TestId::new(1));
        set.add(TestId::new(2));
        set.add(TestId::new(5));
        set.add(TestId::new(6));

        let collected_ids: Vec<TestId> = set.iter_in(TestId::new(2)..).collect();
        assert_eq!(
            collected_ids,
            vec![TestId::new(2), TestId::new(5), TestId::new(6)],
        );
    }

    #[cfg(ktest)]
    #[ktest]
    fn iter_in_range_full() {
        type TestId = MockId<7>;
        let mut set: IdSet<TestId> = IdSet::new_empty();
        set.add(TestId::new(0));
        set.add(TestId::new(1));
        set.add(TestId::new(2));
        set.add(TestId::new(5));
        set.add(TestId::new(6));

        let collected_ids: Vec<TestId> = set.iter_in(..).collect();
        assert_eq!(
            collected_ids,
            vec![
                TestId::new(0),
                TestId::new(1),
                TestId::new(2),
                TestId::new(5),
                TestId::new(6)
            ],
        );
    }

    #[cfg(ktest)]
    #[ktest]
    fn iter_in_bound_tuple_inclusive_exclusive() {
        type TestId = MockId<7>;
        let mut set: IdSet<TestId> = IdSet::new_empty();
        set.add(TestId::new(0));
        set.add(TestId::new(1));
        set.add(TestId::new(2));
        set.add(TestId::new(5));
        set.add(TestId::new(6));

        let collected_ids: Vec<TestId> = set
            .iter_in((
                Bound::Included(TestId::new(1)),
                Bound::Excluded(TestId::new(5)),
            ))
            .collect();
        assert_eq!(collected_ids, vec![TestId::new(1), TestId::new(2)],);
    }

    #[cfg(ktest)]
    #[ktest]
    fn iter_in_bound_tuple_exclusive_inclusive() {
        type TestId = MockId<7>;
        let mut set: IdSet<TestId> = IdSet::new_empty();
        set.add(TestId::new(0));
        set.add(TestId::new(1));
        set.add(TestId::new(2));
        set.add(TestId::new(5));
        set.add(TestId::new(6));

        let collected_ids: Vec<TestId> = set
            .iter_in((
                Bound::Excluded(TestId::new(1)),
                Bound::Included(TestId::new(5)),
            ))
            .collect();
        assert_eq!(collected_ids, vec![TestId::new(2), TestId::new(5)],);
    }

    #[cfg(ktest)]
    #[ktest]
    fn iter_in_unbounded_bounds() {
        type TestId = MockId<7>;
        let mut set: IdSet<TestId> = IdSet::new_empty();
        set.add(TestId::new(0));
        set.add(TestId::new(1));
        set.add(TestId::new(2));
        set.add(TestId::new(5));
        set.add(TestId::new(6));

        let collected_ids: Vec<TestId> = set
            .iter_in((Bound::Unbounded::<TestId>, Bound::Unbounded::<TestId>))
            .collect();
        assert_eq!(
            collected_ids,
            vec![
                TestId::new(0),
                TestId::new(1),
                TestId::new(2),
                TestId::new(5),
                TestId::new(6)
            ],
        );
    }

    #[cfg(ktest)]
    #[ktest]
    fn iter_in_half_unbounded() {
        type TestId = MockId<7>;
        let mut set: IdSet<TestId> = IdSet::new_empty();
        set.add(TestId::new(0));
        set.add(TestId::new(1));
        set.add(TestId::new(2));
        set.add(TestId::new(5));
        set.add(TestId::new(6));

        let collected_ids: Vec<TestId> = set
            .iter_in((Bound::Included(TestId::new(2)), Bound::Unbounded::<TestId>))
            .collect();
        assert_eq!(
            collected_ids,
            vec![TestId::new(2), TestId::new(5), TestId::new(6)],
        );

        let collected_ids: Vec<TestId> = set
            .iter_in((Bound::Unbounded::<TestId>, Bound::Included(TestId::new(2))))
            .collect();
        assert_eq!(
            collected_ids,
            vec![TestId::new(0), TestId::new(1), TestId::new(2)],
        );
    }

    #[cfg(ktest)]
    #[ktest]
    fn iter_in_range_starts_after_last() {
        type TestId = MockId<7>;
        let mut set: IdSet<TestId> = IdSet::new_empty();
        set.add(TestId::new(0));
        set.add(TestId::new(1));
        set.add(TestId::new(2));

        let collected_ids: Vec<TestId> = set.iter_in(TestId::new(3)..).collect();
        assert_eq!(collected_ids, vec![],);
    }

    #[cfg(ktest)]
    #[ktest]
    fn iter_in_range_ends_after_last() {
        type TestId = MockId<7>;
        let mut set: IdSet<TestId> = IdSet::new_empty();
        set.add(TestId::new(0));
        set.add(TestId::new(1));
        set.add(TestId::new(2));

        let collected_ids: Vec<TestId> = set.iter_in(..TestId::new(3)).collect();
        assert_eq!(
            collected_ids,
            vec![TestId::new(0), TestId::new(1), TestId::new(2)],
        );
    }

    #[cfg(ktest)]
    #[ktest]
    fn iter_in_range_next_part() {
        type TestId = MockId<{ InnerPart::BITS }>;
        let last_id = TestId::new(InnerPart::BITS - 1);

        let mut set: IdSet<TestId> = IdSet::new_empty();
        set.add(last_id);

        let collected_ids: Vec<TestId> = set
            .iter_in((Bound::Excluded(last_id), Bound::Included(last_id)))
            .collect();
        assert_eq!(collected_ids, vec![],);
    }
}

verus! {

spec fn bit_at(words: Seq<u64>, i: int) -> bool {
    u64_bit_is_set(words[i / 64], i % 64)
}

spec fn bitmap_members(words: Seq<u64>) -> Set<int> {
    Set::range(0, 64 * words.len() as int).filter(|i: int| bit_at(words, i))
}

spec fn parts_for_ids_spec<I: Id>() -> usize {
    ((I::cardinality() as int + 63) / 64) as usize
}

spec fn word_padding_clear(valid_bits: int, word: u64) -> bool {
    forall|b: int| 0 <= b < 64 && valid_bits <= b ==> !#[trigger] u64_bit_is_set(word, b)
}

spec fn full_word(num_ids: int, len: int, index: int) -> u64 {
    if index == len - 1 && num_ids % 64 != 0 {
        ((1u64 << ((num_ids % 64) as usize)) - 1) as u64
    } else {
        !0u64
    }
}

proof fn lemma_full_word_bit(num_ids: int, word: int, i: int)
    requires
        0 <= i < 64 * ((num_ids + 63) / 64),
        word == i / 64,
    ensures
        u64_bit_is_set(full_word(num_ids, (num_ids + 63) / 64, word), i % 64) == (i < num_ids),
{
    let len = (num_ids + 63) / 64;
    if word == len - 1 && num_ids % 64 != 0 {
        let r = (num_ids % 64) as usize;
        let b = (i % 64) as usize;
        assert(r < 64 && b < 64 ==> u64_bit_is_set(((1u64 << r) - 1) as u64, b as int) == (b < r))
            by (bit_vector);
    }
}

spec fn word_members(word: u64, start: int, width: nat) -> Set<int> {
    Set::range(start, start + width).filter(|i: int| u64_bit_is_set(word, i - start))
}

proof fn lemma_word_cardinality(word: u64, start: int, width: nat)
    requires
        width <= 64,
        word < pow2(width),
    ensures
        word_members(word, start, width).len() == nat_count_ones(word as nat),
        nat_count_ones(word as nat) <= width,
    decreases width,
{
    broadcast use {range_set_properties, group_set_lemmas};

    let members = word_members(word, start, width);
    if width == 0 {
        assert(pow2(0) == 1) by {
            reveal(pow);
        }
        assert(word == 0);
        assert(members == Set::<int>::empty());
    } else {
        let rest = word >> 1u64;
        assert(word >> 1u64 == (word / 2u64) as u64) by (bit_vector);
        lemma_pow2_unfold(width);
        let tail_width = (width - 1) as nat;
        lemma_word_cardinality(rest, start + 1, tail_width);

        let tail = word_members(rest, start + 1, tail_width);
        assert forall|i: int| start < i < start + width implies #[trigger] members.contains(i)
            == tail.contains(i) by {
            let b = (i - start - 1) as usize;
            assert(b < 63 ==> u64_bit_is_set(word, ((b + 1) as usize) as int) == u64_bit_is_set(
                word >> 1u64,
                b as int,
            )) by (bit_vector);
        }
        assert(u64_bit_is_set(word, 0) == ((word % 2u64) as u64 == 1)) by (bit_vector);
        if u64_bit_is_set(word, 0) {
            assert(!tail.contains(start));
            assert(members == tail.insert(start));
        } else {
            assert(members == tail);
        }
        if word == 0 {
            assert(rest == 0);
        }
        assert(nat_count_ones(word as nat) == nat_count_ones(rest as nat) + word % 2);
    }
}

proof fn lemma_bitmap_cardinality(words: Seq<u64>)
    ensures
        sum_usize_seq(words.map_values(|word: u64| word.count_ones() as usize)) == bitmap_members(
            words,
        ).len(),
        sum_usize_seq(words.map_values(|word: u64| word.count_ones() as usize)) <= 64 * words.len(),
    decreases words.len(),
{
    broadcast use {range_set_properties, group_set_lemmas};

    let members = bitmap_members(words);
    let counts = words.map_values(|word: u64| word.count_ones() as usize);
    if words.len() == 0 {
        assert(members == Set::<int>::empty());
    } else {
        let prefix = words.drop_last();
        let word = words.last();
        let start = 64 * prefix.len() as int;
        let prefix_members = bitmap_members(prefix);
        let last_members = word_members(word, start, 64);
        lemma_bitmap_cardinality(prefix);
        assert(pow2(64) > u64::MAX) by {
            reveal(pow);
            assert(pow2(64) > u64::MAX) by (compute_only);
        }
        lemma_word_cardinality(word, start, 64);

        assert forall|i: int| 0 <= i < start implies bit_at(prefix, i) == bit_at(words, i) by {
            assert(prefix[i / 64] == words[i / 64]);
        }
        assert forall|i: int| start <= i < start + 64 implies bit_at(words, i) == u64_bit_is_set(
            word,
            i - start,
        ) by {
            lemma_fundamental_div_mod_converse(i, 64, prefix.len() as int, i - start);
        }
        assert(members == prefix_members.union(last_members));
        assert(prefix_members.disjoint(last_members));
        lemma_set_disjoint_lens(prefix_members, last_members);
        assert(counts.drop_last() == prefix.map_values(|word: u64| word.count_ones() as usize));
        assert(counts.last() == word.count_ones());
    }
}

proof fn lemma_differing_bit(left: u64, right: u64) -> (bit: int)
    requires
        left != right,
    ensures
        0 <= bit < 64,
        u64_bit_is_set(left, bit) != u64_bit_is_set(right, bit),
{
    let diff = left ^ right;
    assert(left != right ==> left ^ right != 0) by (bit_vector);
    axiom_u64_trailing_zeros(diff);
    let bit = diff.trailing_zeros() as u64;
    assert((diff >> bit) & 1u64 == 1);
    assert(((left ^ right) >> bit) & 1u64 == 1 ==> u64_bit_is_set(left, bit as int)
        != u64_bit_is_set(right, bit as int)) by (bit_vector);
    bit as int
}

proof fn lemma_mapped_iterator_laws<I: Iterator + IteratorSpec, U, F: FnMut(I::Item) -> U>(
    mapped: core::iter::Map<I, F>,
)
    requires
        map_iter(mapped).obeys_prophetic_iter_laws(),
    ensures
        IteratorSpec::obeys_prophetic_iter_laws(&mapped),
{
}

proof fn lemma_collected_words<A: smallvec::Array, I: Iterator<Item = A::Item>>(
    iter: I,
    bits: SmallVec<A>,
)
    requires
        iter.obeys_prophetic_iter_laws(),
        obeys_smallvec_array::<A>(),
        (I::collect::<SmallVec<A>>).ensures((iter,), bits),
    ensures
        smallvec_view(&bits) == iter.remaining(),
        iter.produces().len() == iter.remaining().len(),
        iter.produces().all(|produced: bool| produced),
{
    assert(FromIteratorSpec::from_iter_ensures(iter.remaining(), iter.produces(), bits));
}

proof fn lemma_id_word_padding<I: Id>(set: &IdSet<I>, index: int)
    requires
        set.inv(),
        0 <= index < set.num_parts(),
    ensures
        word_padding_clear(I::cardinality() - 64 * index, smallvec_view(&set.bits)[index]),
{
    let words = smallvec_view(&set.bits);
    assert forall|b: int|
        0 <= b < 64 && I::cardinality() - 64 * index <= b implies !#[trigger] u64_bit_is_set(
        words[index],
        b,
    ) by {
        let i = 64 * index + b;
        lemma_fundamental_div_mod_converse(i, 64, index, b);
        assert(!bit_at(words, i));
    }
}

} // verus!
