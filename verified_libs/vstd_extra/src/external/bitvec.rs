//! Verus specifications for the third-party `bitvec` crate, trusted as TCB from
//! inspection of the `bitvec-1.0.1` source (`store.rs`, `order.rs`, `view.rs`,
//! `vec/{api,ops}.rs`, `slice.rs`, `slice/{api,iter,ops}.rs`) and centralized here
//! rather than beside an OSTD caller.
//!
//! Contracts are admitted only for trusted primitive storage (`u8`, `u32`, `usize`,
//! `u64` on 64-bit, with `Lsb0`). `BitStore` alone is insufficient: `Cell`, atomic,
//! or alias-safe storage can mutate through a shared reference, and implementing the
//! external traits grants no model guarantees. Contracts are therefore guarded by an
//! uninterpreted model predicate assumed only for those instances; primitive storage
//! has `Mem = Self` and `Unalias = Self` (its internal `Access`/`Alias` types are not
//! admitted).
//!
//! The model is a `Seq<bool>`; the views below equate every executed `bitvec`
//! operation to a `Seq` operation, so callers can reason at the `Seq<bool>` level.
use crate::{bits::u64_bit_is_set, seq_extra::is_first_zero};
use bitvec::{
    order::{BitOrder, Lsb0},
    slice::{BitSlice, BitSliceIndex, IterOnes},
    store::BitStore,
    vec::BitVec,
    view::BitView,
};
use core::ops::{Deref, DerefMut, Index, Range};
use vstd::{
    layout::size_of,
    prelude::*,
    std_specs::{core::IndexSpec, iter::IteratorSpec},
};

macro_rules! bitvec_model_axiom {
    ($name:ident, $t:ty) => {
        ::vstd::prelude::verus! {
            pub broadcast axiom fn $name()
                ensures
                    #[trigger] obeys_bitvec_model::<$t, Lsb0>(),
            ;
        }
};
}

// Keep instances separate so pruning an unused type does not remove the others.
bitvec_model_axiom!(axiom_u8_bitvec_model, u8);
bitvec_model_axiom!(axiom_u32_bitvec_model, u32);
bitvec_model_axiom!(axiom_usize_bitvec_model, usize);
#[cfg(target_pointer_width = "64")]
bitvec_model_axiom!(axiom_u64_bitvec_model, u64);

verus! {

/// Verus declaration for bitvec's default `Lsb0` bit order (a zero-sized marker).
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExLsb0(Lsb0);

/// Type-level declaration only; this does not assume any `BitStore` semantics.
#[verifier::external_trait_specification]
pub trait ExBitStore: 'static + core::fmt::Debug {
    type ExternalTraitSpecificationFor: BitStore;
}

/// Type-level declaration only; this does not assume any `BitOrder` semantics.
#[verifier::external_trait_specification]
pub trait ExBitOrder: 'static {
    type ExternalTraitSpecificationFor: BitOrder;
}

/// Verus declaration for bitvec's `BitSliceIndex` trait. Only the associated types
/// are surfaced; `id-alloc` uses the `Range<usize>` instance, whose `Immut` is a
/// `&BitSlice`.
#[verifier::external_trait_specification]
pub trait ExBitSliceIndex<'a, T: BitStore, O: BitOrder> {
    type ExternalTraitSpecificationFor: BitSliceIndex<'a, T, O>;

    type Immut;

    type Mut;
}

/// Verus declaration for bitvec's `BitView` trait.
#[verifier::external_trait_specification]
#[verifier::external_trait_extension(BitViewSpec via BitViewSpecImpl)]
pub trait ExBitView {
    type ExternalTraitSpecificationFor: BitView;

    type Store: BitStore;

    spec fn view_bits_req<O: BitOrder>(&self) -> bool;

    fn view_bits<O: BitOrder>(&self) -> &BitSlice<Self::Store, O>
        requires
            self.view_bits_req::<O>(),
    ;
}

#[verifier::assume_external_impl]
impl<T: BitStore> BitViewSpecImpl for [T] {
    open spec fn view_bits_req<O: BitOrder>(&self) -> bool {
        obeys_bitvec_model::<T, O>() && self@.len() * (8 * size_of::<T>()) <= usize::MAX / 8
    }
}

/// Opaque external wrapper for the owned bitmap type.
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(O)]
pub struct ExBitVec<T: BitStore, O: BitOrder>(BitVec<T, O>);

/// Opaque external wrapper for the borrowed bit-slice type.
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(O)]
pub struct ExBitSlice<T: BitStore, O: BitOrder>(BitSlice<T, O>);

/// Proxy for [`IterOnes`] returned by [`BitSlice::iter_ones`].
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(O)]
pub struct ExIterOnes<'a, T: 'a + BitStore, O: BitOrder>(IterOnes<'a, T, O>);

/// The full bitmap, modelled as a sequence of booleans.
pub uninterp spec fn bitvec_view<T: BitStore, O: BitOrder>(b: &BitVec<T, O>) -> Seq<bool>;

/// The content of a borrowed bit-slice, modelled as a sequence of booleans.
pub uninterp spec fn bitslice_view<T: BitStore, O: BitOrder>(b: &BitSlice<T, O>) -> Seq<bool>;

/// The value of semantic bit `bit` within a single `T` storage element under bit order `O`.
pub uninterp spec fn bitstore_bit<T: BitStore, O: BitOrder>(elem: T, bit: int) -> bool;

/// Under `Lsb0`, bit `b` of a `u64` element is `(elem & (1u64 << b)) != 0`.
#[cfg(target_pointer_width = "64")]
pub broadcast axiom fn axiom_u64_lsb0_bit(elem: u64, b: int)
    requires
        0 <= b < 64,
    ensures
        #[trigger] bitstore_bit::<u64, Lsb0>(elem, b) == u64_bit_is_set(elem, b),
;

/// Whether storage and order support the immutable sequence model. Only the
/// concrete instances in `group_bitvec_models` are trusted below.
pub uninterp spec fn obeys_bitvec_model<T: BitStore, O: BitOrder>() -> bool;

/// The only index and `get` specializations covered by this bridge.
pub uninterp spec fn obeys_bitslice_index_model<T: BitStore, O: BitOrder, Idx>() -> bool where
    BitSlice<T, O>: Index<Idx>,
;

pub uninterp spec fn obeys_bitslice_get_model<'a, T: BitStore, O: BitOrder, I>() -> bool where
    I: BitSliceIndex<'a, T, O>,
;

pub broadcast axiom fn axiom_usize_bitslice_index_model<T: BitStore, O: BitOrder>()
    requires
        obeys_bitvec_model::<T, O>(),
    ensures
        #[trigger] obeys_bitslice_index_model::<T, O, usize>(),
;

pub broadcast axiom fn axiom_range_bitslice_get_model<'a, T: BitStore, O: BitOrder>()
    requires
        obeys_bitvec_model::<T, O>(),
    ensures
        #[trigger] obeys_bitslice_get_model::<'a, T, O, Range<usize>>(),
;

pub broadcast group group_bitvec_models {
    axiom_u8_bitvec_model,
    axiom_u32_bitvec_model,
    axiom_usize_bitvec_model,
    axiom_usize_bitslice_index_model,
    axiom_range_bitslice_get_model,
    axiom_bitslice_index_range_req,
    #[cfg(target_pointer_width = "64")]
    axiom_u64_bitvec_model,
    #[cfg(target_pointer_width = "64")]
    axiom_u64_lsb0_bit,
}

/// Derefs to a `BitSlice` over exactly the `BitVec`'s own bits.
pub assume_specification<'a, T: BitStore, O: BitOrder>[ <BitVec<T, O> as Deref>::deref ](
    bv: &'a BitVec<T, O>,
) -> (ret: &'a <BitVec<T, O> as Deref>::Target)
    ensures
        obeys_bitvec_model::<T, O>() ==> bitslice_view(ret) == bitvec_view(bv),
;

/// A `BitVec` derefs mutably to a `BitSlice` over exactly its own bits; a mutation
/// performed through the returned borrow is reflected in the `BitVec`'s final view.
pub assume_specification<'a, T: BitStore, O: BitOrder>[ <BitVec<T, O> as DerefMut>::deref_mut ](
    bv: &'a mut BitVec<T, O>,
) -> (ret: &'a mut <BitVec<T, O> as Deref>::Target)
    ensures
        obeys_bitvec_model::<T, O>() ==> {
            &&& bitslice_view(ret) == bitvec_view(old(bv))
            &&& bitvec_view(final(bv)) == bitslice_view(final(ret))
        },
;

/// Constructs an empty `BitVec` (length 0). The capacity hint is not modelled.
/// Panics if `capacity` exceeds `BitSlice::<T, O>::MAX_BITS` (= `usize::MAX >> 3`);
/// callers must keep `capacity` within that bound.
pub assume_specification<T: BitStore, O: BitOrder>[ BitVec::<T, O>::with_capacity ](
    capacity: usize,
) -> (ret: BitVec<T, O>)
    requires
        obeys_bitvec_model::<T, O>(),
        capacity <= usize::MAX / 8,
    ensures
        bitvec_view(&ret).len() == 0,
;

/// Resizes the `BitVec` to `new_len`, filling new positions with `value` and
/// preserving existing bits up to the shorter length. Panics if `new_len` exceeds
/// `BitSlice::<T, O>::MAX_BITS` (= `usize::MAX >> 3`).
pub assume_specification<T: BitStore, O: BitOrder>[ BitVec::<T, O>::resize ](
    bv: &mut BitVec<T, O>,
    new_len: usize,
    value: bool,
)
    requires
        obeys_bitvec_model::<T, O>(),
        new_len <= usize::MAX / 8,
    ensures
        bitvec_view(final(bv)).len() == new_len,
        forall|i: int|
            #![trigger bitvec_view(final(bv))[i]]
            0 <= i < new_len ==> bitvec_view(final(bv))[i] == (if i < bitvec_view(old(bv)).len() {
                bitvec_view(old(bv))[i]
            } else {
                value
            }),
;

/// The number of bits.
pub assume_specification<T: BitStore, O: BitOrder>[ BitVec::<T, O>::len ](
    bv: &BitVec<T, O>,
) -> usize
    requires
        obeys_bitvec_model::<T, O>(),
    returns
        bitvec_view(bv).len() as usize,
;

/// Reads a single bit (panics if `idx` is out of bounds); the `usize` result is
/// related to the model by [`axiom_bitvec_index_usize`].
pub uninterp spec fn bitvec_index_value<'a, T: BitStore, O: BitOrder, Idx>(
    bv: &'a BitVec<T, O>,
    idx: Idx,
) -> &'a <BitVec<T, O> as Index<Idx>>::Output where BitSlice<T, O>: Index<Idx>;

pub assume_specification<'a, T: BitStore, O: BitOrder, Idx>[ <BitVec<T, O> as Index<Idx>>::index ](
    bv: &'a BitVec<T, O>,
    idx: Idx,
) -> (ret: &'a <BitVec<T, O> as Index<Idx>>::Output) where BitSlice<T, O>: Index<Idx>
    ensures
        obeys_bitvec_model::<T, O>() && obeys_bitslice_index_model::<T, O, Idx>() ==> ret
            == bitvec_index_value(bv, idx),
;

/// The indexed `usize` bit equals the model value.
pub broadcast axiom fn axiom_bitvec_index_usize<T: BitStore, O: BitOrder>(
    bv: &BitVec<T, O>,
    idx: usize,
)
    requires
        obeys_bitvec_model::<T, O>(),
    ensures
        #![trigger bitvec_index_value(bv, idx)]
        *bitvec_index_value(bv, idx) == bitvec_view(bv)[idx as int],
;

/// `BitVec`'s `Index` precondition (`index_req`): the index must be in `[0, len)`,
/// the condition under which `BitVec::index` does not panic.
pub broadcast axiom fn axiom_bitvec_index_req<T: BitStore, O: BitOrder>(bv: &BitVec<T, O>, i: usize)
    requires
        obeys_bitvec_model::<T, O>(),
    ensures
        #![trigger <BitVec<T, O> as IndexSpec<usize>>::index_req(bv, &i)]
        <BitVec<T, O> as IndexSpec<usize>>::index_req(bv, &i) == (i < bitvec_view(bv).len()),
;

/// Bit length is bounded by `BitSlice::<T, O>::MAX_BITS` (= `usize::MAX >> 3`).
pub broadcast axiom fn axiom_bitvec_len_bound<T: BitStore, O: BitOrder>(bv: &BitVec<T, O>)
    requires
        obeys_bitvec_model::<T, O>(),
    ensures
        #![trigger bitvec_view(bv)]
        bitvec_view(bv).len() <= (usize::MAX as int) / 8,
;

/// Writes a single bit. Panics if `index` is out of bounds.
pub assume_specification<T: BitStore, O: BitOrder>[ BitSlice::<T, O>::set ](
    bv: &mut BitSlice<T, O>,
    index: usize,
    value: bool,
)
    requires
        obeys_bitvec_model::<T, O>(),
        index < bitslice_view(bv).len(),
    ensures
        bitslice_view(final(bv)) == bitslice_view(old(bv)).update(index as int, value),
;

/// Borrows a part of the bit-slice (`get` is generic over `I`); the `Range<usize>`
/// result is related to a sub-range by [`axiom_bitslice_get_range`].
pub uninterp spec fn bitslice_get_value<'a, T: BitStore, O: BitOrder, I: BitSliceIndex<'a, T, O>>(
    bv: &BitSlice<T, O>,
    idx: I,
) -> Option<<I as BitSliceIndex<'a, T, O>>::Immut>;

pub assume_specification<'a, T: BitStore, O: BitOrder, I: BitSliceIndex<'a, T, O>>[ BitSlice::<
    T,
    O,
>::get ](bv: &'a BitSlice<T, O>, idx: I) -> Option<<I as BitSliceIndex<'a, T, O>>::Immut>
    requires
        obeys_bitvec_model::<T, O>(),
        obeys_bitslice_get_model::<'a, T, O, I>(),
    returns
        bitslice_get_value(bv, idx),
;

/// For a `Range<usize>`, `get` returns `Some` of a bit-slice equal to the
/// sub-range `bitslice_view(bv)[start..end]` when
/// `0 <= start <= end <= bitslice_view(bv).len()`, and `None` otherwise.
pub broadcast axiom fn axiom_bitslice_get_range<'a, T: BitStore, O: BitOrder>(
    bv: &BitSlice<T, O>,
    range: Range<usize>,
)
    requires
        obeys_bitvec_model::<T, O>(),
    ensures
        #![trigger bitslice_get_value(bv, range)]
        match bitslice_get_value(bv, range) {
            Some(s) => {
                &&& 0 <= range.start <= range.end <= bitslice_view(bv).len()
                &&& bitslice_view(s) == bitslice_view(bv)[range.start..range.end]
            },
            None => !(0 <= range.start <= range.end <= bitslice_view(bv).len()),
        },
;

/// The first index holding a `0` bit, counted from the start of the slice.
pub assume_specification<T: BitStore, O: BitOrder>[ BitSlice::<T, O>::first_zero ](
    bv: &BitSlice<T, O>,
) -> (ret: Option<usize>)
    requires
        obeys_bitvec_model::<T, O>(),
    ensures
        match ret {
            Some(j) => {
                &&& is_first_zero(bitslice_view(bv), j as int)
                &&& j < bitslice_view(bv).len()
            },
            None => forall|i: int|
                #![trigger bitslice_view(bv)[i]]
                0 <= i < bitslice_view(bv).len() ==> bitslice_view(bv)[i],
        },
;

/// Views an element slice as a `BitSlice` over all bits of its elements in order `O`.
/// Panics if the slice length reaches `BitSlice::<T, O>::MAX_ELTS` (excluded by
/// `BitViewSpec::view_bits_req`, requiring `slice.len() * 8 * size_of::<T>() <= usize::MAX / 8`).
pub assume_specification<'a, T: BitStore, O: BitOrder>[ <[T] as BitView>::view_bits::<O> ](
    slice: &'a [T],
) -> (ret: &'a BitSlice<T, O>)
    ensures
        bitslice_view(ret).len() == slice@.len() * (8 * size_of::<T>()),
        forall|i: int|
            #![trigger bitslice_view(ret)[i]]
            0 <= i < bitslice_view(ret).len() ==> bitslice_view(ret)[i] == bitstore_bit::<T, O>(
                slice@[i / (8 * size_of::<T>() as int)],
                i % (8 * size_of::<T>() as int),
            ),
;

/// `BitSlice`'s `Index<Range<usize>>` precondition (`index_req`): `start <= end <= len`,
/// the condition under which range indexing does not panic.
pub broadcast axiom fn axiom_bitslice_index_range_req<T: BitStore, O: BitOrder>(
    bv: &BitSlice<T, O>,
    range: Range<usize>,
)
    requires
        obeys_bitvec_model::<T, O>(),
    ensures
        #![trigger <BitSlice<T, O> as IndexSpec<Range<usize>>>::index_req(bv, &range)]
        <BitSlice<T, O> as IndexSpec<Range<usize>>>::index_req(bv, &range) == (range.start
            <= range.end && range.end <= bitslice_view(bv).len()),
;

/// Borrows the sub-slice `bv[range.start..range.end]`. Panics if
/// `!(range.start <= range.end <= bitslice_view(bv).len())`.
pub assume_specification<'a, T: BitStore, O: BitOrder>[ <BitSlice<T, O> as Index<
    Range<usize>,
>>::index ](bv: &'a BitSlice<T, O>, range: Range<usize>) -> (ret: &'a <BitSlice<T, O> as Index<
    Range<usize>,
>>::Output)
    ensures
        obeys_bitvec_model::<T, O>() ==> bitslice_view(ret) == bitslice_view(
            bv,
        )[range.start..range.end],
;

/// Iterates over the indices of all `1` bits in `bv` in strictly ascending order.
pub assume_specification<'a, T: BitStore, O: BitOrder>[ BitSlice::<T, O>::iter_ones ](
    bv: &'a BitSlice<T, O>,
) -> (iter: IterOnes<'a, T, O>)
    requires
        obeys_bitvec_model::<T, O>(),
    ensures
        IteratorSpec::obeys_prophetic_iter_laws(&iter),
        IteratorSpec::produces(&iter) == Seq::new(
            IteratorSpec::remaining(&iter).len(),
            |i: int| true,
        ),
        IteratorSpec::decrease(&iter) == Some(IteratorSpec::remaining(&iter).len()),
        IteratorSpec::remaining(&iter).len() <= bitslice_view(bv).len(),
        forall|i: int, j: int|
            0 <= i < j < IteratorSpec::remaining(&iter).len() ==> IteratorSpec::remaining(&iter)[i]
                < IteratorSpec::remaining(&iter)[j],
        forall|i: int|
            0 <= i < IteratorSpec::remaining(&iter).len() ==> {
                let idx = #[trigger] IteratorSpec::remaining(&iter)[i];
                &&& idx < bitslice_view(bv).len()
                &&& bitslice_view(bv)[idx as int]
            },
        forall|k: int|
            0 <= k < bitslice_view(bv).len() && #[trigger] bitslice_view(bv)[k]
                ==> IteratorSpec::remaining(&iter).contains(k as usize),
    opens_invariants none
    no_unwind
;

} // verus!
