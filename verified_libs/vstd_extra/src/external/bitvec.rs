//! Concrete bitmaps used by `id-alloc` and `ostd::util::id_set`. The external
//! specifications below model the `bitvec` 1.0.1 operations delegated to by
//! these wrappers without exposing `bitvec`'s cyclic `BitStore`/`BitOrder`
//! traits to Verus.
#[cfg(target_pointer_width = "64")]
use vstd::std_specs::iter::IteratorSpec;
use vstd::{prelude::*, std_specs::core::IndexSpec};

#[cfg(target_pointer_width = "64")]
use crate::bits::u64_bit_is_set;
use crate::seq_extra::is_first_zero;

#[cfg(target_pointer_width = "64")]
use bitvec::{order::Lsb0, slice::IterOnes, view::BitView};
use bitvec::{slice::BitSlice, vec::BitVec};
use core::ops::{Index, Range};

#[derive(Clone)]
pub struct Bitmap<T>(BitVec<u8>, core::marker::PhantomData<T>);

impl Bitmap<u8> {
    pub fn with_capacity(capacity: usize) -> Self {
        Self(BitVec::with_capacity(capacity), core::marker::PhantomData)
    }

    pub fn resize(&mut self, len: usize, value: bool) {
        self.0.resize(len, value);
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn set(&mut self, index: usize, value: bool) {
        self.0.set(index, value);
    }

    pub fn get(&self, range: Range<usize>) -> Option<BitmapSlice<'_>> {
        self.0.get(range).map(BitmapSlice)
    }
}

impl Index<usize> for Bitmap<u8> {
    type Output = bool;

    fn index(&self, index: usize) -> &bool {
        &self.0[index]
    }
}

#[derive(Clone, Copy)]
pub struct BitmapSlice<'a>(&'a BitSlice<u8>);

impl BitmapSlice<'_> {
    pub fn first_zero(self) -> Option<usize> {
        self.0.first_zero()
    }
}

#[cfg(target_pointer_width = "64")]
#[derive(Clone, Copy)]
pub struct BitmapSliceU64<'a>(&'a BitSlice<u64, Lsb0>);

#[cfg(target_pointer_width = "64")]
impl<'a> BitmapSliceU64<'a> {
    #[inline]
    pub fn from_slice(slice: &'a [u64]) -> Self {
        Self(slice.view_bits::<Lsb0>())
    }

    #[inline]
    pub fn subslice(self, range: Range<usize>) -> Self {
        Self(&self.0[range])
    }

    #[inline]
    pub fn iter_ones(self) -> BitmapIterOnesU64<'a> {
        BitmapIterOnesU64(self.0.iter_ones())
    }
}

#[cfg(target_pointer_width = "64")]
#[derive(Clone)]
pub struct BitmapIterOnesU64<'a>(IterOnes<'a, u64, Lsb0>);

#[cfg(target_pointer_width = "64")]
impl<'a> Iterator for BitmapIterOnesU64<'a> {
    type Item = usize;

    #[inline]
    fn next(&mut self) -> Option<usize> {
        self.0.next()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct ExBitmap<T>(Bitmap<T>);

pub uninterp spec fn bitvec_view(b: &Bitmap<u8>) -> Seq<bool>;

/// bitvec reserves three bits of its length field to encode the bit offset.
pub broadcast axiom fn axiom_bitvec_len_bound(b: &Bitmap<u8>)
    ensures
        #[trigger] bitvec_view(b).len() <= (usize::MAX as int) / 8,
;

pub assume_specification[ Bitmap::with_capacity ](capacity: usize) -> (ret: Bitmap<u8>)
    requires
        capacity <= usize::MAX / 8,
    ensures
        bitvec_view(&ret).len() == 0,
;

pub assume_specification[ Bitmap::len ](b: &Bitmap<u8>) -> usize
    returns
        bitvec_view(b).len() as usize,
;

pub assume_specification[ Bitmap::resize ](b: &mut Bitmap<u8>, len: usize, value: bool)
    requires
        len <= usize::MAX / 8,
    ensures
        bitvec_view(final(b)).len() == len,
        forall|i: int|
            0 <= i < len ==> #[trigger] bitvec_view(final(b))[i] == (if i < bitvec_view(
                old(b),
            ).len() {
                bitvec_view(old(b))[i]
            } else {
                value
            }),
;

pub broadcast axiom fn axiom_bitvec_index_req(b: &Bitmap<u8>, i: usize)
    ensures
        #[trigger] <Bitmap<u8> as IndexSpec<usize>>::index_req(b, &i) == (i < bitvec_view(b).len()),
;

pub assume_specification[ Bitmap::index ](b: &Bitmap<u8>, index: usize) -> (ret: &bool)
    ensures
        index < bitvec_view(b).len() ==> *ret == bitvec_view(b)[index as int],
;

pub assume_specification[ Bitmap::set ](b: &mut Bitmap<u8>, index: usize, value: bool)
    requires
        index < bitvec_view(old(b)).len(),
    ensures
        bitvec_view(final(b)) == bitvec_view(old(b)).update(index as int, value),
;

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExBitmapSlice<'a>(BitmapSlice<'a>);

pub uninterp spec fn bitslice_view(s: BitmapSlice) -> Seq<bool>;

pub assume_specification<'a>[ Bitmap::get ](b: &'a Bitmap<u8>, range: Range<usize>) -> (ret: Option<
    BitmapSlice<'a>,
>)
    ensures
        match ret {
            Some(s) => range.start <= range.end <= bitvec_view(b).len() && bitslice_view(s)
                == bitvec_view(b)[range.start..range.end],
            None => !(range.start <= range.end <= bitvec_view(b).len()),
        },
;

pub assume_specification<'a>[ BitmapSlice::<'a>::first_zero ](s: BitmapSlice<'a>) -> (ret: Option<
    usize,
>)
    ensures
        match ret {
            Some(i) => is_first_zero(bitslice_view(s), i as int) && i < bitslice_view(s).len(),
            None => bitslice_view(s).all(|bit: bool| bit),
        },
;

#[cfg(target_pointer_width = "64")]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExBitmapSliceU64<'a>(BitmapSliceU64<'a>);

#[cfg(target_pointer_width = "64")]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExBitmapIterOnesU64<'a>(BitmapIterOnesU64<'a>);

#[cfg(target_pointer_width = "64")]
pub uninterp spec fn bitslice_u64_view(s: BitmapSliceU64) -> Seq<bool>;

#[cfg(target_pointer_width = "64")]
pub assume_specification<'a>[ BitmapSliceU64::<'a>::from_slice ](slice: &'a [u64]) -> (ret:
    BitmapSliceU64<'a>)
    requires
        slice@.len() * 64 <= usize::MAX / 8,
    ensures
        bitslice_u64_view(ret).len() == slice@.len() * 64,
        forall|i: int|
            #![trigger bitslice_u64_view(ret)[i]]
            0 <= i < bitslice_u64_view(ret).len() ==> bitslice_u64_view(ret)[i] == u64_bit_is_set(
                slice@[i / 64],
                i % 64,
            ),
    opens_invariants none
    no_unwind when slice@.len() * 64 <= usize::MAX / 8
;

#[cfg(target_pointer_width = "64")]
pub assume_specification<'a>[ BitmapSliceU64::<'a>::subslice ](
    s: BitmapSliceU64<'a>,
    range: Range<usize>,
) -> (ret: BitmapSliceU64<'a>)
    requires
        range.start <= range.end <= bitslice_u64_view(s).len(),
    ensures
        bitslice_u64_view(ret) == bitslice_u64_view(s)[range.start..range.end],
    opens_invariants none
    no_unwind when range.start <= range.end <= bitslice_u64_view(s).len()
;

#[cfg(target_pointer_width = "64")]
pub assume_specification<'a>[ BitmapSliceU64::<'a>::iter_ones ](s: BitmapSliceU64<'a>) -> (iter:
    BitmapIterOnesU64<'a>)
    ensures
        bitslice_u64_view(s).len() <= usize::MAX / 8,
        IteratorSpec::obeys_prophetic_iter_laws(&iter),
        IteratorSpec::produces(&iter) == Seq::new(
            IteratorSpec::remaining(&iter).len(),
            |i: int| true,
        ),
        IteratorSpec::decrease(&iter) == Some(IteratorSpec::remaining(&iter).len()),
        IteratorSpec::remaining(&iter).len() <= bitslice_u64_view(s).len(),
        forall|i: int, j: int|
            0 <= i < j < IteratorSpec::remaining(&iter).len() ==> IteratorSpec::remaining(&iter)[i]
                < IteratorSpec::remaining(&iter)[j],
        IteratorSpec::remaining(&iter).all(
            |idx: usize| idx < bitslice_u64_view(s).len() && bitslice_u64_view(s)[idx as int],
        ),
        forall|k: int|
            0 <= k < bitslice_u64_view(s).len() && #[trigger] bitslice_u64_view(s)[k]
                ==> IteratorSpec::remaining(&iter).contains(k as usize),
    opens_invariants none
    no_unwind
;

} // verus!
