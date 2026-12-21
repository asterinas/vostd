//! Concrete bitmap used by id-alloc. The external specifications below model
//! the bitvec 1.0.1 operations delegated to by these methods.
use vstd::{prelude::*, std_specs::core::IndexSpec};

use crate::seq_extra::is_first_zero;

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

} // verus!
