//! Trusted specifications for standard-library `Vec` operations missing from `vstd`.
use alloc::vec::Vec;
use core::{
    alloc::Allocator,
    ops::{Index, IndexMut},
    slice::SliceIndex,
};
use vstd::prelude::*;

verus! {

/// Rust 1.100.0, library/alloc/src/slice.rs: preserves length and clones elements.
/// Clone/allocation may panic.
///
/// TODO: Upstream this slice model to Verus after validation in the bzImage decoder.
/// Remove it when vstd provides an equivalent contract.
pub assume_specification<T: Clone>[ <[T]>::to_vec ](slice: &[T]) -> (result: Vec<T>)
    ensures
        result@.len() == slice@.len(),
        forall|i: int| 0 <= i < result@.len() ==> cloned(slice@[i], #[trigger] result@[i]),
;

/// `Vec` delegates mutable indexing to its element slice. Reuse the slice
/// index's contract, including its bounds and updates to the borrowed elements.
pub assume_specification<T, I: SliceIndex<[T]>, A: Allocator>[ <Vec<T, A> as IndexMut<
    I,
>>::index_mut ](vec: &mut Vec<T, A>, index: I) -> (output: &mut <Vec<T, A> as Index<I>>::Output)
    ensures
        exists|slice: &mut [T]| #[trigger]
            slice@ == old(vec)@ && final(slice)@ == final(vec)@ && call_ensures(
                <I as SliceIndex<[T]>>::index_mut,
                (index, slice),
                output,
            ),
;

} // verus!
