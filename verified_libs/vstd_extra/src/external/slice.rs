use vstd::{layout::size_of, prelude::*};

verus! {

/// Rust 1.100.0, library/core/src/convert/mod.rs: AsMut<[T]> for [T]
/// returns `self`. The reborrow preserves the entire slice on return and
/// propagates all subsequent mutations back to the receiver without panicking.
pub assume_specification<T>[ <[T] as AsMut<[T]>>::as_mut ](slice: &mut [T]) -> (ret: &mut [T])
    ensures
        ret@ == old(slice)@,
        final(slice)@ == final(ret)@,
    opens_invariants none
    no_unwind
;

/// Rust 1.100.1, core/src/slice/{mod,raw}.rs. The cast in `as_ptr` returns
/// the data pointer. A valid slice's byte extent cannot wrap the address space.
/// Verus compares shared slices by value, so the address cannot be a function
/// of the slice.
pub assume_specification<T>[ <[T]>::as_ptr ](s: &[T]) -> (r: *const T)
    ensures
        r.addr() != 0,
        r.addr() + s.len() * size_of::<T>() <= usize::MAX,
    opens_invariants none
    no_unwind
;

pub uninterp spec fn as_mut_ptr_spec<T>(s: &mut [T]) -> *mut T;

pub assume_specification<T>[ <[T]>::as_mut_ptr ](s: &mut [T]) -> (r: *mut T)
    ensures
        r == as_mut_ptr_spec(s),
    no_unwind
;

/// Spec for `core::slice::from_raw_parts`. We promise only that the resulting
/// slice has the requested length and that the call does not unwind.
/// The caller must uphold Rust's safety contract.
pub assume_specification<'a, T>[ core::slice::from_raw_parts::<'a, T> ](
    data: *const T,
    len: usize,
) -> (ret: &'a [T])
    ensures
        ret.len() == len,
    no_unwind
;

/// Spec for `core::slice::from_raw_parts_mut`. As above.
pub assume_specification<'a, T>[ core::slice::from_raw_parts_mut::<'a, T> ](
    data: *mut T,
    len: usize,
) -> (ret: &'a mut [T])
    ensures
        ret.len() == len,
    no_unwind
;

/// Fills every element with a clone of `value`; the length is unchanged.
///
/// Fills in place with no allocation, so there is no input-dependent panic; a panicking
/// `T::clone` is assumed away by `cloned`.
pub assume_specification<T: Clone>[ <[T]>::fill ](s: &mut [T], value: T)
    ensures
        final(s)@.len() == old(s)@.len(),
        forall|i: int|
            #![trigger final(s)@[i]]
            0 <= i < final(s)@.len() ==> cloned::<T>(value, final(s)@[i]),
;

} // verus!
