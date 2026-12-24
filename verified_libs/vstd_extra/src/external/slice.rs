use vstd::{layout::size_of, prelude::*, std_specs::iter::IteratorSpec};

use core::slice::Split;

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

/// Rust 1.100.1, `core/src/slice/specialize.rs`. The default implementation calls
/// `clone_from` on all but the last element, then moves `value` into the last slot.
/// `cloned_from` also covers this move and the copies used by specializations.
pub assume_specification<T: Clone>[ <[T]>::fill ](s: &mut [T], value: T)
    ensures
        final(s)@.len() == old(s)@.len(),
        forall|i: int|
            #![trigger final(s)@[i]]
            0 <= i < final(s)@.len() ==> cloned_from::<T>(value, old(s)@[i], final(s)@[i]),
;

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(P)]
pub struct ExSplit<'a, T: 'a, P: FnMut(&T) -> bool>(Split<'a, T, P>);

/// Start of field `i`, counting one separator after each preceding field.
/// At `fields.len()` this is one past the input length.
#[verifier::opaque]
pub open spec fn split_offset<T>(fields: Seq<&[T]>, i: nat) -> int
    recommends
        i <= fields.len(),
{
    fields[..i].fold_left(0int, |offset: int, field: &[T]| offset + field@.len() + 1)
}

/// Fields in source order, including empty fields at either end and between separators.
pub open spec fn split_fields<T>(s: Seq<T>, fields: Seq<&[T]>, sep: spec_fn(T) -> bool) -> bool {
    &&& split_offset(fields, 0) == 0
    &&& 1 <= fields.len() <= s.len() + 1
    &&& split_offset(fields, fields.len()) == s.len() + 1
    &&& forall|i: nat|
        i < fields.len() ==> {
            let field = #[trigger] fields[i as int];
            let start = split_offset(fields, i);
            let end = start + field@.len();
            &&& split_offset(fields, i + 1) == end + 1
            &&& 0 <= start <= end <= s.len()
            &&& field@ == s[start..end]
            &&& forall|j: int| start <= j < end ==> !sep(#[trigger] s[j])
            &&& if i + 1 < fields.len() {
                end < s.len() && sep(s[end])
            } else {
                end == s.len()
            }
        }
}

/// Rust 1.100.1, `core/src/slice/{mod,iter}.rs`: `split` stores the predicate.
/// `Split::next` consumes the first match and `finish` yields the last suffix once.
/// A stateful predicate can split differently in reverse. Only expose a single
/// partition when the predicate contract fixes one result per input element.
/// The predicate may diverge, so production flags are not assumed true.
/// For a maximal-length slice of zero-sized elements, `Split::size_hint`
/// can overflow when computing the upper bound `len() + 1`.
/// See <https://doc.rust-lang.org/1.100.1/core/primitive.slice.html#method.split>.
/// TODO: Upstream this model; remove it when equivalent vstd support is available.
pub assume_specification<'a, T, P: FnMut(&T) -> bool>[ <[T]>::split::<P> ](
    s: &'a [T],
    pred: P,
) -> (iter: Split<'a, T, P>)
    requires
        s@.all(|x: T| pred.requires((&x,))),
    ensures
        (size_of::<T>() > 0 || s@.len() < usize::MAX) && s@.all(
            |x: T| pred.ensures((&x,), true) != pred.ensures((&x,), false),
        ) ==> {
            &&& iter.obeys_prophetic_iter_laws()
            &&& iter.decrease() is Some
            &&& iter.produces().len() == iter.remaining().len()
            &&& split_fields(s@, iter.remaining(), |x: T| pred.ensures((&x,), true))
        },
    opens_invariants none
    no_unwind
;

} // verus!
