use vstd::prelude::*;

verus! {

/// See [`Option::replace`](https://doc.rust-lang.org/1.100.0/core/option/enum.Option.html#method.replace).
///
/// TODO: Upstream this model; remove it when equivalent vstd support is available.
pub assume_specification<T>[ Option::<T>::replace ](opt: &mut Option<T>, value: T) -> (ret: Option<
    T,
>)
    ensures
        ret == *old(opt),
        *final(opt) == Some(value),
    opens_invariants none
    no_unwind
;

} // verus!
