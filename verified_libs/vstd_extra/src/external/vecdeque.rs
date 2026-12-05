use vstd::prelude::*;

use alloc::collections::VecDeque;
use core::alloc::Allocator;

verus! {

/// See [`VecDeque::is_empty`](https://doc.rust-lang.org/1.100.0/alloc/collections/vec_deque/struct.VecDeque.html#method.is_empty).
///
/// TODO: Upstream this model; remove it when equivalent vstd support is available.
pub assume_specification<T, A: Allocator>[ VecDeque::<T, A>::is_empty ](
    deque: &VecDeque<T, A>,
) -> bool
    returns
        deque@.len() == 0,
    opens_invariants none
    no_unwind
;

} // verus!
