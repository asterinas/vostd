// SPDX-License-Identifier: MPL-2.0
//! External specification for [`::bit_field::BitField`](https://docs.rs/bit_field) on `u32`.
use vstd::{
    bits::low_bits_mask,
    prelude::*,
    std_specs::range::{slice_range_end, slice_range_start, slice_range_valid},
};

use core::ops::RangeBounds;

verus! {

pub assume_specification<R: RangeBounds<usize>>[ <u32 as ::bit_field::BitField>::get_bits ](
    word: &u32,
    range: R,
) -> u32
    requires
        slice_range_valid(&range, 32),
        slice_range_start(&range) < 32,
    returns
        ({
            let start = slice_range_start(&range);
            let width = slice_range_end(&range, 32) - start;
            (*word >> (start as u32)) & (low_bits_mask(width as nat) as u32)
        }),
;

} // verus!
