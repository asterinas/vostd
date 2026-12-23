// SPDX-License-Identifier: MPL-2.0
#![feature(proc_macro_hygiene)]
#![allow(unused_macros)]
#![cfg_attr(not(test), no_std)]
#![allow(rustdoc::invalid_rust_codeblocks)]
#![allow(rustdoc::invalid_html_tags)]
#![allow(rustdoc::broken_intra_doc_links)]

use vstd::{
    arithmetic::{div_mod::*, mul::*, power::pow, power2::*},
    bits::*,
    pervasive::trigger,
    prelude::*,
};
use vstd_extra::prelude::*;

/// An extension trait for Rust integer types, including `u8`, `u16`, `u32`,
/// `u64`, and `usize`, to provide methods to make integers aligned to a
/// power of two.
pub trait AlignExt {
    /// Returns to the smallest number that is greater than or equal to
    /// `self` and is a multiple of the given power of two.
    ///
    /// The method panics if `power_of_two` is not a
    /// power of two or is smaller than 2 or the calculation overflows
    /// because `self` is too large.
    ///
    /// # Examples
    ///
    /// ```
    /// use crate::align_ext::AlignExt;
    /// assert_eq!(12usize.align_up(2), 12);
    /// assert_eq!(12usize.align_up(4), 12);
    /// assert_eq!(12usize.align_up(8), 16);
    /// assert_eq!(12usize.align_up(16), 16);
    /// ```
    fn align_up(self, power_of_two: Self) -> Self;

    /// Returns to the greatest number that is smaller than or equal to
    /// `self` and is a multiple of the given power of two.
    ///
    /// The method panics if `power_of_two` is not a
    /// power of two or is smaller than 2 or the calculation overflows
    /// because `self` is too large. In release mode,
    ///
    /// # Examples
    ///
    /// ```
    /// use crate::align_ext::AlignExt;
    /// assert_eq!(12usize.align_down(2), 12);
    /// assert_eq!(12usize.align_down(4), 12);
    /// assert_eq!(12usize.align_down(8), 8);
    /// assert_eq!(12usize.align_down(16), 0);
    /// ```
    fn align_down(self, power_of_two: Self) -> Self;
}

macro_rules! call_lemma_low_bits_mask_is_mod {
    (u8, $x:expr, $n:expr) => {
        lemma_u8_low_bits_mask_is_mod($x, $n)
    };
    (u16, $x:expr, $n:expr) => {
        lemma_u16_low_bits_mask_is_mod($x, $n)
    };
    (u32, $x:expr, $n:expr) => {
        lemma_u32_low_bits_mask_is_mod($x, $n)
    };
    (u64, $x:expr, $n:expr) => {
        lemma_u64_low_bits_mask_is_mod($x, $n)
    };
    (usize, $x:expr, $n:expr) => {
        lemma_usize_low_bits_mask_is_mod($x, $n)
    };
}

macro_rules! impl_align_ext {
    ($( $uint_type:ty ),+,) => {
        $(
            /// # Verified Properties
            /// ## Safety
            /// The implementation is written in safe Rust and there is no undefined behavior.
            /// ## Functional correctness
            /// The implementation meets the specification given in the trait `AlignExt`.
            #[verus_verify]
            impl AlignExt for $uint_type {
                /// ## Preconditions
                /// - `self + (align - 1)` does not overflow.
                /// - `align` is a power of two `>= 2`.
                /// ## Postconditions
                /// - The return value is the smallest number that is greater
                ///   than or equal to `self` and is a multiple of `align`.
                #[inline]
                #[verus_spec(ret =>
                    requires
                        self + (align - 1) <= $uint_type::MAX,
                        align >= 2,
                        is_pow2(align as int),
                    ensures
                        ret >= self,
                        ret % align == 0,
                        ret == nat_align_up(self as nat, align as nat),
                        forall |n: nat| !(n>=self && #[trigger] (n % align as nat) == 0) || (ret <= n),
                )]
                fn align_up(self, align: Self) -> Self {
                    assert!(align.is_power_of_two() && align >= 2);
                    proof!{
                        is_pow2_equiv(align as int);
                        let x_int = self + align - 1;
                        let x = x_int as Self;
                        if self as int % align as int == 0 {
                            assert((align - 1) % align as int == align - 1) by {
                                lemma_small_mod((align - 1) as nat, align as nat);
                            }
                            assert(x_int % align as int == align - 1) by {
                                lemma_mod_adds(self as int, align - 1, align as int);
                            }
                        } else {
                            let q = self as int / align as int;
                            let r = self as int % align as int;
                            lemma_fundamental_div_mod(self as int, align as int);
                            assert(self == q * align + r) by {
                                lemma_mul_is_commutative(align as int, q);
                            }

                            assert((q + 1) * align == q * align + align) by {
                                lemma_mul_is_distributive_add_other_way(align as int, q, 1);
                            }
                            assert(((q + 1) * align) % align as int == 0) by {
                                lemma_mod_multiples_basic(q + 1, align as int);
                            }
                            assert((r - 1) % align as int == r - 1) by {
                                lemma_small_mod((r - 1) as nat, align as nat);
                            }
                            assert(x_int == (q + 1) * align + (r - 1));
                            assert(x_int % align as int == (r - 1)) by {
                                lemma_mod_adds((q + 1) * align, r - 1, align as int);
                            }
                        }

                        lemma_low_bits_mask_values();
                        let mask = (align - 1) as Self;
                        let e = choose |e: nat| pow(2, e) == align;
                        lemma_pow2(e);
                        assert(e < $uint_type::BITS) by {
                            if e >= $uint_type::BITS {
                                lemma_pow2_strictly_increases($uint_type::BITS as nat, e);
                                lemma2_to64();
                            }
                        }
                        call_lemma_low_bits_mask_is_mod!($uint_type, x, e);
                        assert(x == (x & mask) + (x & !mask)) by (bit_vector);
                        lemma_nat_align_up_sound(self as nat, align as nat);
                    }
                    self.checked_add(align - 1).unwrap() & !(align - 1)
                }

                /// ## Preconditions
                /// - `align` is a power of two `>= 2`.
                /// ## Postconditions
                /// - The return value is the greatest number that is smaller than or equal to `self` and is a multiple of `align`.
                #[inline]
                #[verus_spec(ret =>
                    requires
                        align >= 2,
                        is_pow2(align as int),
                    ensures
                        ret <= self,
                        ret % align == 0,
                        ret == nat_align_down(self as nat, align as nat),
                        forall |n: nat|  !(n<=self && #[trigger] (n % align as nat) == 0) || (ret >= n),
                )]
                fn align_down(self, align: Self) -> Self {
                    assert!(align.is_power_of_two() && align >= 2);
                    proof!{
                        is_pow2_equiv(align as int);
                        lemma_low_bits_mask_values();
                        let mask = (align - 1) as Self;
                        let e = choose |e: nat| pow(2, e) == align;
                        lemma_pow2(e);
                        assert(e < $uint_type::BITS) by {
                            if e >= $uint_type::BITS {
                                lemma_pow2_strictly_increases($uint_type::BITS as nat, e);
                                lemma2_to64();
                            }
                        }
                        call_lemma_low_bits_mask_is_mod!($uint_type, self, e);
                        assert(self == (self & mask) + (self & !mask)) by (bit_vector);
                        assert((self & !mask) as nat == nat_align_down(self as nat, align as nat));
                        lemma_nat_align_down_sound(self as nat, align as nat);
                    }
                    self & !(align - 1)
                }
        }
            )*
    }
}

impl_align_ext! {
    u8,
    u16,
    u32,
    u64,
    usize,
}

/* #[cfg(test)] */
mod test {
    use super::*;

    /* #[test] */
    #[verus_verify]
    fn align_up() {
        let input_ns = [0usize, 1, 2, 9, 15, 21, 32, 47, 50];
        let input_as = [2usize, 2, 2, 2, 4, 4, 8, 8, 8];
        let output_ns = [0usize, 2, 2, 10, 16, 24, 32, 48, 56];

        #[verus_spec(invariant
            forall|j: int| #![trigger input_as[j]] 0 <= j < input_ns.len() ==> {
                let n = input_ns[j] as nat;
                let a = input_as[j];
                &&& n + (a - 1) <= usize::MAX
                &&& match a {
                    2 => output_ns[j] == nat_align_up(n, 2),
                    4 => output_ns[j] == nat_align_up(n, 4),
                    8 => output_ns[j] == nat_align_up(n, 8),
                    _ => false,
                }
            },
        )]
        for i in 0..input_ns.len() {
            let n = input_ns[i];
            let a = input_as[i];
            let n2 = output_ns[i];
            proof! {
                lemma_pow2_is_pow2_to64();
            }
            assert!(n.align_up(a) == n2);
        }
    }

    /* #[test] */
    #[verus_verify]
    fn align_down() {
        let input_ns = [0usize, 1, 2, 9, 15, 21, 32, 47, 50];
        let input_as = [2usize, 2, 2, 2, 4, 4, 8, 8, 8];
        let output_ns = [0usize, 0, 2, 8, 12, 20, 32, 40, 48];

        #[verus_spec(invariant
            forall|j: int| #![trigger input_as[j]] 0 <= j < input_ns.len() ==> {
                let n = input_ns[j] as nat;
                let a = input_as[j];
                match a {
                    2 => output_ns[j] == nat_align_down(n, 2),
                    4 => output_ns[j] == nat_align_down(n, 4),
                    8 => output_ns[j] == nat_align_down(n, 8),
                    _ => false,
                }
            },
        )]
        for i in 0..input_ns.len() {
            let n = input_ns[i];
            let a = input_as[i];
            let n2 = output_ns[i];
            proof! {
                lemma_pow2_is_pow2_to64();
            }
            assert!(n.align_down(a) == n2);
        }
    }
}
