//! Specs for stdlib methods on integer types that aren't covered by vstd.
use vstd::{
    arithmetic::power2::is_pow2,
    bytes::{spec_u16_to_le_bytes, spec_u32_to_le_bytes},
    math::abs,
    prelude::*,
};

verus! {

/// Little-endian bytes as implemented by core's uint_macros::to_le_bytes
/// (`to_le().to_ne_bytes()`), independent of the host endianness. Source:
/// Rust 1.100.0 (0ef1bc386), library/core/src/num/uint_macros.rs; the delegated
/// to_ne_bytes uses a transmute to the same-width byte array.
pub assume_specification[ u16::to_le_bytes ](value: u16) -> (bytes: [u8; 2])
    ensures
        bytes@ == spec_u16_to_le_bytes(value),
    opens_invariants none
    no_unwind
;

pub assume_specification[ u32::to_le_bytes ](value: u32) -> (bytes: [u8; 4])
    ensures
        bytes@ == spec_u32_to_le_bytes(value),
    opens_invariants none
    no_unwind
;

/// Spec for `<int_type>::is_power_of_two`. Returns true iff `self` is a positive
/// power of two, i.e., there exists `e: nat` with `pow2(e) == self`.
pub assume_specification[ u8::is_power_of_two ](self_: u8) -> (r: bool)
    returns
        is_pow2(self_ as int),
    opens_invariants none
    no_unwind
;

pub assume_specification[ u16::is_power_of_two ](self_: u16) -> (r: bool)
    returns
        is_pow2(self_ as int),
    opens_invariants none
    no_unwind
;

pub assume_specification[ u32::is_power_of_two ](self_: u32) -> (r: bool)
    returns
        is_pow2(self_ as int),
    opens_invariants none
    no_unwind
;

/// On a little-endian target, converting a native-endian `u32` to little endian is the identity.
#[cfg(target_endian = "little")]
pub assume_specification[ u32::to_le ](value: u32) -> u32
    returns
        value,
    opens_invariants none
    no_unwind
;

/// On a little-endian target, native-endian `u32` bytes equal little-endian bytes.
///
/// Audited against Rust 1.100.0 `library/core/src/num/uint_macros.rs` (`to_ne_bytes`,
/// which transmutes `self` to `[u8; 4]`).
/// See <https://doc.rust-lang.org/core/primitive.u32.html#method.to_ne_bytes>.
///
/// TODO: Upstream this model; remove it when equivalent vstd support is available.
#[cfg(target_endian = "little")]
pub assume_specification[ u32::to_ne_bytes ](value: u32) -> (bytes: [u8; 4])
    ensures
        bytes@ == spec_u32_to_le_bytes(value),
    opens_invariants none
    no_unwind
;

pub assume_specification[ u64::is_power_of_two ](self_: u64) -> (r: bool)
    returns
        is_pow2(self_ as int),
    opens_invariants none
    no_unwind
;

pub assume_specification[ usize::is_power_of_two ](self_: usize) -> (r: bool)
    returns
        is_pow2(self_ as int),
    opens_invariants none
    no_unwind
;

/// `usize::div_ceil` panics if `rhs` is zero; the precondition excludes that case.
pub assume_specification[ usize::div_ceil ](self_: usize, rhs: usize) -> usize
    requires
        rhs > 0,
    returns
        ((self_ + rhs - 1) / (rhs as int)) as usize,
    opens_invariants none
    no_unwind when rhs > 0
;

/// Rust 1.100.1, library/core/src/num/uint_macros.rs. Both checked shifts test
/// only the shift count, so a left shift may discard high bits and still succeed.
pub assume_specification[ u64::checked_shl ](value: u64, shift: u32) -> Option<u64>
    returns
        if shift < u64::BITS {
            Some(value << shift)
        } else {
            None
        },
    opens_invariants none
    no_unwind
;

pub assume_specification[ u64::checked_shr ](value: u64, shift: u32) -> Option<u64>
    returns
        if shift < u64::BITS {
            Some(value >> shift)
        } else {
            None
        },
    opens_invariants none
    no_unwind
;

/// Rust 1.100.1, library/core/src/num/int_macros.rs. Casting the wrapping
/// absolute value to u32 also yields the exact magnitude of i32::MIN.
pub assume_specification[ i32::unsigned_abs ](value: i32) -> u32
    returns
        abs(value as int) as u32,
    opens_invariants none
    no_unwind
;

} // verus!
