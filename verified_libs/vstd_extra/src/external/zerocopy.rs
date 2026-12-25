// SPDX-License-Identifier: MPL-2.0
//! Audited models of zerocopy 0.8.66's default byte conversion methods.
//!
//! The audit gates default to false: a trait bound alone does not
//! authorize these contracts for user-written overrides. The implementations
//! below and `trusted_zerocopy_pod!` opt in only types using zerocopy's defaults.
use vstd::{layout::spec_size_of_val, prelude::*};
use zerocopy::{FromBytes, FromZeros, Immutable, IntoBytes, KnownLayout, SizeError, TryFromBytes};

use crate::seq_extra::seq_to_array;

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(Src)]
#[verifier::reject_recursive_types(Dst)]
pub struct ExSizeError<Src, Dst: ?Sized>(SizeError<Src, Dst>);

/// The source value that a failed conversion hands back to the caller.
pub uninterp spec fn size_error_src<Src, Dst: ?Sized>(error: SizeError<Src, Dst>) -> Src;

#[verifier::when_used_as_spec(size_error_src)]
pub assume_specification<Src, Dst: ?Sized>[ SizeError::<Src, Dst>::into_src ](
    error: SizeError<Src, Dst>,
) -> Src
    returns
        size_error_src(error),
    opens_invariants none
    no_unwind
;

pub open spec fn pod_bytes<T: IntoBytes>(value: T) -> Seq<u8> {
    value.object_bytes()
}

pub open spec fn decode_pod<T: FromBytes>(bytes: Seq<u8>) -> T {
    T::decode_bytes(bytes)
}

/// Reading and encoding are inverse relations: a value read from `bytes` encodes
/// back to `bytes`, and every value can be read back from its own encoding.
pub open spec fn obeys_pod_roundtrip<T: FromBytes + IntoBytes>() -> bool {
    forall|bytes: Seq<u8>, value: T| #[trigger]
        T::read_result(bytes, value) <==> value.object_bytes() == bytes
}

/// The all-zero byte image of a `T`.
pub open spec fn zeroed_bytes<T>() -> Seq<u8> {
    seq![0u8; size_of::<T>() as nat]
}

/// `FromZeros` and `FromBytes` agree: the zeroed value is the one decoded from
/// all-zero bytes.
pub open spec fn obeys_zeroed_decoding<T: FromBytes>() -> bool {
    T::new_zeroed_spec() == T::decode_bytes(zeroed_bytes::<T>())
}

#[verifier::external_trait_specification]
pub unsafe trait ExImmutable {
    type ExternalTraitSpecificationFor: Immutable;
}

#[verifier::external_trait_specification]
pub unsafe trait ExKnownLayout {
    type ExternalTraitSpecificationFor: KnownLayout;
}

#[verifier::external_trait_specification]
pub unsafe trait ExTryFromBytes {
    type ExternalTraitSpecificationFor: TryFromBytes;
}

// The derived `IntoBytes` impl carries this compile-time padding check as a
// bound. Declare it so Verus can import the impl after Rust checks the layout.
#[verifier::external_trait_specification]
pub trait ExPaddingFree<T: ?Sized, const PADDING_BYTES: usize> {
    type ExternalTraitSpecificationFor: zerocopy::util::macro_util::PaddingFree<T, PADDING_BYTES>;
}

#[verifier::external_trait_specification]
#[verifier::external_trait_extension(FromZerosSpec via FromZerosSpecImpl)]
pub unsafe trait ExFromZeros: TryFromBytes {
    type ExternalTraitSpecificationFor: FromZeros;

    open spec fn obeys_from_zero_spec() -> bool {
        false
    }

    /// The value whose bytes are all zero. See [`obeys_zeroed_decoding`] for its
    /// relation to [`FromBytesSpec::decode_bytes`].
    spec fn new_zeroed_spec() -> Self where Self: Sized;

    fn new_zeroed() -> (r: Self) where Self: Sized
        requires
            Self::obeys_from_zero_spec(),
        ensures
            r == Self::new_zeroed_spec(),
        opens_invariants none
        no_unwind when Self::obeys_from_zero_spec()
    ;
}

#[verifier::external_trait_specification]
#[verifier::external_trait_extension(FromBytesSpec via FromBytesSpecImpl)]
pub unsafe trait ExFromBytes: FromZeros {
    type ExternalTraitSpecificationFor: FromBytes;

    /// Decoding may ignore padding, so different byte sequences can yield the same value.
    spec fn decode_bytes(bytes: Seq<u8>) -> Self where Self: Sized;

    /// Additional guarantees supplied by an audited implementation.
    open spec fn read_result(bytes: Seq<u8>, value: Self) -> bool where Self: Sized {
        true
    }

    open spec fn obeys_from_bytes_spec() -> bool {
        false
    }

    fn read_from_bytes(source: &[u8]) -> (r: Result<Self, SizeError<&[u8], Self>>) where Self: Sized
        requires
            Self::obeys_from_bytes_spec(),
        ensures
            r is Ok <==> source.len() == size_of::<Self>(),
            r matches Ok(value) ==> value == Self::decode_bytes(source@) && Self::read_result(
                source@,
                value,
            ),
            r matches Err(error) ==> error.into_src() == source,
        opens_invariants none
        no_unwind when Self::obeys_from_bytes_spec()
    ;

    fn read_from_prefix(source: &[u8]) -> (r: Result<(Self, &[u8]), SizeError<&[u8], Self>>) where
        Self: Sized,

        requires
            Self::obeys_from_bytes_spec(),
        ensures
            r is Ok <==> source.len() >= size_of::<Self>(),
            r matches Ok((value, rest)) ==> value == Self::decode_bytes(
                source@[..size_of::<Self>()],
            ) && Self::read_result(source@[..size_of::<Self>()], value) && rest@
                == source@[size_of::<Self>()..],
            r matches Err(error) ==> error.into_src() == source,
        opens_invariants none
        no_unwind when Self::obeys_from_bytes_spec()
    ;
}

#[verifier::external_trait_specification]
#[verifier::external_trait_extension(IntoBytesSpec via IntoBytesSpecImpl)]
pub unsafe trait ExIntoBytes {
    type ExternalTraitSpecificationFor: IntoBytes;

    /// Byte representation of an audited, padding-free value.
    spec fn object_bytes(&self) -> Seq<u8>;

    open spec fn obeys_into_bytes_spec() -> bool {
        false
    }

    fn as_bytes(&self) -> (bytes: &[u8]) where Self: Immutable
        requires
            Self::obeys_into_bytes_spec(),
        ensures
            bytes@ == self.object_bytes(),
            bytes@.len() == spec_size_of_val::<Self>(self),
        opens_invariants none
        no_unwind when Self::obeys_into_bytes_spec()
    ;

    fn as_mut_bytes(&mut self) -> (bytes: &mut [u8]) where Self: FromBytes
        requires
            Self::obeys_into_bytes_spec(),
        ensures
            bytes@.len() == spec_size_of_val::<Self>(old(self)),
            bytes@ == old(self).object_bytes(),
            final(bytes)@ == final(self).object_bytes(),
        opens_invariants none
        no_unwind when Self::obeys_into_bytes_spec()
    ;
}

/// Byte decoder shared by the `FromZeros` and `FromBytes` models registered with
/// `trusted_zerocopy_pod!`. It has no trait bound because the model of `FromZeros`,
/// a supertrait of `FromBytes`, cannot refer to `FromBytesSpec::decode_bytes`.
/// Use `decode_bytes` elsewhere.
pub uninterp spec fn trusted_decode_bytes<T>(bytes: Seq<u8>) -> T;

} // verus!
/// Registers a reviewed, padding-free type using derived zerocopy methods.
/// Do not use for manual implementations or types with ghost or tracked fields.
#[macro_export]
macro_rules! trusted_zerocopy_pod {
    ($($ty:ty),+ $(,)?) => {
        ::vstd::prelude::verus! {
        $(#[verifier::assume_external_impl]
        impl $crate::external::zerocopy::IntoBytesSpecImpl for $ty {
            uninterp spec fn object_bytes(&self) -> ::vstd::seq::Seq<u8>;
            open spec fn obeys_into_bytes_spec() -> bool { true }
        }
        #[verifier::assume_external_impl]
        impl $crate::external::zerocopy::FromZerosSpecImpl for $ty {
            open spec fn obeys_from_zero_spec() -> bool { true }
            open spec fn new_zeroed_spec() -> Self {
                $crate::external::zerocopy::trusted_decode_bytes::<Self>(
                    $crate::external::zerocopy::zeroed_bytes::<Self>(),
                )
            }
        }
        #[verifier::assume_external_impl]
        impl $crate::external::zerocopy::FromBytesSpecImpl for $ty {
            open spec fn decode_bytes(bytes: ::vstd::seq::Seq<u8>) -> Self {
                $crate::external::zerocopy::trusted_decode_bytes::<Self>(bytes)
            }
            open spec fn read_result(bytes: ::vstd::seq::Seq<u8>, value: Self) -> bool {
                $crate::external::zerocopy::IntoBytesSpec::object_bytes(&value) == bytes
            }
            open spec fn obeys_from_bytes_spec() -> bool { true }
        })+
    }
};
}
trusted_zerocopy_pod!(
    u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize
);

verus! {

#[verifier::assume_external_impl]
impl<T: IntoBytes, const N: usize> IntoBytesSpecImpl for [T; N] {
    /// Array elements are contiguous, so their encodings are concatenated in order.
    open spec fn object_bytes(&self) -> Seq<u8> {
        self@.flat_map(|elem: T| elem.object_bytes())
    }

    open spec fn obeys_into_bytes_spec() -> bool {
        T::obeys_into_bytes_spec()
    }
}

#[verifier::assume_external_impl]
impl<T: FromZeros, const N: usize> FromZerosSpecImpl for [T; N] {
    open spec fn obeys_from_zero_spec() -> bool {
        T::obeys_from_zero_spec()
    }

    open spec fn new_zeroed_spec() -> Self {
        seq_to_array(seq![T::new_zeroed_spec(); N as nat])
    }
}

// This array read model covers audited, padding-free elements only.
// Arrays of padded elements do not have an audited read contract here.
#[verifier::assume_external_impl]
impl<T: FromBytes + IntoBytes, const N: usize> FromBytesSpecImpl for [T; N] {
    /// Each element is decoded from its own `size_of::<T>()` bytes.
    open spec fn decode_bytes(bytes: Seq<u8>) -> Self {
        seq_to_array(
            Seq::new(
                N as nat,
                |i: int| T::decode_bytes(bytes[i * size_of::<T>()..(i + 1) * size_of::<T>()]),
            ),
        )
    }

    open spec fn read_result(bytes: Seq<u8>, value: Self) -> bool {
        T::obeys_into_bytes_spec() ==> IntoBytesSpec::object_bytes(&value) == bytes
    }

    open spec fn obeys_from_bytes_spec() -> bool {
        T::obeys_from_bytes_spec()
    }
}

/// Arrays inherit [`obeys_zeroed_decoding`] from their elements. `vstd` does not
/// axiomatize array sizes, so callers supply the size equation.
pub proof fn lemma_array_obeys_zeroed_decoding<T: FromBytes + IntoBytes, const N: usize>()
    requires
        obeys_zeroed_decoding::<T>(),
        size_of::<[T; N]>() == N * size_of::<T>(),
    ensures
        obeys_zeroed_decoding::<[T; N]>(),
{
    let size = size_of::<T>() as int;
    let bytes = zeroed_bytes::<[T; N]>();
    assert forall|i: int| 0 <= i < N implies #[trigger] bytes[i * size..(i + 1) * size]
        == zeroed_bytes::<T>() by {
        assert(0 <= i * size <= (i + 1) * size <= N * size && (i + 1) * size - i * size == size)
            by (nonlinear_arith)
            requires
                0 <= i < N,
                0 <= size,
        ;
        assert(bytes[i * size..(i + 1) * size] =~= zeroed_bytes::<T>());
    }
    assert(seq![T::new_zeroed_spec(); N as nat] =~= Seq::new(
        N as nat,
        |i: int| T::decode_bytes(bytes[i * size_of::<T>()..(i + 1) * size_of::<T>()]),
    ));
}

} // verus!
/// Registers an audited derived `IntoBytes` implementation for PE headers.
#[macro_export]
macro_rules! trusted_zerocopy_as_bytes {
    ($module:ident, $($ty:ident),+ $(,)?) => {
        mod $module {
            use ::vstd::prelude::*;
            use $crate::external::zerocopy::IntoBytesSpecImpl;

            use super::{ $($ty),+ };

            verus! {
                $(#[verifier::assume_external_impl]
                impl IntoBytesSpecImpl for $ty {
                    uninterp spec fn object_bytes(&self) -> Seq<u8>;
                    open spec fn obeys_into_bytes_spec() -> bool {
                        true
                    }
                })+
            }
        }
    };
}
