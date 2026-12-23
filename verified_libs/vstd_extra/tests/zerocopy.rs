// SPDX-License-Identifier: MPL-2.0
#![cfg(target_endian = "little")]
#![verifier::allow(unknown_automatic_derive)]

use vstd::{bytes::spec_u32_from_le_bytes, prelude::*};
use vstd_extra::{
    external::zerocopy::{
        FromBytesSpec, FromBytesSpecImpl, FromZerosSpec, IntoBytesSpec, decode_pod,
        lemma_array_obeys_zeroed_decoding, obeys_pod_roundtrip, obeys_zeroed_decoding,
        zeroed_bytes,
    },
    seq_extra::lemma_seq_to_array_view,
};

use zerocopy::{FromBytes, FromZeros, IntoBytes};

verus! {

#[repr(C)]
#[derive(Clone, Copy, FromBytes)]
pub struct Padded {
    pub tag: u8,
    pub value: u32,
}

global layout Padded is size == 8, align == 4;

// The derived decoder ignores the three implicit padding bytes at offsets 1..4.
#[verifier::assume_external_impl]
impl FromBytesSpecImpl for Padded {
    open spec fn obeys_from_bytes_spec() -> bool {
        true
    }

    open spec fn decode_bytes(bytes: Seq<u8>) -> Self {
        Padded { tag: bytes[0], value: spec_u32_from_le_bytes(bytes[4..8]) }
    }
}

fn padding_does_not_change_decoded_value() {
    let first = [1u8, 0, 0, 0, 2, 0, 0, 0];
    let second = [1u8, 255, 127, 64, 2, 0, 0, 0];
    let a = Padded::read_from_bytes(&first).unwrap();
    let b = Padded::read_from_bytes(&second).unwrap();
    assert(first@[4..8] =~= second@[4..8]);
    assert(a.tag == b.tag);
    assert(a.value == b.value);
    assert(a == b);
}

fn padding_free_roundtrip() {
    let bytes = [1u8, 2, 3, 4];
    let value = u32::read_from_bytes(&bytes).unwrap();
    let encoded = value.as_bytes();
    assert(encoded@ == bytes@);
}

fn array_roundtrip(bytes: &[u8])
    requires
        bytes.len() == size_of::<[u8; 4]>(),
{
    let value = <[u8; 4]>::read_from_bytes(bytes).unwrap();
    let encoded = value.as_bytes();
    assert(encoded@ == bytes@);
}

fn array_elements_decode_in_order(bytes: &[u8])
    requires
        bytes.len() == size_of::<[u32; 2]>(),
{
    broadcast use lemma_seq_to_array_view;

    let value = <[u32; 2]>::read_from_bytes(bytes).unwrap();
    assert(value@[0] == decode_pod::<u32>(bytes@[0..4]));
    assert(value@[1] == decode_pod::<u32>(bytes@[4..8]));
}

fn array_encoding_concatenates_elements(a: u32, b: u32) {
    let value = [a, b];
    let encoded = value.as_bytes();
    proof {
        reveal_with_fuel(Seq::<_>::flatten, 3);
        assert(encoded@ =~= a.object_bytes() + b.object_bytes());
    }
}

proof fn value_reads_back_from_its_encoding<T: FromBytes + IntoBytes>(value: T)
    requires
        obeys_pod_roundtrip::<T>(),
    ensures
        T::read_result(value.object_bytes(), value),
{
}

proof fn array_obeys_pod_roundtrip()
    ensures
        obeys_pod_roundtrip::<[u32; 2]>(),
{
}

fn failed_read_returns_source(bytes: &[u8])
    requires
        bytes.len() == 3,
{
    match u32::read_from_bytes(bytes) {
        Ok(_) => assert(false),
        Err(error) => {
            let source = error.into_src();
            assert(source == bytes);
        },
    }
    match u32::read_from_prefix(bytes) {
        Ok(_) => assert(false),
        Err(error) => {
            let source = error.into_src();
            assert(source == bytes);
        },
    }
}

fn zeroed_matches_reading_zero_bytes(bytes: &[u8])
    requires
        bytes@ == zeroed_bytes::<u32>(),
{
    let zeroed = u32::new_zeroed();
    let read = u32::read_from_bytes(bytes).unwrap();
    assert(zeroed == read);
}

fn zeroed_array_has_zeroed_elements() {
    broadcast use lemma_seq_to_array_view;

    let value = <[u32; 2]>::new_zeroed();
    assert(value@[1] == u32::new_zeroed_spec());
}

proof fn array_obeys_zeroed_decoding()
    requires
        size_of::<[u32; 2]>() == 8,
    ensures
        obeys_zeroed_decoding::<[u32; 2]>(),
{
    lemma_array_obeys_zeroed_decoding::<u32, 2>();
}

} // verus!
