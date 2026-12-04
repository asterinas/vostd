// SPDX-License-Identifier: MPL-2.0
#![cfg(target_endian = "little")]
#![verifier::allow(unknown_automatic_derive)]

use vstd::{bytes::spec_u32_from_le_bytes, prelude::*};
use vstd_extra::external::zerocopy::{FromBytesSpec, FromBytesSpecImpl, IntoBytesSpec};

use zerocopy::{FromBytes, IntoBytes};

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

} // verus!
