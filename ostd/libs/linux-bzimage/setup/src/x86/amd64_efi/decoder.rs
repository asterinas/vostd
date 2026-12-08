// SPDX-License-Identifier: MPL-2.0
//! This module is used to decompress payload.
use vstd::{prelude::*, std_specs::convert::TryFromSpecImpl};
use vstd_extra::external::miniz_oxide::{
    has_gzip_prefix, has_zlib_prefix, inflate_capacity_fits, raw_decoded, zlib_decoded,
};

extern crate alloc;

use alloc::vec::Vec;
use core::convert::TryFrom;

use miniz_oxide::inflate::{decompress_to_vec, decompress_to_vec_zlib};

#[verus_verify]
/* Verus requires public visibility. Origin Rust: enum MagicNumber { */
pub enum MagicNumber {
    Elf,
    Gzip,
    Zlib,
}

#[verus_verify]
#[derive(Debug)]
/* Verus requires a public error type. Origin Rust: struct InvalidMagicNumber; */
pub struct InvalidMagicNumber;

#[verus_verify]
impl TryFrom<&[u8]> for MagicNumber {
    type Error = InvalidMagicNumber;

    #[verus_spec(returns magic_number(slice@))]
    fn try_from(slice: &[u8]) -> Result<Self, Self::Error> {
        /* Verus lacks slice rest patterns. Origin Rust:
         * match *slice {
         *     [0x7F, 0x45, 0x4C, 0x46, ..] => Ok(Self::Elf),
         *     [0x1F, 0x8B, ..] => Ok(Self::Gzip),
         *     [0x78, 0x9C, ..] => Ok(Self::Zlib),
         *     _ => Err(InvalidMagicNumber),
         * } */
        if slice.len() >= 4
            && slice[0] == 0x7F
            && slice[1] == 0x45
            && slice[2] == 0x4C
            && slice[3] == 0x46
        {
            proof! { assert(slice@[..4] =~= seq![0x7fu8, 0x45u8, 0x4cu8, 0x46u8]); }
            Ok(Self::Elf)
        } else if slice.len() >= 2 && slice[0] == 0x1F && slice[1] == 0x8B {
            proof! { assert(slice@[..2] =~= seq![0x1fu8, 0x8bu8]); }
            Ok(Self::Gzip)
        } else if slice.len() >= 2 && slice[0] == 0x78 && slice[1] == 0x9C {
            proof! { assert(slice@[..2] =~= seq![0x78u8, 0x9cu8]); }
            Ok(Self::Zlib)
        } else {
            Err(InvalidMagicNumber)
        }
    }
}

/// Detects the format used to encode the payload and decodes the payload accordingly.
#[verifier::auto_ext_equal(ensures)]
#[verus_spec(result =>
    requires
        decoded_payload(payload@) matches Some(plain) && match magic_number(payload@) {
            Ok(MagicNumber::Gzip) => inflate_capacity_fits(
                (payload.len() - gzip_body_start(payload@)) as nat, plain.len(),
            ),
            Ok(MagicNumber::Zlib) => inflate_capacity_fits(payload@.len(), plain.len()),
            _ => true,
        },
    ensures result@ == decoded_payload(payload@)->0,
)]
pub(super) fn decode_payload(payload: &[u8]) -> Vec<u8> {
    let magic = MagicNumber::try_from(payload).unwrap();
    match magic {
        MagicNumber::Elf => payload.to_vec(),
        // `miniz_oxide` does not parse the gzip wrapper, so strip the header and
        // inflate the raw DEFLATE body (the trailing footer is ignored, as
        // inflation stops at the end of the DEFLATE stream).
        MagicNumber::Gzip => decompress_to_vec(strip_gzip_header(payload)).unwrap(),
        MagicNumber::Zlib => decompress_to_vec_zlib(payload).unwrap(),
    }
}

/// Parses the gzip header and returns the remaining bytes.
///
/// # Panics
///
/// Panics if `buf` contains an invalid or incomplete gzip header.
#[verus_spec(body =>
    requires gzip_body_start(buf@) <= buf.len(),
    ensures body@ == buf@[gzip_body_start(buf@)..],
)]
fn strip_gzip_header(buf: &[u8]) -> &[u8] {
    // The gzip header flag bits.
    // Reference: <https://datatracker.ietf.org/doc/html/rfc1952>.
    const FLG_FHCRC: u8 = 0x02;
    const FLG_FEXTRA: u8 = 0x04;
    const FLG_FNAME: u8 = 0x08;
    const FLG_FCOMMENT: u8 = 0x10;

    // Fixed 10-byte header: ID1, ID2, CM, FLG, MTIME(4), XFL, OS.
    let flg = buf[3];
    let mut pos = 10;

    if flg & FLG_FEXTRA != 0 {
        let xlen = u16::from_le_bytes([buf[pos], buf[pos + 1]]) as usize;
        proof! {
            assert(seq![buf@[10], buf@[11]] =~= buf@[10..12]);
        }
        pos += 2 + xlen;
    }
    /* Verus closure contracts need a named argument for the iterator predicate.
     * Origin Rust: |&b| b == 0
     */
    let is_zero = #[verus_spec(result: bool => ensures result == (*b == 0))]
    |b: &u8| *b == 0;
    if flg & FLG_FNAME != 0 {
        proof! { buf@[pos..].index_of_first_ensures(0); }
        pos += buf[pos..].iter().position(is_zero).unwrap() + 1;
    }
    if flg & FLG_FCOMMENT != 0 {
        proof! { buf@[pos..].index_of_first_ensures(0); }
        pos += buf[pos..].iter().position(is_zero).unwrap() + 1;
    }
    if flg & FLG_FHCRC != 0 {
        pos += 2;
    }

    &buf[pos..]
}

verus! {

impl TryFromSpecImpl<&[u8]> for MagicNumber {
    open spec fn obeys_try_from_spec() -> bool {
        true
    }

    open spec fn try_from_spec(slice: &[u8]) -> Result<Self, Self::Error> {
        magic_number(slice@)
    }
}

pub open spec fn magic_number(payload: Seq<u8>) -> Result<MagicNumber, InvalidMagicNumber> {
    if payload.len() >= 4 && payload[..4] == seq![0x7fu8, 0x45u8, 0x4cu8, 0x46u8] {
        Ok(MagicNumber::Elf)
    } else if has_gzip_prefix(payload) {
        Ok(MagicNumber::Gzip)
    } else if has_zlib_prefix(payload) {
        Ok(MagicNumber::Zlib)
    } else {
        Err(InvalidMagicNumber)
    }
}

pub open spec fn nul_end(s: Seq<u8>, start: int) -> int {
    if 0 <= start <= s.len() {
        match s[start..].index_of_first(0) {
            Some(i) if i >= 0 => start + i + 1,
            _ => s.len() + 1int,
        }
    } else {
        s.len() + 1int
    }
}

pub open spec fn gzip_body_start(s: Seq<u8>) -> int {
    if s.len() < 10 || (s[3] & 4 != 0 && s.len() < 12) {
        s.len() + 1int
    } else {
        let flags = s[3];
        let extra = if flags & 4 != 0 {
            12 + vstd::bytes::spec_u16_from_le_bytes(s[10..12])
        } else {
            10int
        };
        let name = if flags & 8 != 0 {
            nul_end(s, extra)
        } else {
            extra
        };
        let comment = if flags & 16 != 0 {
            nul_end(s, name)
        } else {
            name
        };
        comment + if flags & 2 != 0 {
            2int
        } else {
            0int
        }
    }
}

/// Raw ELF bytes pass through; compressed payloads require successful decoding.
pub open spec fn decoded_payload(payload: Seq<u8>) -> Option<Seq<u8>> {
    match magic_number(payload) {
        Ok(MagicNumber::Elf) => Some(payload),
        Ok(MagicNumber::Gzip) => {
            let pos = gzip_body_start(payload);
            if pos <= payload.len() {
                raw_decoded(payload[pos..])
            } else {
                None
            }
        },
        Ok(MagicNumber::Zlib) => zlib_decoded(payload),
        Err(_) => None,
    }
}

} // verus!
