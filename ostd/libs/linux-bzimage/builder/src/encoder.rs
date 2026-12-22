// SPDX-License-Identifier: MPL-2.0
//! This module is used to compress kernel ELF.
use vstd::{prelude::*, string::is_ascii_spec_bytes};
use vstd_extra::external::miniz_oxide::{
    deflate_capacity_fits, deflate_output_bound, gzip_encoding, gzip_footer, gzip_header,
    raw_decoded, zlib_encoding,
};

use std::{
    ffi::{OsStr, OsString},
    str::FromStr,
};

use miniz_oxide::deflate::{compress_to_vec, compress_to_vec_zlib};
use serde::{Deserialize, Serialize};

/// The DEFLATE compression level (0-10) used for the payload. 6 matches the
/// common default and balances ratio against build time.
#[verus_verify]
const COMPRESSION_LEVEL: u8 = 6;

#[verus_verify(external_derive(Serialize), external_derive(Deserialize))]
#[derive(Clone, Debug, Default, Deserialize, Eq, PartialEq, Serialize)]
pub enum PayloadEncoding {
    #[default]
    #[serde(rename = "raw")]
    Raw,
    #[serde(rename = "gzip")]
    Gzip,
    #[serde(rename = "zlib")]
    Zlib,
}

#[verus_verify]
impl FromStr for PayloadEncoding {
    type Err = String;

    #[verus_spec(result =>
        ensures
            if s@ == "raw"@ {
                result == Ok(Self::Raw)
            } else if s@ == "gzip"@ {
                result == Ok(Self::Gzip)
            } else if s@ == "zlib"@ {
                result == Ok(Self::Zlib)
            } else {
                result matches Err(message) && message@ == "Invalid encoding format: "@ + s@
            },
    )]
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        /* Verus does not support string literal patterns or specify the contents of `format!`.
         * Preallocate twice the literal length, as the formatter does for this template.
         * Origin Rust:
         * match s {
         *     "raw" => Ok(Self::Raw),
         *     "gzip" => Ok(Self::Gzip),
         *     "zlib" => Ok(Self::Zlib),
         *     _ => Err(format!("Invalid encoding format: {}", s)),
         * }
         */
        match s {
            value if value == "raw" => Ok(Self::Raw),
            value if value == "gzip" => Ok(Self::Gzip),
            value if value == "zlib" => Ok(Self::Zlib),
            _ => {
                let prefix = "Invalid encoding format: ";
                proof! {
                    reveal_strlit("Invalid encoding format: ");
                    is_ascii_spec_bytes(prefix);
                }
                let mut message = String::with_capacity(2 * prefix.len());
                message.push_str(prefix);
                message.push_str(s);
                Err(message)
            }
        }
    }
}

impl From<OsString> for PayloadEncoding {
    fn from(os_string: OsString) -> Self {
        PayloadEncoding::from_str(&os_string.to_string_lossy()).unwrap()
    }
}

impl From<&OsStr> for PayloadEncoding {
    fn from(os_str: &OsStr) -> Self {
        PayloadEncoding::from_str(&os_str.to_string_lossy()).unwrap()
    }
}

/// Encoding the kernel ELF using the provided format.
#[verus_spec(result =>
    requires
        !(encoding is Raw) ==> deflate_capacity_fits(kernel@.len()),
    ensures
        match encoding {
            PayloadEncoding::Raw => result@ == kernel@,
            PayloadEncoding::Gzip => gzip_encoding(kernel@, result@),
            PayloadEncoding::Zlib => zlib_encoding(kernel@, result@),
        },
)]
pub fn encode_kernel(kernel: Vec<u8>, encoding: PayloadEncoding) -> Vec<u8> {
    match encoding {
        PayloadEncoding::Raw => kernel,
        PayloadEncoding::Gzip => compress_to_vec_gzip(&kernel, COMPRESSION_LEVEL),
        PayloadEncoding::Zlib => compress_to_vec_zlib(&kernel, COMPRESSION_LEVEL),
    }
}

/// Compress the input data to a vector, using the specified compression level (0-10), and with a gzip wrapper.
#[verus_spec(out =>
    requires deflate_capacity_fits(input@.len()),
    ensures gzip_encoding(input@, out@),
)]
fn compress_to_vec_gzip(input: &[u8], level: u8) -> Vec<u8> {
    // `miniz_oxide` does not produce the gzip wrapper, so build it manually:
    // the fixed 10-byte header, the raw DEFLATE body, then the CRC32 and the
    // uncompressed size (mod 2^32) as the footer.
    //
    // Reference: <https://datatracker.ietf.org/doc/html/rfc1952>.
    let mut out = vec![
        0x1F, 0x8B, // Magic.
        0x08, // CM: DEFLATE.
        0x00, // FLG: no optional fields.
        0x00, 0x00, 0x00, 0x00, // MTIME: none.
        0x00, // XFL.
        0xFF, // OS: unknown.
    ];
    proof! {
        // Allow for the header, the largest body, both footer appends and capacity doubling.
        assert(2 * (out@.len() + deflate_output_bound(input@.len()) + 8) <= isize::MAX);
    }
    out.extend_from_slice(&compress_to_vec(input, level));
    proof_decl! { let ghost body = out@[10..]; }
    proof! {
        // extend_from_slice clones the temporary DEFLATE stream byte for byte.
        assert forall|stream: Seq<u8>| #[trigger] stream.len() == body.len()
            && (forall|i: int| 0 <= i < body.len() ==> #[trigger] body[i] == stream[i])
            implies stream == body by {
            assert(stream =~= body);
        }
        assert(raw_decoded(body + gzip_footer(input@)) == Some(input@));
        assert(raw_decoded(body + Seq::<u8>::empty()) == Some(input@));
        assert(body + Seq::<u8>::empty() =~= body);
    }
    out.extend_from_slice(&crc32fast::hash(input).to_le_bytes());
    out.extend_from_slice(&(input.len() as u32).to_le_bytes());
    proof! {
        assert(out@[..10] =~= gzip_header());
        assert(out@[out@.len() - 8..] =~= gzip_footer(input@));
        assert(out@[10..] =~= body + gzip_footer(input@));
        assert(out@[10..out@.len() - 8] =~= body);
    }
    out
}
