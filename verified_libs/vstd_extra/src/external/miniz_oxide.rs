// SPDX-License-Identifier: MPL-2.0
//! External contracts for the miniz_oxide payload codecs.
use vstd::{bytes::spec_u32_to_le_bytes, prelude::*};

use ::miniz_oxide::inflate::{DecompressError, TINFLStatus};
use alloc::vec::Vec;

verus! {

#[verifier::external_type_specification]
pub struct ExInflateStatus(TINFLStatus);

#[verifier::external_type_specification]
pub struct ExDecompressError(DecompressError);

pub uninterp spec fn raw_decoded(stream: Seq<u8>) -> Option<Seq<u8>>;

pub uninterp spec fn zlib_decoded(stream: Seq<u8>) -> Option<Seq<u8>>;

pub uninterp spec fn crc32(plain: Seq<u8>) -> u32;

/// miniz_oxide 0.8.9 uses `Finish` throughout `compress_to_vec_inner`. Each
/// nonfinal flush consumes at least `31 * 1024 + 1` bytes. Filling the code buffer
/// also needs that much input (64 KiB at one code byte per byte plus flags).
pub open spec fn deflate_block_bound(input_len: nat) -> nat {
    input_len / 31_745 + 1
}

/// Each flush, including zlib framing, fits in `OUT_BUF_SIZE = 64 * 1024 * 13 / 10`
/// (miniz_oxide 0.8.9, deflate/buffer.rs and deflate/core.rs::flush_block).
pub open spec fn deflate_output_bound(input_len: nat) -> nat {
    deflate_block_bound(input_len) * 85_196
}

/// `compress_to_vec_inner` doubles the buffer with up to 29 bytes left.
pub open spec fn deflate_capacity_fits(input_len: nat) -> bool {
    &&& deflate_block_bound(input_len) <= u32::MAX
    &&& 2 * (deflate_output_bound(input_len) + 29) <= isize::MAX
}

pub open spec fn gzip_header() -> Seq<u8> {
    seq![0x1fu8, 0x8b, 8, 0, 0, 0, 0, 0, 0, 0xff]
}

pub open spec fn gzip_footer(plain: Seq<u8>) -> Seq<u8> {
    spec_u32_to_le_bytes(crc32(plain)) + spec_u32_to_le_bytes(plain.len() as u32)
}

pub open spec fn has_gzip_prefix(s: Seq<u8>) -> bool {
    seq![0x1fu8, 0x8bu8].is_prefix_of(s)
}

pub open spec fn has_zlib_prefix(s: Seq<u8>) -> bool {
    seq![0x78u8, 0x9cu8].is_prefix_of(s)
}

/// The decoder skips the fixed header but passes the footer to inflate.
pub open spec fn gzip_encoding(plain: Seq<u8>, s: Seq<u8>) -> bool {
    &&& 18 <= s.len() <= deflate_output_bound(plain.len()) + 18
    &&& s[..10] == gzip_header()
    &&& s[s.len() - 8..] == gzip_footer(plain)
    &&& raw_decoded(s[10..s.len() - 8]) == Some(plain)
    &&& raw_decoded(s[10..]) == Some(plain)
    &&& inflate_capacity_fits((s.len() - 10) as nat, plain.len())
}

pub open spec fn zlib_encoding(plain: Seq<u8>, s: Seq<u8>) -> bool {
    &&& s.len() <= deflate_output_bound(plain.len())
    &&& has_zlib_prefix(s)
    &&& zlib_decoded(s) == Some(plain)
    &&& inflate_capacity_fits(s.len(), plain.len())
}

/// Raw inflation stops at the end of the DEFLATE stream, before any trailing bytes.
pub assume_specification[ ::miniz_oxide::deflate::compress_to_vec ](
    input: &[u8],
    level: u8,
) -> (out: Vec<u8>)
    requires
        deflate_capacity_fits(input@.len()),
    ensures
        out@.len() <= deflate_output_bound(input@.len()),
        forall|tail: Seq<u8>| #[trigger] raw_decoded(out@ + tail) == Some(input@),
;

pub assume_specification[ ::miniz_oxide::deflate::compress_to_vec_zlib ](
    input: &[u8],
    level: u8,
) -> (out: Vec<u8>)
    requires
        deflate_capacity_fits(input@.len()),
    ensures
        out@.len() <= deflate_output_bound(input@.len()),
        zlib_decoded(out@) == Some(input@),
        level == 6 ==> has_zlib_prefix(out@),
;

#[cfg(feature = "crc32fast")]
pub assume_specification[ ::crc32fast::hash ](input: &[u8]) -> u32
    returns
        crc32(input@),
;

/// Sufficient byte-capacity bounds for a successful inflate in miniz_oxide 0.8.9.
/// The initial buffer is twice the complete input length. Each resize doubles a
/// full buffer, whose length at that point is at most the final output length.
pub open spec fn inflate_capacity_fits(input_len: nat, output_len: nat) -> bool {
    &&& 2 * input_len <= isize::MAX
    &&& output_len < 2 * input_len || 2 * output_len <= isize::MAX
}

/// The terminal status and bytes produced through `out_pos` on a failed inflate.
/// The low-level DEFLATE state machine remains opaque.
pub uninterp spec fn inflate_failure(stream: Seq<u8>, zlib: bool) -> (TINFLStatus, Seq<u8>);

/// miniz_oxide 0.8.9's `decompress_to_vec_inner` only truncates on success.
/// The unlimited wrappers use a non-wrapping buffer, supply all input at once
/// and retry when full. Only the zlib wrapper checks the Adler-32 trailer.
pub open spec fn inflate_error_matches(
    stream: Seq<u8>,
    zlib: bool,
    error: &DecompressError,
) -> bool {
    let (status, written) = inflate_failure(stream, zlib);
    &&& error.status == status
    &&& match status {
        TINFLStatus::Failed | TINFLStatus::FailedCannotMakeProgress => true,
        TINFLStatus::Adler32Mismatch => zlib,
        _ => false,
    }
    &&& error.output@.len() >= 2 * stream.len()
    &&& written.is_prefix_of(error.output@)
}

/// These result contracts describe normal returns. Available heap space depends on the caller.
pub assume_specification[ ::miniz_oxide::inflate::decompress_to_vec ](input: &[u8]) -> (r: Result<
    Vec<u8>,
    DecompressError,
>)
    requires
        inflate_capacity_fits(input@.len(), 8 * 258 * input@.len()) || (raw_decoded(
            input@,
        ) matches Some(plain) && inflate_capacity_fits(input@.len(), plain.len())),
    ensures
        match r {
            Ok(v) => raw_decoded(input@) == Some(v@),
            Err(e) => raw_decoded(input@) is None && inflate_error_matches(input@, false, &e),
        },
;

pub assume_specification[ ::miniz_oxide::inflate::decompress_to_vec_zlib ](input: &[u8]) -> (r:
    Result<Vec<u8>, DecompressError>)
    requires
        inflate_capacity_fits(input@.len(), 8 * 258 * input@.len()) || (zlib_decoded(
            input@,
        ) matches Some(plain) && inflate_capacity_fits(input@.len(), plain.len())),
    ensures
        match r {
            Ok(v) => zlib_decoded(input@) == Some(v@),
            Err(e) => zlib_decoded(input@) is None && inflate_error_matches(input@, true, &e),
        },
;

} // verus!
