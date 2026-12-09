// SPDX-License-Identifier: MPL-2.0
//! Trusted formatting API specifications missing from `vstd`.
use core::fmt::{Alignment, Arguments, Debug, DebugStruct, Error, Formatter};
use vstd::prelude::*;

verus! {

/// Writes literals and formatted arguments to the formatter's underlying writer.
///
/// `vstd` checks the arguments' formatting preconditions when constructing
/// `Arguments`. The underlying writer and argument callbacks may return errors
/// or unwind, so this contract guarantees neither success nor absence of unwind.
pub assume_specification<'a>[ Formatter::<'a>::write_fmt ](
    formatter: &mut Formatter<'a>,
    args: Arguments<'_>,
) -> Result<(), Error>
;

#[verifier::external_type_specification]
pub struct ExAlignment(Alignment);

pub ghost struct PaddingOptions {
    pub width: Option<usize>,
    pub precision: Option<usize>,
    pub fill: char,
    pub align: Option<Alignment>,
}

pub uninterp spec fn padding_options(formatter: &Formatter<'_>) -> PaddingOptions;

/// Applies width, fill, alignment and precision before delegating to the writer.
/// As with write_fmt, the writer controls errors and may unwind.
pub assume_specification<'a>[ Formatter::<'a>::pad ](
    formatter: &mut Formatter<'a>,
    text: &str,
) -> Result<(), Error>
    ensures
        padding_options(final(formatter)) == padding_options(old(formatter)),
;

/// Rust 1.100.1 (`20ddd01716a8`), `library/core/src/fmt/builders.rs`:
/// the builder stores a private formatter borrow, saved error and field state.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExDebugStruct<'a, 'b: 'a>(DebugStruct<'a, 'b>);

/// `library/core/src/fmt/mod.rs`: starts a builder and records any name-write error.
/// Writer failures and unwinding remain unconstrained, as with `write_fmt`.
pub assume_specification<'a, 'b>[ Formatter::<'a>::debug_struct ](
    formatter: &'b mut Formatter<'a>,
    name: &str,
) -> DebugStruct<'b, 'a>
;

/// Formats a field unless an earlier write failed, then returns the same builder.
/// The field's `Debug` callback and the writer may return errors or unwind.
pub assume_specification<'a, 'b: 'a, 'c>[ DebugStruct::<'a, 'b>::field ](
    builder: &'c mut DebugStruct<'a, 'b>,
    name: &str,
    value: &dyn Debug,
) -> &'c mut DebugStruct<'a, 'b>
;

/// Writes the closing delimiter if needed and returns the accumulated write result.
pub assume_specification<'a, 'b: 'a>[ DebugStruct::<'a, 'b>::finish ](
    builder: &mut DebugStruct<'a, 'b>,
) -> Result<(), Error>
;

} // verus!
