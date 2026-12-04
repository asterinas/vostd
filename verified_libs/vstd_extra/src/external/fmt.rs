// SPDX-License-Identifier: MPL-2.0
//! Trusted formatting API specifications missing from `vstd`.
use core::fmt::{Alignment, Arguments, Error, Formatter};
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

pub assume_specification<'a>[ Formatter::<'a>::width ](formatter: &Formatter<'a>) -> Option<usize>
    returns
        padding_options(formatter).width,
    no_unwind
;

pub assume_specification<'a>[ Formatter::<'a>::precision ](formatter: &Formatter<'a>) -> Option<
    usize,
>
    returns
        padding_options(formatter).precision,
    no_unwind
;

pub assume_specification<'a>[ Formatter::<'a>::fill ](formatter: &Formatter<'a>) -> char
    returns
        padding_options(formatter).fill,
    no_unwind
;

pub assume_specification<'a>[ Formatter::<'a>::align ](formatter: &Formatter<'a>) -> Option<
    Alignment,
>
    returns
        padding_options(formatter).align,
    no_unwind
;

/// Applies width, fill, alignment and precision before delegating to the writer.
/// As with write_fmt, the writer controls errors and may unwind.
pub assume_specification<'a>[ Formatter::<'a>::pad ](
    formatter: &mut Formatter<'a>,
    text: &str,
) -> Result<(), Error>
    ensures
        padding_options(final(formatter)) == padding_options(old(formatter)),
;

} // verus!
