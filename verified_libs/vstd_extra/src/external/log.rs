// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
pub struct ExLogLevel(::log::Level);

#[verifier::external_type_specification]
pub struct ExLogLevelFilter(::log::LevelFilter);

/// log 0.4.27 derives PartialEq for this fieldless enum.
pub assume_specification[ <::log::LevelFilter as PartialEq>::eq ](
    left: &::log::LevelFilter,
    right: &::log::LevelFilter,
) -> bool
    returns
        *left == *right,
;

/// log 0.4.27 stores the discriminant into its relaxed atomic max-level global.
/// Concurrent stores can supersede this update before the caller observes it.
pub assume_specification[ ::log::set_max_level ](level: ::log::LevelFilter)
    no_unwind
;

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExMetadata<'a>(::log::Metadata<'a>);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExRecord<'a>(::log::Record<'a>);

pub uninterp spec fn record_level<'a>(record: &::log::Record<'a>) -> ::log::Level;

#[verifier::when_used_as_spec(record_level)]
pub assume_specification<'a, 'r>[ ::log::Record::<'a>::level ](
    record: &'r ::log::Record<'a>,
) -> ::log::Level
    returns
        record_level(record),
    no_unwind
;

pub uninterp spec fn record_args<'a>(record: &::log::Record<'a>) -> core::fmt::Arguments<'a>;

pub assume_specification<'a, 'r>[ ::log::Record::<'a>::args ](
    record: &'r ::log::Record<'a>,
) -> (ret: &'r core::fmt::Arguments<'a>)
    ensures
        *ret == record_args(record),
    no_unwind
;

pub uninterp spec fn record_module_path_static<'a>(record: &::log::Record<'a>) -> Option<
    &'static str,
>;

#[verifier::when_used_as_spec(record_module_path_static)]
pub assume_specification<'a, 'r>[ ::log::Record::<'a>::module_path_static ](
    record: &'r ::log::Record<'a>,
) -> Option<&'static str>
    returns
        record_module_path_static(record),
    no_unwind
;

pub uninterp spec fn record_file_static<'a>(record: &::log::Record<'a>) -> Option<&'static str>;

#[verifier::when_used_as_spec(record_file_static)]
pub assume_specification<'a, 'r>[ ::log::Record::<'a>::file_static ](
    record: &'r ::log::Record<'a>,
) -> Option<&'static str>
    returns
        record_file_static(record),
    no_unwind
;

pub uninterp spec fn record_line<'a>(record: &::log::Record<'a>) -> Option<u32>;

#[verifier::when_used_as_spec(record_line)]
pub assume_specification<'a, 'r>[ ::log::Record::<'a>::line ](
    record: &'r ::log::Record<'a>,
) -> Option<u32>
    returns
        record_line(record),
    no_unwind
;

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSetLoggerError(::log::SetLoggerError);

#[verifier::external_trait_specification]
pub trait ExLog: Sync + Send {
    type ExternalTraitSpecificationFor: ::log::Log;

    fn enabled(&self, metadata: &::log::Metadata<'_>) -> bool;

    fn log(&self, record: &::log::Record<'_>);

    fn flush(&self);
}

/// The logger that eventually wins registration, if any.
pub uninterp spec fn registration_winner() -> Option<&'static dyn ::log::Log>;

// A losing caller returns Err after the winner publishes, even for the same logger.
pub assume_specification[ ::log::set_logger ](logger: &'static dyn ::log::Log) -> (ret: Result<
    (),
    ::log::SetLoggerError,
>)
    ensures
        ret is Ok ==> registration_winner() == Some(logger),
        ret is Err ==> registration_winner() is Some,
    no_unwind
;

} // verus!
