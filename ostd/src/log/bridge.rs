// SPDX-License-Identifier: MPL-2.0
//! Bridge that forwards `log` crate messages to the OSTD logger.
use vstd::prelude::*;

use super::{Level, LevelFilter, Record, logger::__logger};

/// Syncs the `log` crate's max level with the given OSTD level filter.
#[verus_spec]
pub(super) fn sync_log_crate_max_level(filter: LevelFilter) {
    ::log::set_max_level(map_level_filter(filter));
}

#[verus_verify]
pub(super) struct LogCrateBridge;

#[verus_verify]
impl ::log::Log for LogCrateBridge {
    #[verus_spec(returns true)]
    fn enabled(&self, _metadata: &::log::Metadata) -> bool {
        // The `log` crate's macros already check static and runtime filters
        // before calling this method,
        // and we sync the max level via `sync_log_crate_max_level`.
        // No extra filtering is needed here.
        true
    }

    fn log(&self, record: &::log::Record) {
        if let Some(logger) = __logger() {
            let level = map_log_level(record.level());
            logger.log(&Record::new(
                level,
                "",
                *record.args(),
                record.module_path_static().unwrap_or(""),
                record.file_static().unwrap_or(""),
                record.line().unwrap_or(0),
            ));
        }
    }

    fn flush(&self) {}
}

#[verus_verify(dual_spec)]
#[verus_spec(returns map_log_level(level))]
fn map_log_level(level: ::log::Level) -> Level {
    match level {
        ::log::Level::Error => Level::Error,
        ::log::Level::Warn => Level::Warning,
        ::log::Level::Info => Level::Info,
        ::log::Level::Debug => Level::Debug,
        ::log::Level::Trace => Level::Debug,
    }
}

#[verus_verify(dual_spec)]
#[verus_spec(ret =>
    ensures
        forall |level: ::log::Level| {
            let ostd_enabled = filter.is_enabled(#[trigger] map_log_level(level));
            let log_enabled = level as usize <= ret as usize;
            let extra = match filter {
                LevelFilter::Emerg | LevelFilter::Alert | LevelFilter::Crit => level
                    == ::log::Level::Error,
                LevelFilter::Notice => level == ::log::Level::Info,
                _ => false,
            };
            &&& ostd_enabled ==> log_enabled
            &&& (log_enabled && !ostd_enabled) == extra
        },
    returns map_level_filter(filter),
)]
fn map_level_filter(filter: LevelFilter) -> ::log::LevelFilter {
    match filter {
        LevelFilter::Off => ::log::LevelFilter::Off,
        LevelFilter::Emerg | LevelFilter::Alert | LevelFilter::Crit | LevelFilter::Error => {
            ::log::LevelFilter::Error
        }
        LevelFilter::Warning => ::log::LevelFilter::Warn,
        LevelFilter::Notice | LevelFilter::Info => ::log::LevelFilter::Info,
        LevelFilter::Debug => ::log::LevelFilter::Trace,
    }
}

// #[cfg(ktest)]
mod test {
    use super::*;
    // use crate::prelude::*;

    // #[ktest]
    #[verus_spec]
    fn bridge_map_log_level() {
        assert_eq!(map_log_level(::log::Level::Error), Level::Error);
        assert_eq!(map_log_level(::log::Level::Warn), Level::Warning);
        assert_eq!(map_log_level(::log::Level::Info), Level::Info);
        assert_eq!(map_log_level(::log::Level::Debug), Level::Debug);
        assert_eq!(map_log_level(::log::Level::Trace), Level::Debug);
    }

    // #[ktest]
    #[verus_spec]
    fn bridge_map_level_filter() {
        assert_eq!(map_level_filter(LevelFilter::Off), ::log::LevelFilter::Off);
        assert_eq!(
            map_level_filter(LevelFilter::Emerg),
            ::log::LevelFilter::Error
        );
        assert_eq!(
            map_level_filter(LevelFilter::Alert),
            ::log::LevelFilter::Error
        );
        assert_eq!(
            map_level_filter(LevelFilter::Crit),
            ::log::LevelFilter::Error
        );
        assert_eq!(
            map_level_filter(LevelFilter::Error),
            ::log::LevelFilter::Error
        );
        assert_eq!(
            map_level_filter(LevelFilter::Warning),
            ::log::LevelFilter::Warn
        );
        assert_eq!(
            map_level_filter(LevelFilter::Notice),
            ::log::LevelFilter::Info
        );
        assert_eq!(
            map_level_filter(LevelFilter::Info),
            ::log::LevelFilter::Info
        );
        assert_eq!(
            map_level_filter(LevelFilter::Debug),
            ::log::LevelFilter::Trace
        );
    }
}
