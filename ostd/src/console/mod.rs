// SPDX-License-Identifier: MPL-2.0
//! Console output.
pub mod uart_ns16650a;

#[cfg(any(target_arch = "x86_64", target_arch = "riscv64"))]
use core::fmt::{Arguments, Write};

#[cfg(any(target_arch = "x86_64", target_arch = "riscv64"))]
use crate::arch::serial::SERIAL_PORT;

/// Prints formatted arguments to the console.
#[cfg(any(target_arch = "x86_64", target_arch = "riscv64"))]
pub fn early_print(args: Arguments) {
    let Some(serial) = SERIAL_PORT.get() else {
        return;
    };

    /* SpinLockGuard has an explicit drop method and DisabledLocalIrqGuard's
     * Drop impl is disabled. Release the lock before restoring local IRQs.
     * Origin Rust: let _guard = serial.lock(); tdx_guest::print(args);
     *              serial.lock().write_fmt(args).unwrap();
     */
    let irq_enabled = crate::arch::irq::is_local_enabled();
    let mut guard = scopeguard::guard(serial.lock(), |guard| {
        guard.drop();
        if irq_enabled {
            crate::arch::irq::enable_local();
        }
    });
    #[cfg(target_arch = "x86_64")]
    crate::arch::if_tdx_enabled!({
        tdx_guest::print(args);
    } else {
        guard.write_fmt(args).unwrap();
    });
    #[cfg(target_arch = "riscv64")]
    guard.write_fmt(args).unwrap();
}

/*
/// Prints to the console.
#[macro_export]
macro_rules! early_print {
    ($fmt: literal $(, $($arg: tt)+)?) => {
        $crate::console::early_print(format_args!($fmt $(, $($arg)+)?))
    }
}

/// Prints to the console with a newline.
#[macro_export]
macro_rules! early_println {
    () => { $crate::early_print!("\n") };
    ($fmt: literal $(, $($arg: tt)+)?) => {
        $crate::console::early_print(format_args!(concat!($fmt, "\n") $(, $($arg)+)?))
    }
}
*/
