// SPDX-License-Identifier: MPL-2.0
//! The console I/O.
use vstd::prelude::*;
use vstd_extra::{external::ptr, layout::lemma_primitive_layout};

use spin::Once;

use crate::{
    arch::{boot::DEVICE_TREE, /*io::io_mem::{read_once, write_once},*/ mm::paddr_to_daddr},
    boot::EarlyCmdline,
    console::uart_ns16650a::{Ns16550aAccess, Ns16550aRegister, Ns16550aUart},
    sync::{LocalIrqDisabled, SpinLock},
};

/// The primary serial port, which serves as an early console.
pub static SERIAL_PORT: Once<SpinLock<Ns16550aUart<SerialAccess>, LocalIrqDisabled>> = Once::new();

/// Access to serial registers via I/O memory in LoongArch.
#[verus_verify]
pub struct SerialAccess {
    base: *mut u8,
}

unsafe impl Send for SerialAccess {}
unsafe impl Sync for SerialAccess {}

#[verus_verify]
impl SerialAccess {
    /// # Safety
    ///
    /// The caller must ensure that the base address is a valid serial base address and that it has
    /// exclusive ownership of the serial registers.
    // Trusted boundary: registers lie outside Rust allocations and never trap or alias Rust memory.
    const unsafe fn new(base: *mut u8) -> Self {
        Self { base }
    }
}

#[verus_verify]
#[verifier::allow(undeclared_external_trait)]
impl Ns16550aAccess for SerialAccess {
    fn read(&self, reg: Ns16550aRegister) -> u8 {
        proof! {
            lemma_primitive_layout();
        }
        /* Reuse the modeled volatile read with wrapping_add since MMIO lies outside Rust allocations.
         * Origin Rust: unsafe { read_once(self.base.add(reg as usize)) }
         */
        // SAFETY: `self.base + reg` is a valid register of the serial port.
        unsafe {
            #[verus_spec(with Ghost(false), Tracked(None))]
            ptr::read_volatile_wrapper(self.base.wrapping_add(reg as usize))
        }
    }

    #[verus_spec(ensures *final(self) == *old(self))]
    fn write(&mut self, reg: Ns16550aRegister, val: u8) {
        proof! {
            lemma_primitive_layout();
        }
        /* Reuse the modeled volatile write with wrapping_add since MMIO lies outside Rust allocations.
         * Origin Rust: unsafe { write_once(self.base.add(reg as usize), val) }
         */
        // SAFETY: `self.base + reg` is a valid register of the serial port.
        unsafe {
            #[verus_spec(with Ghost(false), Tracked(None))]
            ptr::write_volatile_wrapper(self.base.wrapping_add(reg as usize), val)
        }
    }
}

/// Initializes the serial port.
pub(crate) fn init(early_cmdline: &EarlyCmdline) {
    if !early_cmdline.has_early_console {
        return;
    }

    let Some(base_address) = lookup_uart_base_address() else {
        return;
    };

    // SAFETY:
    // 1. The base address is valid and correct because it is acquired from the device tree and
    //    mapped in DMW2.
    // 2. FIXME: We should reserve the address region in `io_mem_allocator` to ensure the
    //    exclusive ownership.
    let access = unsafe { SerialAccess::new(paddr_to_daddr(base_address) as *mut u8) };
    let mut serial = Ns16550aUart::new(access);
    serial.init();
    SERIAL_PORT
        .call_once(move || verus_exec_expr! { SpinLock::new(serial, Ghost(()), Tracked(())) });
}

fn lookup_uart_base_address() -> Option<usize> {
    let device_tree = DEVICE_TREE.get().unwrap();
    let stdout_path = device_tree
        .find_node("/chosen")?
        .property("stdout-path")?
        .as_str()?;
    let stdout = device_tree.find_node(stdout_path)?;
    if stdout.compatible()?.all().any(|c| c == "ns16550a") {
        Some(stdout.reg()?.next()?.starting_address as usize)
    } else {
        None
    }
}
