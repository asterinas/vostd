// SPDX-License-Identifier: MPL-2.0
//! The console I/O.
use vstd::prelude::*;
use vstd_extra::external::group_io_port_models;

use crate::io::needs_write_sequence;

use core::array;

use spin::Once;
use uart_16550::{Uart16550, backend::Backend, spec::NUM_REGISTERS};
use x86_64::instructions::port::ReadWriteAccess;

use crate::{
    boot::EarlyCmdline,
    console::uart_ns16650a::Ns16550aUart,
    io::{IoPort, reserve_io_port_range},
    sync::{LocalIrqDisabled, SpinLock},
};

/// The primary serial port, which serves as an early console.
pub static SERIAL_PORT: Once<SpinLock<Ns16550aUart<SerialAccess>, LocalIrqDisabled>> = Once::new();

/// Access to serial registers via I/O ports in x86.
#[derive(Debug)]
#[verus_verify]
pub struct SerialAccess {
    ports: [IoPort<u8, ReadWriteAccess>; NUM_REGISTERS],
}

verus! {

broadcast use group_io_port_models;

impl SerialAccess {
    #[verifier::type_invariant]
    closed spec fn port_ranges_disjoint(&self) -> bool {
        self.ports@.all(|port: IoPort<u8, ReadWriteAccess>| !needs_write_sequence(port@))
    }
}

} // verus!
#[verus_verify]
impl SerialAccess {
    /// # Safety
    ///
    /// The caller must ensure that the base port is a valid serial base port and that it has
    /// exclusive ownership of the serial registers.
    #[verus_spec(ret =>
        requires
            port <= u16::MAX - 7,
            forall|addr: u16| port <= addr <= port + 7 ==> !#[trigger] needs_write_sequence(addr),
        ensures
            forall|i: int| 0 <= i < 8 ==> #[trigger] ret.ports@[i]@ == port + i,
    )]
    unsafe fn new(port: u16) -> Self {
        Self {
            // SAFETY: The safety is upheld by the caller.
            ports: array::from_fn(
                #[verus_spec(ret =>
                    requires i < 8,
                    ensures ret@ == port + i,
                )]
                |i| -> IoPort<u8, ReadWriteAccess> { unsafe { IoPort::new(port + i as u16) } },
            ),
        }
    }
}

#[verus_verify]
impl Backend for SerialAccess {
    #[verus_spec(ensures *final(self) == *old(self))]
    unsafe fn read(&mut self, register_offset: u8) -> u8 {
        self.ports[usize::from(register_offset)].read()
    }

    #[verus_spec(ensures *final(self) == *old(self))]
    unsafe fn write(&mut self, register_offset: u8, value: u8) {
        proof! { use_type_invariant(&*self); }
        #[verus_spec(with Tracked(None))]
        self.ports[usize::from(register_offset)].write(value);
    }
}

/// Initializes the serial port.
///
/// # Safety
///
/// This function should be called only once.
pub(crate) unsafe fn init(early_cmdline: &EarlyCmdline) {
    if !early_cmdline.has_early_console {
        return;
    }

    // SAFETY:
    // 1. The legacy COM1 serial port at 0x3F8 can be disabled via the command line.
    //    (FIXME: This needs to be confirmed by checking the ACPI table or using more specific
    //    kernel parameters to obtain early information for building the early console.)
    // 2. `reserve_io_port_range` guarantees exclusive ownership of the I/O registers.
    let access = unsafe { SerialAccess::new(0x3F8) };
    // SAFETY: `SerialAccess` provides access to all registers.
    let mut serial = Ns16550aUart::new(unsafe { Uart16550::new_with_backend(access) });
    if serial.init().is_err() {
        // The `IoPort`s in the UART are backed by statically reserved ranges,
        // but dropping the UART would recycle these ranges through the port
        // allocator, which is not initialized yet at this point.
        core::mem::forget(serial);
        return;
    }

    SERIAL_PORT.call_once(|| verus_exec_expr! { SpinLock::new(serial, Ghost(()), Tracked(())) });
}
reserve_io_port_range!(0x3F8..0x400);
