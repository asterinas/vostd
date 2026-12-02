// SPDX-License-Identifier: MPL-2.0
//! The console I/O.
use vstd::prelude::*;
use vstd_extra::{
    external::valid_io_port_access, once::OnceImpl, resource_invariant::ValueInvariant,
};

use super::device::serial::SerialPort;
use crate::{boot::EarlyCmdline, io::reserve_io_port_range};

bitflags::bitflags! {
  struct LineSts: u8 {
    const INPUT_FULL = 1;
    const OUTPUT_EMPTY = 1 << 5;
  }
}

reserve_io_port_range!(0x3F8..0x400);

verus! {

struct Com1PortInvariant;

impl ValueInvariant<SerialPort> for Com1PortInvariant {
    open spec fn inv(serial: SerialPort) -> bool {
        &&& serial@ == Seq::new(7, |i: int| (0x3F8 + i) as u16)
        &&& serial@.all(|addr: u16| 0x3F8 <= addr < 0x400 && valid_io_port_access::<u8>(addr))
    }
}

// The verified Once retains the register layout. Formatted output needs the common IRQ guard.
// Origin Rust: pub static SERIAL_PORT: Once<SpinLock<Ns16550aUart<SerialAccess>, LocalIrqDisabled>> = Once::new();
exec static SERIAL_PORT: OnceImpl<SerialPort, Com1PortInvariant>
    ensures
        SERIAL_PORT.wf(),
{
    OnceImpl::new(Ghost(Com1PortInvariant))
}

} // verus!
/// Initializes the serial port.
///
/// # Safety
///
/// This function should be called only once.
#[verus_spec]
pub(crate) unsafe fn init(early_cmdline: &EarlyCmdline) {
    if !early_cmdline.has_early_console {
        return;
    }

    // SAFETY: COM1's registers are statically reserved, and initialization is exclusive.
    let serial = unsafe { SerialPort::new(0x3F8) };
    if !serial.probe() {
        // The early port allocator is not ready to recycle these statically reserved ports.
        // Origin Rust: core::mem::forget(access);
        vstd::modes::forget(serial);
        return;
    }
    serial.init();
    SERIAL_PORT.init(serial);
}

#[verus_spec(ret =>
    ensures
        !ret.contains_unknown_bits(),
)]
fn line_sts(serial: &SerialPort) -> LineSts {
    proof! {
        assert forall|bits: u8, mask: u8| #[trigger] ((bits & mask) & !mask) == 0 by {
            assert((bits & mask) & !mask == 0) by (bit_vector);
        }
    }
    LineSts::from_bits_truncate(serial.line_status())
}

#[verifier::exec_allows_no_decreases_clause]
#[verus_spec]
fn send_byte(serial: &SerialPort, data: u8) {
    while !line_sts(serial).contains(LineSts::OUTPUT_EMPTY) {
        core::hint::spin_loop();
    }
    serial.send(data);
}

/// Sends a console byte, expanding line feeds to CRLF.
#[verus_spec]
pub(crate) fn send(data: u8) {
    let Some(serial) = SERIAL_PORT.get() else {
        return;
    };
    if data == b'\n' {
        send_byte(serial, b'\r');
    }
    send_byte(serial, data);
}
