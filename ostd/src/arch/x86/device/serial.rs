// SPDX-License-Identifier: MPL-2.0

//! A port-mapped UART. Copied from uart_16550.

#![expect(dead_code)]

use crate::{
    arch::device::io_port::{ReadWriteAccess, WriteOnlyAccess},
    io::IoPort,
};
/// A serial port.
///
/// Serial ports are a legacy communications port common on IBM-PC compatible computers.
/// Ref: <https://wiki.osdev.org/Serial_Ports>
pub struct SerialPort {
    /// Data Register
    data: IoPort<u8, ReadWriteAccess>,
    /// Interrupt Enable Register
    int_en: IoPort<u8, ReadWriteAccess>,
    /// First In First Out Control Register
    fifo_ctrl: IoPort<u8, WriteOnlyAccess>,
    /// Line control Register
    line_ctrl: IoPort<u8, WriteOnlyAccess>,
    /// Modem Control Register
    modem_ctrl: IoPort<u8, WriteOnlyAccess>,
    /// Line status Register
    line_status: IoPort<u8, ReadWriteAccess>,
    /// Modem Status Register
    modem_status: IoPort<u8, ReadWriteAccess>,
}

impl SerialPort {
    /// Creates a serial port.
    ///
    /// # Safety
    ///
    /// The caller must ensure that the base port is a valid serial base port and that it has
    /// exclusive ownership of the serial ports.
    pub const unsafe fn new(port: u16) -> Self {
        // SAFETY: The safety is upheld by the caller.
        unsafe {
            Self {
                data: IoPort::new(port),
                int_en: IoPort::new(port + 1),
                fifo_ctrl: IoPort::new(port + 2),
                line_ctrl: IoPort::new(port + 3),
                modem_ctrl: IoPort::new(port + 4),
                line_status: IoPort::new(port + 5),
                modem_status: IoPort::new(port + 6),
            }
        }
    }

    /// Detects a legacy COM1 UART by checking the low four interrupt-enable bits.
    pub(crate) fn probe(&self) -> bool {
        const IER_ALL_INTR: u8 = 0x0F;
        let saved_ier = self.int_en.read();

        self.int_en.write(0x00);
        let is_ok1 = self.int_en.read() & IER_ALL_INTR == 0;
        self.int_en.write(IER_ALL_INTR);
        let is_ok2 = self.int_en.read() & IER_ALL_INTR == IER_ALL_INTR;

        self.int_en.write(saved_ier);
        is_ok1 && is_ok2
    }

    /// Initializes the device.
    ///
    /// This will set the baud rate to 115200 bps and configure IRQs to trigger when new data is
    /// received.
    pub fn init(&self) {
        // Divisor Latch Access Bit.
        const DLAB: u8 = 0x80;

        // Baud Rate: 115200 bps / divisor
        self.line_ctrl.write(DLAB);
        self.data.write(0x01);
        self.int_en.write(0x00);

        // Line Control: 8-bit, no parity, one stop bit.
        self.line_ctrl.write(0x03);
        // FIFO Control: Disabled.
        self.fifo_ctrl.write(0x00);
        // Modem Control: IRQs enabled, RTS/DSR set.
        self.modem_ctrl.write(0x0B);
        // Interrupt Enable: IRQs on received data.
        self.int_en.write(0x01);
    }

    /// Sends data to the data port
    #[inline]
    pub fn send(&self, data: u8) {
        self.data.write(data);
    }

    /// Receives data from the data port
    #[inline]
    pub fn recv(&self) -> u8 {
        self.data.read()
    }

    /// Gets line status
    #[inline]
    pub fn line_status(&self) -> u8 {
        self.line_status.read()
    }
}
