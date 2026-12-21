// SPDX-License-Identifier: MPL-2.0
//! NS16550A UART.
//!
//! This is used as an early console in x86 and LoongArch. It also exists on some (but not all)
//! RISC-V and ARM platforms.
//!
//! Reference: <https://bitsavers.trailing-edge.com/components/national/_appNotes/AN-0491.pdf>
use vstd::prelude::*;

use core::fmt;

use bitflags::bitflags;

/// Registers of a NS16550A UART.
#[repr(u8)]
#[derive(Clone, Copy, Debug)]
#[verus_verify]
pub enum Ns16550aRegister {
    /// Receive/Transmit Data Register or Divisor Latch Low.
    DataOrDivisorLo,
    /// Interrupt Enable Register or Divisor Latch High.
    IntEnOrDivisorHi,
    /// FIFO Control Register.
    FifoCtrl,
    /// Line Control Register.
    LineCtrl,
    /// Modem Control Register.
    ModemCtrl,
    /// Line Status Register.
    LineStat,
    /// Modem Status Register.
    ModemStat,
}

#[verus_verify]
impl Ns16550aRegister {
    /// A variant with the largest value.
    pub const MAX: Self = Self::ModemStat;
}

verus! {

/// A trait that provides methods to access NS16550A registers.
pub trait Ns16550aAccess {
    /// Postcondition relating the accessor and the value returned by [`Self::read`].
    open spec fn read_post(&self, reg: Ns16550aRegister, val: u8) -> bool {
        true
    }

    /// Postcondition relating the accessor state before and after [`Self::write`].
    open spec fn write_post(&self, reg: Ns16550aRegister, val: u8, next: &Self) -> bool {
        true
    }

    /// Reads from an NS16550A register.
    fn read(&self, reg: Ns16550aRegister) -> (ret: u8)
        ensures
            self.read_post(reg, ret),
    ;

    /// Writes to an NS16550A register.
    fn write(&mut self, reg: Ns16550aRegister, val: u8)
        ensures
            old(self).write_post(reg, val, final(self)),
    ;
}

} // verus!
/// An NS16550A UART.
#[derive(Debug)]
#[verus_verify]
pub struct Ns16550aUart<A: Ns16550aAccess> {
    access: A,
}

verus! {

impl<A: Ns16550aAccess> View for Ns16550aUart<A> {
    type V = A;

    closed spec fn view(&self) -> A {
        self.access
    }
}

/// The seven register writes performed by [`Ns16550aUart::init`].
pub open spec fn init_write_sequence() -> Seq<(Ns16550aRegister, u8)> {
    seq![
        (Ns16550aRegister::LineCtrl, 0x80u8),
        (Ns16550aRegister::DataOrDivisorLo, 0x01u8),
        (Ns16550aRegister::IntEnOrDivisorHi, 0x00u8),
        (Ns16550aRegister::LineCtrl, 0x03u8),
        (Ns16550aRegister::FifoCtrl, 0x00u8),
        (Ns16550aRegister::ModemCtrl, 0x0Bu8),
        (Ns16550aRegister::IntEnOrDivisorHi, 0x01u8),
    ]
}

/// Whether `next` is reachable from `start` by applying each `(reg, val)` write in `writes`.
pub open spec fn write_seq_post<A: Ns16550aAccess>(
    start: A,
    writes: Seq<(Ns16550aRegister, u8)>,
    next: A,
) -> bool
    decreases writes.len(),
{
    if writes.len() == 0 {
        next == start
    } else {
        exists|mid: A| #[trigger]
            start.write_post(writes[0].0, writes[0].1, &mid) && write_seq_post(
                mid,
                writes[1..],
                next,
            )
    }
}

} // verus!
bitflags! {
    #[derive(Clone, Copy, Debug)]
    struct LineStat: u8 {
        /// Data ready (DR).
        const DR   = 1 << 0;
        /// Transmitter holding register empty (THRE).
        const THRE = 1 << 5;
    }
}

#[verus_verify]
impl<A: Ns16550aAccess> Ns16550aUart<A> {
    /// Creates a new instance.
    #[verus_spec(ret =>
        ensures
            ret@ == access,
    )]
    pub const fn new(access: A) -> Self {
        Self { access }
    }

    /// Initializes the device.
    ///
    /// This will set the baud rate to 115200 bps and configure IRQs to trigger when new data is
    /// received.
    #[verus_spec(
        ensures
            write_seq_post(old(self)@, init_write_sequence(), final(self)@),
    )]
    pub fn init(&mut self) {
        // Divisor Latch Access Bit.
        const DLAB: u8 = 0x80;

        // Baud Rate: 115200 bps / divisor
        self.access.write(Ns16550aRegister::LineCtrl, DLAB);
        proof_decl! { let ghost s1 = self.access; }
        self.access.write(Ns16550aRegister::DataOrDivisorLo, 0x01);
        proof_decl! { let ghost s2 = self.access; }
        self.access.write(Ns16550aRegister::IntEnOrDivisorHi, 0x00);
        proof_decl! { let ghost s3 = self.access; }

        // Line Control: 8-bit, no parity, one stop bit.
        self.access.write(Ns16550aRegister::LineCtrl, 0x03);
        proof_decl! { let ghost s4 = self.access; }
        // FIFO Control: Disabled.
        self.access.write(Ns16550aRegister::FifoCtrl, 0x00);
        proof_decl! { let ghost s5 = self.access; }
        // Modem Control: IRQs enabled, RTS/DSR set.
        self.access.write(Ns16550aRegister::ModemCtrl, 0x0B);
        proof_decl! { let ghost s6 = self.access; }
        // Interrupt Enable: IRQs on received data.
        self.access.write(Ns16550aRegister::IntEnOrDivisorHi, 0x01);
        proof! {
            let s7 = self.access;
            let seq0 = init_write_sequence();
            lemma_write_seq_post_step(s6, s7, s7, seq0, 6);
            lemma_write_seq_post_step(s5, s6, s7, seq0, 5);
            lemma_write_seq_post_step(s4, s5, s7, seq0, 4);
            lemma_write_seq_post_step(s3, s4, s7, seq0, 3);
            lemma_write_seq_post_step(s2, s3, s7, seq0, 2);
            lemma_write_seq_post_step(s1, s2, s7, seq0, 1);
            lemma_write_seq_post_step(old(self)@, s1, s7, seq0, 0);
        }
    }

    /// Sends a byte.
    ///
    /// If no room is available, it will spin until there is room.
    #[verifier::external]
    pub fn send(&mut self, data: u8) {
        while !self.line_stat().contains(LineStat::THRE) {
            core::hint::spin_loop();
        }

        self.access.write(Ns16550aRegister::DataOrDivisorLo, data);
    }

    /// Receives a byte.
    ///
    /// If no byte is available, it will return `None`.
    #[verus_spec(ret =>
        ensures
            *final(self) == *old(self),
            exists|lsr: u8|
                #[trigger] old(self)@.read_post(Ns16550aRegister::LineStat, lsr) && match ret {
                    None => (lsr & 1) == 0,
                    Some(data) => {
                        &&& (lsr & 1) != 0
                        &&& old(self)@.read_post(Ns16550aRegister::DataOrDivisorLo, data)
                    },
                },
    )]
    pub fn recv(&mut self) -> Option<u8> {
        proof! {
            assert(LineStat::all().bits() == 0x21u8 && LineStat::DR.bits() == 1u8) by {
                assert(((0u8 | (1u8 << 0u8)) | (1u8 << 5u8)) == 0x21u8 && (1u8 << 0u8) == 1u8)
                    by (bit_vector);
            }
            assert forall|lsr: u8|
                ((#[trigger] (lsr & LineStat::all().bits()) & LineStat::DR.bits())
                    == LineStat::DR.bits()) <==> ((lsr & 1) != 0) by {
                assert((((lsr & 0x21u8) & 1u8) == 1u8) <==> ((lsr & 1u8) != 0u8)) by (bit_vector);
            }
        }
        if !self.line_stat().contains(LineStat::DR) {
            return None;
        }

        Some(self.access.read(Ns16550aRegister::DataOrDivisorLo))
    }

    #[verus_spec(ret =>
        ensures
            !ret.contains_unknown_bits(),
            exists|raw: u8|
                #[trigger] self@.read_post(Ns16550aRegister::LineStat, raw)
                    && ret == LineStat::from_bits_truncate(raw)
                    && ret.bits() == (raw & LineStat::all().bits()),
    )]
    fn line_stat(&self) -> LineStat {
        proof! {
            assert(self@ == self.access);
            assert forall|bits: u8, mask: u8| #[trigger] ((bits & mask) & !mask) == 0 by {
                assert((bits & mask) & !mask == 0) by (bit_vector);
            }
        }
        LineStat::from_bits_truncate(self.access.read(Ns16550aRegister::LineStat))
    }
}

impl<A: Ns16550aAccess> fmt::Write for Ns16550aUart<A> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        for c in s.as_bytes() {
            if *c == b'\n' {
                self.send(b'\r');
            }
            self.send(*c);
        }
        Ok(())
    }
}

verus! {

proof fn lemma_write_seq_post_step<A: Ns16550aAccess>(
    start: A,
    mid: A,
    next: A,
    writes: Seq<(Ns16550aRegister, u8)>,
    i: int,
)
    requires
        0 <= i < writes.len(),
        start.write_post(writes[i].0, writes[i].1, &mid),
        write_seq_post(mid, writes[i + 1..], next),
    ensures
        write_seq_post(start, writes[i..], next),
{
    assert(writes[i..][1..] =~= writes[i + 1..]);
    assert(start.write_post(writes[i..][0].0, writes[i..][0].1, &mid));
}

} // verus!
