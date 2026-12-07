// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

use crate::io::PortWriteSequence;

use crate::{
    arch::device::io_port::{ReadWriteAccess, WriteOnlyAccess},
    info,
    io::{IoPort, sensitive_io_port},
};

sensitive_io_port! {
    unsafe {
        static MASTER_CMD: IoPort<u8, WriteOnlyAccess> = IoPort::new(0x20);
        static MASTER_DATA: IoPort<u8, ReadWriteAccess> = IoPort::new(0x21);
        static SLAVE_CMD: IoPort<u8, WriteOnlyAccess> = IoPort::new(0xA0);
        static SLAVE_DATA: IoPort<u8, WriteOnlyAccess> = IoPort::new(0xA1);
    }
}

#[verus_verify]
const IRQ_OFFSET: u8 = 0x20;

verus! {

pub(super) open spec fn probe_writes() -> Seq<(u16, u8)> {
    seq![(0xA1, 0xFF), (0x21, 0xFB)]
}

pub(super) open spec fn mask_writes(master_mask: u8, slave_mask: u8) -> Seq<(u16, u8)> {
    seq![
        (0x20, 0x11),
        (0xA0, 0x11),
        (0x21, 0x20),
        (0xA1, 0x28),
        (0x21, 4),
        (0xA1, 2),
        (0x21, 1),
        (0xA1, 1),
        (0x21, master_mask),
        (0xA1, slave_mask),
    ]
}

} // verus!
/// Probes whether a legacy 8259A PIC is present.
///
/// Reference: <https://elixir.bootlin.com/linux/v7.0/source/arch/x86/kernel/i8259.c#L306>
#[verus_spec(
    with Tracked(remaining): Tracked<&mut PortWriteSequence<u8>>,
    requires probe_writes().is_prefix_of(old(remaining)@),
    ensures old(remaining)@ == probe_writes() + final(remaining)@,
)]
pub(super) fn probe_legacy_pic() -> bool {
    // Mask all except cascade (IRQ 2) on master IMR.
    const PROBE_VAL: u8 = 0xFB;

    // Mask slave PIC first to avoid interrupts during probe.
    #[verus_spec(with Tracked(Some(remaining)))]
    SLAVE_DATA.write(0xFF);

    // Mask master PIC except cascade (IRQ 2).
    #[verus_spec(with Tracked(Some(remaining)))]
    MASTER_DATA.write(PROBE_VAL);
    proof! { assert(old(remaining)@ =~= probe_writes() + remaining@); }

    // Read back from master PIC. If the port exists, it returns what we wrote.
    // If it's a memory hole (no PIC), it usually returns 0xFF or 0x00.
    MASTER_DATA.read() == PROBE_VAL
}

/// Initializes and disables the 8259 Programmable Interrupt Controller (PIC).
pub(super) fn init_and_disable() {
    info!("Initializing PIC as disabled");

    /* OSTD's logging path stays outside the proof of the register writes.
     * Origin Rust: set_mask(0xff, 0xff);
     */
    init_and_disable_registers();
}

#[verus_spec(
    with Tracked(remaining): Tracked<&mut PortWriteSequence<u8>>,
    requires mask_writes(0xff, 0xff).is_prefix_of(old(remaining)@),
    ensures old(remaining)@ == mask_writes(0xff, 0xff) + final(remaining)@,
)]
pub(super) fn init_and_disable_registers() {
    #[verus_spec(with Tracked(remaining))]
    self::set_mask(0xff, 0xff);
}

#[verus_spec(
    with Tracked(remaining): Tracked<&mut PortWriteSequence<u8>>,
    requires mask_writes(master_mask, slave_mask).is_prefix_of(old(remaining)@),
    ensures old(remaining)@ == mask_writes(master_mask, slave_mask) + final(remaining)@,
)]
fn set_mask(master_mask: u8, slave_mask: u8) {
    // Start initialization.
    #[verus_spec(with Tracked(Some(remaining)))]
    MASTER_CMD.write(0x11);
    #[verus_spec(with Tracked(Some(remaining)))]
    SLAVE_CMD.write(0x11);

    // Set offsets.
    // - Map master PIC vector 0x00~0x07 to IRQ number 0x20~0x27.
    #[verus_spec(with Tracked(Some(remaining)))]
    MASTER_DATA.write(IRQ_OFFSET);
    // - Map slave PIC vector 0x00~0x07 to IRQ number 0x28~0x2f.
    #[verus_spec(with Tracked(Some(remaining)))]
    SLAVE_DATA.write(IRQ_OFFSET + 0x08);

    // Set up cascade (there is a slave PIC at IRQ2).
    #[verus_spec(with Tracked(Some(remaining)))]
    MASTER_DATA.write(4);
    #[verus_spec(with Tracked(Some(remaining)))]
    SLAVE_DATA.write(2);

    // Set up interrupt mode (1 is 8086/88 mode, 2 is auto EOI).
    #[verus_spec(with Tracked(Some(remaining)))]
    MASTER_DATA.write(1);
    #[verus_spec(with Tracked(Some(remaining)))]
    SLAVE_DATA.write(1);

    // Mask interrupts.
    #[verus_spec(with Tracked(Some(remaining)))]
    MASTER_DATA.write(master_mask);
    #[verus_spec(with Tracked(Some(remaining)))]
    SLAVE_DATA.write(slave_mask);
    proof! { assert(old(remaining)@ =~= mask_writes(master_mask, slave_mask) + remaining@); }
}
