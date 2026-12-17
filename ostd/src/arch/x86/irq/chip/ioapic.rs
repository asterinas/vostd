// SPDX-License-Identifier: MPL-2.0
#![expect(dead_code)]

use vstd::{bits::lemma_low_bits_mask_values, prelude::*};
use vstd_extra::layout::lemma_primitive_layout;

use crate::io::IoMemWriteSequence;

use bit_field::BitField;

use crate::{
    Error, Result, /*info,*/
    io::{IoMem, /*IoMemAllocatorBuilder,*/ Sensitive},
    /*irq::IrqLine,*/
    mm::HasPaddr,
};

/// I/O Advanced Programmable Interrupt Controller (APIC).
///
/// It is used to distribute external interrupts in a more advanced manner than that of the
/// standard 8259 PIC. With the I/O APIC, interrupts can be distributed to physical or logical
/// (clusters of) processors and can be prioritized. Each I/O APIC typically handles 24 external
/// interrupts.
///
/// See also <https://wiki.osdev.org/IOAPIC>.
#[verus_verify]
pub(super) struct IoApic {
    access: IoApicAccess,
    interrupt_base: u32,
    max_redirection_entry: u8,
}

verus! {

impl IoApic {
    // `max_redirection_entry <= 119` is an 8-bit IOREGSEL bound deferred to `IoApic::new`.
    #[verifier::type_invariant]
    closed spec fn type_inv(self) -> bool {
        &&& self.interrupt_base + self.max_redirection_entry <= u32::MAX
        &&& self.max_redirection_entry <= 119
    }

    pub(super) closed spec fn max_redirection_entry_spec(&self) -> u8 {
        self.max_redirection_entry
    }

    pub(super) open spec fn register_write_mmio(base: usize, register: u8, data: u32) -> Seq<
        (usize, usize, u32),
    > {
        seq![(base, 0x00usize, register as u32), (base, 0x10usize, data)]
    }

    pub(super) open spec fn disable_writes(base: usize, index: u8) -> Seq<(usize, usize, u32)> {
        Self::register_write_mmio(base, (0x10 + 2 * index) as u8, 1u32 << 16)
            + Self::register_write_mmio(base, (0x11 + 2 * index) as u8, 0u32)
    }
}

} // verus!
#[verus_verify]
impl IoApic {
    /*/// # Safety
    ///
    /// The caller must ensure that the base address is a valid I/O APIC base address.
    pub(super) unsafe fn new(
        base_address: usize,
        base_interrupt: u32,
        io_mem_builder: &IoMemAllocatorBuilder,
    ) -> Option<Self> {
        // SAFETY: The safety is upheld by the caller.
        let mut access = unsafe { IoApicAccess::new(base_address, io_mem_builder) };

        // SAFETY: IOAPICID is safe to read.
        let reg_id = unsafe { access.read(IoApicAccess::IOAPICID) };
        // SAFETY: IOAPICVER is safe to read.
        let reg_ver = unsafe { access.read(IoApicAccess::IOAPICVER) };
        // SAFETY: IOAPICARB is safe to read.
        let reg_arb = unsafe { access.read(IoApicAccess::IOAPICARB) };
        if reg_id == u32::MAX && reg_ver == u32::MAX && reg_arb == u32::MAX {
            crate::warn!(
                "IOAPIC {:#x} registers return all ones, skipping",
                base_address
            );
            return None;
        }

        let max_redirection_entry = access.max_redirection_entry();
        if base_interrupt
            .checked_add(max_redirection_entry as u32)
            .is_none()
        {
            crate::warn!(
                "IOAPIC {:#x} GSI range overflows ({}+{}), skipping",
                base_address,
                base_interrupt,
                max_redirection_entry
            );
            return None;
        }

        info!(
            "IOAPIC found at {:#x}, ID {}, version {}, interrupt base {}, interrupt count {}",
            base_address,
            access.id(),
            access.version(),
            base_interrupt,
            max_redirection_entry,
        );

        let mut ioapic = Self {
            access,
            interrupt_base: base_interrupt,
            max_redirection_entry,
        };

        // Initialize all the entries to the disabled state.
        for index in 0..=max_redirection_entry {
            ioapic.disable(index).unwrap();
        }

        Some(ioapic)
    }

    /// Enables an entry.
    ///
    /// The caller should ensure that the IRQ line is not released before the entry is disabled.
    /// Otherwise, it will be considered a logical error.
    ///
    /// # Errors
    ///
    /// This method will fail if the index exceeds the I/O APIC's maximum redirection entry, or if
    /// the entry is in use.
    pub(super) fn enable(&mut self, index: u8, irq: &IrqLine) -> Result<()> {
        if index > self.max_redirection_entry {
            return Err(Error::InvalidArgs);
        }

        // SAFETY: `index` is inbound. The redirection table is safe to read.
        let value = unsafe { self.access.read(IoApicAccess::IOREDTBL + 2 * index) };
        if value.get_bits(0..8) as u8 != 0 {
            return Err(Error::AccessDenied);
        }

        if let Some(remapping_index) = irq.remapping_index() {
            // Intel(R) Virtualization Technology for Directed I/O (Revision 5.0), Section 5.1.5.1
            // I/OxAPIC Programming says "Bit 48 in the I/OxAPIC RTE is Set to indicate the
            // Interrupt is in Remappable format."
            let mut value: u64 = irq.num() as u64 | 0x1_0000_0000_0000;

            // "The Interrupt_Index[14:0] is programmed in bits 63:49 of the I/OxAPIC RTE. The most
            // significant bit of the Interrupt_Index (Interrupt_Index[15]) is programmed in bit 11
            // of the I/OxAPIC RTE."
            value |= ((remapping_index & 0x8000) >> 4) as u64;
            value |= (remapping_index as u64 & 0x7FFF) << 49;

            // SAFETY: `index` is inbound. It is safe to enable the redirection entry with the
            // correct remapping index.
            unsafe {
                self.access.write(
                    IoApicAccess::IOREDTBL + 2 * index,
                    value.get_bits(0..32) as u32,
                );
                self.access.write(
                    IoApicAccess::IOREDTBL + 2 * index + 1,
                    value.get_bits(32..64) as u32,
                );
            }
        } else {
            // SAFETY: `index` is inbound. It is safe to enable the redirection entry with the
            // legal IRQ number.
            unsafe {
                self.access
                    .write(IoApicAccess::IOREDTBL + 2 * index, irq.num() as u32);
                self.access.write(IoApicAccess::IOREDTBL + 2 * index + 1, 0);
            }
        }

        Ok(())
    }*/

    /// Disables an entry.
    ///
    /// # Errors
    ///
    /// This method will fail if the index exceeds the I/O APIC's maximum redirection entry.
    #[verus_spec(ret =>
        with Tracked(remaining): Tracked<&mut IoMemWriteSequence<u32>>,
        requires
            index <= old(self).max_redirection_entry_spec() ==> Self::disable_writes(
                old(self).address(),
                index,
            ).is_prefix_of(old(remaining)@),
        ensures
            *final(self) == *old(self),
            old(self).max_redirection_entry_spec() <= 119,
            final(remaining).id() == old(remaining).id(),
            index > old(self).max_redirection_entry_spec() ==> {
                &&& ret == Err(Error::InvalidArgs)
                &&& final(remaining)@ == old(remaining)@
            },
            index <= old(self).max_redirection_entry_spec() ==> {
                &&& ret is Ok
                &&& old(remaining)@ == Self::disable_writes(old(self).address(), index)
                    + final(remaining)@
            },
    )]
    pub(super) fn disable(&mut self, index: u8) -> Result<()> {
        proof! { use_type_invariant(&*self); }

        if index > self.max_redirection_entry {
            return Err(Error::InvalidArgs);
        }

        // SAFETY: `index` is inbound. Disabling the redirection entry is always safe.
        unsafe {
            // "Bit 16: Interrupt Mask - R/W. When this bit is 1, the interrupt signal is masked."
            #[verus_spec(with Tracked(remaining))]
            self.access
                .write(IoApicAccess::IOREDTBL + 2 * index, 1 << 16);
            proof! {
                let expected = Self::disable_writes(old(self).address(), index);
                assert(expected[2] == old(remaining)@[2] && expected[3] == old(remaining)@[3]);
            }
            #[verus_spec(with Tracked(remaining))]
            self.access.write(IoApicAccess::IOREDTBL + 2 * index + 1, 0);
        }

        Ok(())
    }

    /// Returns the base number of the global system interrupts controlled by the I/O APIC.
    #[verus_verify(dual_spec)]
    #[verus_spec(returns self.interrupt_base())]
    pub(super) fn interrupt_base(&self) -> u32 {
        self.interrupt_base
    }

    /// Returns the last number of the global system interrupts controlled by the I/O APIC.
    #[verus_spec(
        ensures
            self.interrupt_base() + self.max_redirection_entry_spec() <= u32::MAX,
        returns (self.interrupt_base() + self.max_redirection_entry_spec()) as u32,
    )]
    pub(super) fn interrupt_end(&self) -> u32 {
        proof! { use_type_invariant(self); }
        self.interrupt_base + self.max_redirection_entry as u32
    }

    /// Returns the base address of the I/O APIC.
    #[verus_verify(dual_spec)]
    #[verus_spec(returns self.address())]
    pub(super) fn address(&self) -> usize {
        self.access.io_mem.paddr()
    }
}

#[verus_verify]
struct IoApicAccess {
    io_mem: IoMem<Sensitive>,
}

verus! {

impl IoApicAccess {
    #[verifier::type_invariant]
    closed spec fn type_inv(self) -> bool {
        &&& self.io_mem.length() == Self::MMIO_SIZE
        &&& self.io_mem.mapped_start_spec() % 4 == 0
        &&& self.io_mem.mapped_start_spec() + Self::MMIO_SIZE <= usize::MAX
        &&& self.io_mem.tracks_writes()
    }
}

} // verus!
#[verus_verify]
impl IoApicAccess {
    /// I/O Register Select (index).
    const MMIO_REGSEL: usize = 0x00;
    /// I/O Window (data).
    const MMIO_WIN: usize = 0x10;
    /// The size of the MMIO region.
    ///
    /// I/O APICs only have two MMIO registers, at offsets 0x00 and 0x10. Therefore, the size of
    /// the MMIO region may be 0x20. However, we use a page here because (1) multiple I/O APICs
    /// typically use different MMIO pages and (2) TD guests do not support sub-page MMIO regions.
    const MMIO_SIZE: usize = crate::mm::PAGE_SIZE;

    /* Verus rejects `pub(self) const` inside `#[verus_verify] impl`; bare `const` is private.
     * Origin Rust: `pub(self) const` for IOAPICID, IOAPICVER, IOAPICARB, and IOREDTBL.
     */
    /// IOAPIC ID.
    const IOAPICID: u8 = 0x00;
    /// IOAPIC Version.
    const IOAPICVER: u8 = 0x01;
    /// IOAPIC Arbitration.
    const IOAPICARB: u8 = 0x02;
    /// Redirection Table.
    const IOREDTBL: u8 = 0x10;

    /*/// # Safety
    ///
    /// The caller must ensure that the base address is a valid I/O APIC base address.
    pub(self) unsafe fn new(base_address: usize, io_mem_builder: &IoMemAllocatorBuilder) -> Self {
        let io_mem = io_mem_builder.reserve(
            base_address..(base_address + Self::MMIO_SIZE),
            crate::mm::CachePolicy::Uncacheable,
        );

        Self { io_mem }
    }*/

    #[verus_spec(
        with Tracked(remaining): Tracked<&mut IoMemWriteSequence<u32>>,
        requires
            old(remaining)@.len() > 0,
            old(remaining)@[0] == (old(self).io_mem.paddr(), Self::MMIO_REGSEL, register as u32),
        ensures
            *final(self) == *old(self),
            final(remaining).id() == old(remaining).id(),
            final(remaining)@ == old(remaining)@.drop_first(),
    )]
    pub(self) unsafe fn read(&mut self, register: u8) -> u32 {
        proof! {
            use_type_invariant(&*self);
            lemma_primitive_layout();
        }
        // SAFETY: This reads data from an I/O APIC register. The safety is upheld by the caller.
        unsafe {
            #[verus_spec(with Tracked(Some(remaining)))]
            self.io_mem
                .write_once(Self::MMIO_REGSEL, &(register as u32));
            self.io_mem.read_once(Self::MMIO_WIN)
        }
    }

    #[verus_spec(
        with Tracked(remaining): Tracked<&mut IoMemWriteSequence<u32>>,
        requires
            IoApic::register_write_mmio(old(self).io_mem.paddr(), register, data).is_prefix_of(
                old(remaining)@,
            ),
        ensures
            *final(self) == *old(self),
            final(remaining).id() == old(remaining).id(),
            old(remaining)@ == IoApic::register_write_mmio(
                old(self).io_mem.paddr(),
                register,
                data,
            ) + final(remaining)@,
    )]
    pub(self) unsafe fn write(&mut self, register: u8, data: u32) {
        proof! {
            use_type_invariant(&*self);
            lemma_primitive_layout();
        }
        // SAFETY: This writes data to an I/O APIC register. The safety is upheld by the caller.
        unsafe {
            #[verus_spec(with Tracked(Some(remaining)))]
            self.io_mem
                .write_once(Self::MMIO_REGSEL, &(register as u32));
            #[verus_spec(with Tracked(Some(remaining)))]
            self.io_mem.write_once(Self::MMIO_WIN, &data);
        }
    }

    #[verus_spec(ret =>
        with Tracked(remaining): Tracked<&mut IoMemWriteSequence<u32>>,
        requires
            old(remaining)@.len() > 0,
            old(remaining)@[0] == (
                old(self).io_mem.paddr(),
                Self::MMIO_REGSEL,
                Self::IOAPICID as u32,
            ),
        ensures
            *final(self) == *old(self),
            final(remaining).id() == old(remaining).id(),
            final(remaining)@ == old(remaining)@.drop_first(),
            ret < 16,
    )]
    pub(self) fn id(&mut self) -> u8 {
        proof! {
            lemma_low_bits_mask_values();
            assert(forall|x: u32| #[trigger] ((x >> 24u32) & 15u32) < 16u32) by (bit_vector);
        }
        // IOAPICID: "Bit 24-27: IOAPIC Identification - R/W."
        // SAFETY: IOAPICID is safe to read.
        unsafe {
            (#[verus_spec(with Tracked(remaining))]
            self.read(Self::IOAPICID))
            .get_bits(24..28) as u8
        }
    }

    #[verus_spec(
        with Tracked(remaining): Tracked<&mut IoMemWriteSequence<u32>>,
        requires
            old(remaining)@.len() > 0,
            old(remaining)@[0] == (
                old(self).io_mem.paddr(),
                Self::MMIO_REGSEL,
                Self::IOAPICVER as u32,
            ),
        ensures
            *final(self) == *old(self),
            final(remaining).id() == old(remaining).id(),
            final(remaining)@ == old(remaining)@.drop_first(),
    )]
    pub(self) fn version(&mut self) -> u8 {
        // IOAPICVER: "Bit 7-0: APIC VERSION - RO."
        // SAFETY: IOAPICVER is safe to read.
        unsafe {
            (#[verus_spec(with Tracked(remaining))]
            self.read(Self::IOAPICVER))
            .get_bits(0..8) as u8
        }
    }

    #[verus_spec(
        with Tracked(remaining): Tracked<&mut IoMemWriteSequence<u32>>,
        requires
            old(remaining)@.len() > 0,
            old(remaining)@[0] == (
                old(self).io_mem.paddr(),
                Self::MMIO_REGSEL,
                Self::IOAPICVER as u32,
            ),
        ensures
            *final(self) == *old(self),
            final(remaining).id() == old(remaining).id(),
            final(remaining)@ == old(remaining)@.drop_first(),
    )]
    pub(self) fn max_redirection_entry(&mut self) -> u8 {
        // IOAPICVER: "Bit 16-23: Maximum Redirection Entry - RO."
        // SAFETY: IOAPICVER is safe to read.
        unsafe {
            (#[verus_spec(with Tracked(remaining))]
            self.read(Self::IOAPICVER))
            .get_bits(16..24) as u8
        }
    }
}
