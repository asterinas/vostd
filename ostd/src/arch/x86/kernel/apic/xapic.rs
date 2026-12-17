// SPDX-License-Identifier: MPL-2.0
#![expect(dead_code)]

use vstd::prelude::*;
use vstd_extra::SpecAccessors;

use crate::specs::context::cpu_feature_model;

use x86::{
    apic::xapic,
    msr::{IA32_APIC_BASE, rdmsr, wrmsr},
};

use super::ApicTimer;
use crate::{
    io::{IoMem, Sensitive},
    mm::{HasPaddr, HasSize},
};

verus! {

#[derive(Debug, SpecAccessors)]
pub(super) struct XApic {
    #[spec_accessor(pub(super), name = mapping)]
    io_mem: IoMem<Sensitive>,
}

impl XApic {
    #[verifier::type_invariant]
    closed spec fn type_inv(self) -> bool {
        &&& self.io_mem.length() == XAPIC_MMIO_SIZE
        &&& self.io_mem.mapped_start_spec() % 4 == 0
        &&& self.io_mem.mapped_start_spec() + XAPIC_MMIO_SIZE <= usize::MAX
        &&& !self.io_mem.tracks_writes()
    }
}

} // verus!
// The APIC instance can be shared among threads running on the same CPU, but not among those
// running on different CPUs. Therefore, it is not `Send`/`Sync`.
impl !Send for XApic {}
impl !Sync for XApic {}

#[verus_verify]
impl XApic {
    #[verus_verify(external_body)]
    #[verus_spec(ret =>
        requires
            io_mem.mapped_start_spec() % 4 == 0,
            io_mem.mapped_start_spec() + XAPIC_MMIO_SIZE <= usize::MAX,
            !io_mem.tracks_writes(),
        ensures
            cpu_feature_model().max_basic_leaf >= 1 ==> (ret is Some) == cpu_feature_model().supports_xapic,
            ret matches Some(x) ==> {
                &&& x.mapping().paddr() == io_mem.paddr()
                &&& x.mapping().mapped_start_spec() == io_mem.mapped_start_spec()
            },
    )]
    pub(super) fn new(io_mem: &IoMem<Sensitive>) -> Option<Self> {
        if !Self::has_xapic() {
            return None;
        }

        // SAFETY: xAPIC is present.
        assert_eq!(io_mem.paddr(), unsafe { read_xapic_base_address() });
        assert_eq!(io_mem.size(), XAPIC_MMIO_SIZE);
        Some(Self {
            io_mem: io_mem.clone(),
        })
    }
}

#[verus_verify]
impl XApic {
    #[verus_spec(ret =>
        ensures
            ret == cpu_feature_model().supports_xapic,
    )]
    pub(super) fn has_xapic() -> bool {
        use crate::arch::cpu::extension::{IsaExtensions, has_extensions};

        has_extensions(IsaExtensions::XAPIC)
    }
}

#[verus_verify]
impl XApic {
    pub(super) fn enable(&mut self) {
        proof! { use_type_invariant(&*self); vstd_extra::layout::lemma_primitive_layout(); }
        const XAPIC_ENABLE_BITS: u64 = {
            // IA32_APIC_BASE MSR's EN bit: xAPIC global enable/disable
            const EN_BIT_IDX: u8 = 11;

            1 << EN_BIT_IDX
        };

        // SAFETY: These operations enable xAPIC, which is safe because `XApic` will only be
        // constructed if xAPIC is known to be present.
        unsafe {
            // Enable xAPIC if it is not enabled by default.
            wrmsr(
                IA32_APIC_BASE,
                self.io_mem.paddr() as u64 | XAPIC_ENABLE_BITS,
            );

            // Set SVR. Enable APIC and set Spurious Vector to 15 (reserved IRQ number).
            let svr: u32 = (1 << 8) | 15;
            #[verus_spec(with Tracked(None))]
            self.io_mem.write_once(xapic::XAPIC_SVR as usize, &svr);
        }
    }
}

#[verus_verify]
impl super::Apic for XApic {
    #[verus_spec(ret => ensures ret <= u8::MAX)]
    fn id(&self) -> u32 {
        proof! { use_type_invariant(self); vstd_extra::layout::lemma_primitive_layout(); }
        let raw: u32 = unsafe { self.io_mem.read_once(xapic::XAPIC_ID as usize) };
        proof! { assert((raw >> 24) & 0xff <= 0xffu32) by (bit_vector); }
        // Bits 31-24: APIC ID.
        (raw >> 24) & 0xff
    }

    fn version(&self) -> u32 {
        proof! { use_type_invariant(self); vstd_extra::layout::lemma_primitive_layout(); }
        unsafe { self.io_mem.read_once(xapic::XAPIC_VERSION as usize) }
    }

    fn eoi(&self) {
        proof! { use_type_invariant(self); vstd_extra::layout::lemma_primitive_layout(); }
        unsafe {
            #[verus_spec(with Tracked(None))]
            self.io_mem.write_once(xapic::XAPIC_EOI as usize, &0u32)
        };
    }

    #[verifier::exec_allows_no_decreases_clause]
    unsafe fn send_ipi(&self, icr: super::Icr) {
        proof! {
            use_type_invariant(self);
            vstd_extra::layout::lemma_primitive_layout();
        }
        let _guard = crate::irq::disable_local();

        // SAFETY: These operations write the interrupt command to APIC and wait for results. The
        // caller guarantees it's safe to execute this interrupt command.
        unsafe {
            #[verus_spec(with Tracked(None))]
            self.io_mem.write_once(xapic::XAPIC_ESR as usize, &0u32);
            // The upper 32 bits of ICR must be written into XAPIC_ICR1 first,
            // because writing into XAPIC_ICR0 will trigger the action of
            // interrupt sending.
            #[verus_spec(with Tracked(None))]
            self.io_mem
                .write_once(xapic::XAPIC_ICR1 as usize, &icr.upper());
            #[verus_spec(with Tracked(None))]
            self.io_mem
                .write_once(xapic::XAPIC_ICR0 as usize, &icr.lower());
            #[verus_spec(invariant
                self.type_inv(),
                size_of::<u32>() == 4,
                align_of::<u32>() == 4,
            )]
            loop {
                let icr = self.io_mem.read_once::<u32>(xapic::XAPIC_ICR0 as usize);
                if ((icr >> 12) & 0x1) == 0 {
                    break;
                }
                if self.io_mem.read_once::<u32>(xapic::XAPIC_ESR as usize) > 0 {
                    break;
                }
            }
        }
    }
}

#[verus_verify]
impl ApicTimer for XApic {
    fn set_timer_init_count(&self, value: u64) {
        proof! { use_type_invariant(self); vstd_extra::layout::lemma_primitive_layout(); }
        unsafe {
            #[verus_spec(with Tracked(None))]
            self.io_mem
                .write_once(xapic::XAPIC_TIMER_INIT_COUNT as usize, &(value as u32))
        };
    }

    fn timer_current_count(&self) -> u64 {
        proof! { use_type_invariant(self); vstd_extra::layout::lemma_primitive_layout(); }
        unsafe {
            self.io_mem
                .read_once::<u32>(xapic::XAPIC_TIMER_CURRENT_COUNT as usize) as u64
        }
    }

    fn set_lvt_timer(&self, value: u64) {
        proof! { use_type_invariant(self); vstd_extra::layout::lemma_primitive_layout(); }
        unsafe {
            #[verus_spec(with Tracked(None))]
            self.io_mem
                .write_once(xapic::XAPIC_LVT_TIMER as usize, &(value as u32))
        };
    }

    fn set_timer_div_config(&self, div_config: super::DivideConfig) {
        proof! { use_type_invariant(self); vstd_extra::layout::lemma_primitive_layout(); }
        unsafe {
            #[verus_spec(with Tracked(None))]
            self.io_mem
                .write_once(xapic::XAPIC_TIMER_DIV_CONF as usize, &(div_config as u32))
        };
    }
}

/// Reads xAPIC base address from the MSR.
///
/// # Safety
///
/// The caller must ensure that xAPIC is present.
#[verus_verify]
#[verus_spec(base =>
    ensures
        base % XAPIC_MMIO_SIZE == 0,
        base + XAPIC_MMIO_SIZE <= usize::MAX,
        base <= 0xffff_f000usize,
)]
pub(super) unsafe fn read_xapic_base_address() -> usize {
    proof! {
        assert(forall|msr: u64| ((msr & 0xffff_f000) as usize) % XAPIC_MMIO_SIZE == 0)
            by (bit_vector);
        assert(forall|msr: u64| ((msr & 0xffff_f000) as usize) <= 0xffff_f000usize)
            by (bit_vector);
    }
    (unsafe { rdmsr(IA32_APIC_BASE) & 0xffff_f000 }) as usize
}

/// The size of the xAPIC MMIO region.
///
/// Intel(R) 64 and IA-32 Architectures Software Developer's Manual, CHAPTER 11 ADVANCED
/// PROGRAMMABLE INTERRUPT CONTROLLER (APIC) says "The local-APIC register-address space comprises
/// the 4 KBytes at the physical address specified in the IA32_APIC_BASE MSR."
#[verus_verify]
pub(super) const XAPIC_MMIO_SIZE: usize = crate::mm::PAGE_SIZE;
