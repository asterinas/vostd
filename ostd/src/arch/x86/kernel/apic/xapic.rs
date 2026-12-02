// SPDX-License-Identifier: MPL-2.0
#![expect(dead_code)]

use vstd::{arithmetic::div_mod::lemma_small_mod, prelude::*, raw_ptr::axiom_ptr_mut_from_data};
use vstd_extra::{external::ptr, layout::lemma_primitive_layout};

use crate::specs::context::cpu_feature_model;

use x86::{
    apic::xapic,
    msr::{IA32_APIC_BASE, rdmsr, wrmsr},
};

use super::ApicTimer;
use crate::mm;

verus! {

broadcast use axiom_ptr_mut_from_data;

/// The size of the xAPIC MMIO region.
///
/// Intel(R) 64 and IA-32 Architectures Software Developer's Manual, CHAPTER 11 ADVANCED
/// PROGRAMMABLE INTERRUPT CONTROLLER (APIC) says "The local-APIC register-address space comprises
/// the 4 KBytes at the physical address specified in the IA32_APIC_BASE MSR."
pub(super) const XAPIC_MMIO_SIZE: usize = mm::PAGE_SIZE;

#[derive(Debug)]
pub(super) struct XApic {
    mmio_start: *mut u32,
}

impl XApic {
    // The register file fits in the address space and is u32-aligned.
    #[verifier::type_invariant]
    closed spec fn type_inv(self) -> bool {
        self.mmio_start.addr() + 1024 <= usize::MAX && self.mmio_start.addr() % 4 == 0
    }

    /// The MMIO register-file base address, closed so `new`'s contract can
    /// name it without exposing the private field.
    pub closed spec fn mmio_addr(self) -> usize {
        self.mmio_start.addr()
    }

    /// Trusted: the register-file vaddr, as `XApic::new` maps it.
    pub uninterp spec fn apic_register_file_vaddr_spec() -> usize;
}

} // verus!
// The APIC instance can be shared among threads running on the same CPU, but not among those
// running on different CPUs. Therefore, it is not `Send`/`Sync`.
impl !Send for XApic {}
impl !Sync for XApic {}

#[verus_verify]
impl XApic {
    /// Creates an APIC instance for the local CPU's MMIO register file.
    /* Trusted (external_body): the usize-to-`*mut u32` cast is rejected by
     * the verifier. The contract identifies the address with the model and
     * guarantees four-byte alignment and room for the 1024-byte register file. */
    #[verus_verify(external_body)]
    #[verus_spec(ret =>
        ensures
            cpu_feature_model().max_basic_leaf >= 1 ==> (ret is Some) == cpu_feature_model().supports_xapic,
            ret matches Some(x) ==> {
                &&& x.mmio_addr() == XApic::apic_register_file_vaddr_spec()
                &&& XApic::apic_register_file_vaddr_spec() + 1024 <= usize::MAX
                &&& XApic::apic_register_file_vaddr_spec() % 4 == 0
            },
    )]
    pub(super) fn new() -> Option<Self> {
        if !Self::has_xapic() {
            return None;
        }
        // SAFETY: xAPIC is present.
        let address = mm::paddr_to_vaddr(unsafe { read_xapic_base_address() });
        Some(Self {
            mmio_start: address as *mut u32,
        })
    }

    /// Reads a register from the MMIO region.
    #[verus_spec(
        requires
            offset % 4 == 0,
            offset < 1024,
    )]
    fn read(&self, offset: u32) -> u32 {
        assert!(offset as usize % 4 == 0);
        let index = offset as usize / 4;
        debug_assert!(index < 256);
        proof! {
            lemma_primitive_layout();
            use_type_invariant(self);
            lemma_small_mod(
                (self.mmio_start.addr() + index * size_of::<u32>()) as nat,
                usize::MAX as nat + 1,
            );
        }
        // The verified volatile access uses the direct mapping of the APIC register file.
        unsafe {
            #[verus_spec(with Ghost(false), Tracked(None))]
            ptr::read_volatile_wrapper(ptr::ptr_mut_add(self.mmio_start, index))
        }
    }

    /// Writes a register in the MMIO region.
    #[verus_spec(
        requires
            offset % 4 == 0,
            offset < 1024,
    )]
    fn write(&self, offset: u32, val: u32) {
        assert!(offset as usize % 4 == 0);
        let index = offset as usize / 4;
        debug_assert!(index < 256);
        proof! {
            lemma_primitive_layout();
            use_type_invariant(self);
            lemma_small_mod(
                (self.mmio_start.addr() + index * size_of::<u32>()) as nat,
                usize::MAX as nat + 1,
            );
        }
        // The verified volatile access uses the direct mapping of the APIC register file.
        unsafe {
            #[verus_spec(with Ghost(false), Tracked(None))]
            ptr::write_volatile_wrapper(ptr::ptr_mut_add(self.mmio_start, index), val)
        }
    }

    pub(super) fn enable(&mut self) {
        const XAPIC_ENABLE_BITS: u64 = {
            // IA32_APIC_BASE MSR's EN bit: xAPIC global enable/disable
            const EN_BIT_IDX: u8 = 11;

            1 << EN_BIT_IDX
        };

        proof! {
            use_type_invariant(&*self);
        }
        // SAFETY: These operations enable xAPIC, which is safe because `XApic` will only be
        // constructed if xAPIC is known to be present.
        unsafe {
            // Enable xAPIC if it is not enabled by default.
            wrmsr(
                IA32_APIC_BASE,
                read_xapic_base_address() as u64 | XAPIC_ENABLE_BITS,
            );

            // Set SVR. Enable APIC and set Spurious Vector to 15 (reserved IRQ number).
            let svr: u32 = (1 << 8) | 15;
            self.write(xapic::XAPIC_SVR, svr);
        }
    }

    #[verus_spec(returns cpu_feature_model().supports_xapic)]
    pub(super) fn has_xapic() -> bool {
        // Read the CPUID leaf directly to relate its bit to the CPU feature model.
        // Origin Rust: has_extensions(IsaExtensions::XAPIC)
        if unsafe { core::arch::x86_64::__cpuid(0) }.eax < 1 {
            return false;
        }
        let value = unsafe { core::arch::x86_64::__cpuid(1) };
        // asterinas/asterinas#2395 corrected this check from EDX[8] (CMPXCHG8B) to EDX[9] (APIC).
        value.edx & (1 << 9) != 0
    }
}

#[verus_verify]
impl super::Apic for XApic {
    #[verus_spec(ret => ensures ret <= u8::MAX)]
    fn id(&self) -> u32 {
        proof! {
            use_type_invariant(self);
        }
        let raw = self.read(xapic::XAPIC_ID);
        proof! {
            assert((raw >> 24) & 0xff <= 0xffu32) by (bit_vector);
        }
        // Bits 31-24: APIC ID.
        (raw >> 24) & 0xff
    }

    fn version(&self) -> u32 {
        proof! {
            use_type_invariant(self);
        }
        self.read(xapic::XAPIC_VERSION)
    }

    fn eoi(&self) {
        proof! {
            use_type_invariant(self);
        }
        self.write(xapic::XAPIC_EOI, 0);
    }

    /* The polling loop terminates only on hardware action; whole op unverified. */
    #[verus_verify(external_body)]
    unsafe fn send_ipi(&self, icr: super::Icr) {
        let _guard = crate::trap::irq::disable_local();

        // SAFETY: These operations write the interrupt command to APIC and wait for results. The
        // caller guarantees it's safe to execute this interrupt command.
        self.write(xapic::XAPIC_ESR, 0);
        // The upper 32 bits of ICR must be written into XAPIC_ICR1 first,
        // because writing into XAPIC_ICR0 will trigger the action of
        // interrupt sending.
        self.write(xapic::XAPIC_ICR1, icr.upper());
        self.write(xapic::XAPIC_ICR0, icr.lower());
        loop {
            let icr = self.read(xapic::XAPIC_ICR0);
            if ((icr >> 12) & 0x1) == 0 {
                break;
            }
            if self.read(xapic::XAPIC_ESR) > 0 {
                break;
            }
        }
    }
}

#[verus_verify]
impl ApicTimer for XApic {
    fn set_timer_init_count(&self, value: u64) {
        proof! {
            use_type_invariant(self);
        }
        self.write(xapic::XAPIC_TIMER_INIT_COUNT, value as u32);
    }

    fn timer_current_count(&self) -> u64 {
        proof! {
            use_type_invariant(self);
        }
        self.read(xapic::XAPIC_TIMER_CURRENT_COUNT) as u64
    }

    fn set_lvt_timer(&self, value: u64) {
        proof! {
            use_type_invariant(self);
        }
        self.write(xapic::XAPIC_LVT_TIMER, value as u32);
    }

    fn set_timer_div_config(&self, div_config: super::DivideConfig) {
        proof! {
            use_type_invariant(self);
        }
        self.write(xapic::XAPIC_TIMER_DIV_CONF, div_config as u32);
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
        base % mm::PAGE_SIZE == 0,
        base + XAPIC_MMIO_SIZE <= usize::MAX,
        base <= 0xffff_f000usize,
)]
pub(super) unsafe fn read_xapic_base_address() -> usize {
    proof! {
        assert(forall|msr: u64| ((msr & 0xffff_f000) as usize) % mm::PAGE_SIZE == 0)
            by (bit_vector);
        assert(forall|msr: u64| ((msr & 0xffff_f000) as usize) <= 0xffff_f000usize)
            by (bit_vector);
    }
    (unsafe { rdmsr(IA32_APIC_BASE) & 0xffff_f000 }) as usize
}
