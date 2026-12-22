//! External specifications for the [`x86` crate](https://crates.io/crates/x86)
//! constants and MSR accessors. Constant values are trusted to match
//! the crate sources; the original constants are re-exported below. Also models the
//! [`x86_64` crate](https://crates.io/crates/x86_64) MSR accessors and
//! `core::arch::x86_64::_rdtsc`.
use vstd::{prelude::*, std_specs::ops::BitOrSpec};

use core::{arch::x86_64::CpuidResult, ops::BitOr};
use x86::{cpuid::CpuIdResult, vmx::vmcs::control::PrimaryControls};

pub mod msr {
    pub use x86::msr::{IA32_VMX_MISC, rdmsr};
}

pub mod guest {
    pub use x86::vmx::vmcs::guest::{INTERRUPTIBILITY_STATE, RFLAGS, VMX_PREEMPTION_TIMER_VALUE};
}

pub mod control {
    pub use x86::vmx::vmcs::control::{
        PRIMARY_PROCBASED_EXEC_CONTROLS, PrimaryControls, VMENTRY_INTERRUPTION_INFO_FIELD,
    };
}

pub use x86::{
    apic::xapic::{
        XAPIC_EOI, XAPIC_ESR, XAPIC_ICR0, XAPIC_ICR1, XAPIC_ID, XAPIC_LVT_TIMER, XAPIC_SVR,
        XAPIC_TIMER_CURRENT_COUNT, XAPIC_TIMER_DIV_CONF, XAPIC_TIMER_INIT_COUNT, XAPIC_VERSION,
    },
    msr::{
        IA32_APIC_BASE, IA32_VMX_CR0_FIXED0, IA32_VMX_CR0_FIXED1, IA32_VMX_CR4_FIXED0,
        IA32_VMX_CR4_FIXED1, IA32_X2APIC_APICID, IA32_X2APIC_CUR_COUNT, IA32_X2APIC_DIV_CONF,
        IA32_X2APIC_EOI, IA32_X2APIC_ESR, IA32_X2APIC_ICR, IA32_X2APIC_INIT_COUNT,
        IA32_X2APIC_LVT_TIMER, IA32_X2APIC_SIVR, IA32_X2APIC_VERSION,
    },
};
use x86_64::registers::{control::Cr0Flags, model_specific::Msr};

verus! {

/// Exposes the four u32 result registers.
#[verifier::external_type_specification]
pub struct ExCpuIdResult(CpuIdResult);

/// Exposes the four u32 result registers of the `core::arch` CPUID intrinsics.
#[verifier::external_type_specification]
pub struct ExCpuidResult(CpuidResult);

pub assume_specification[ x86::msr::IA32_VMX_MISC ] -> u32
    returns
        0x0485u32,
;

pub assume_specification[ x86::vmx::vmcs::guest::VMX_PREEMPTION_TIMER_VALUE ] -> u32
    returns
        0x482eu32,
;

pub assume_specification[ x86::vmx::vmcs::guest::RFLAGS ] -> u32
    returns
        0x6820u32,
;

pub assume_specification[ x86::vmx::vmcs::guest::INTERRUPTIBILITY_STATE ] -> u32
    returns
        0x4824u32,
;

pub assume_specification[ x86::vmx::vmcs::control::PRIMARY_PROCBASED_EXEC_CONTROLS ] -> u32
    returns
        0x4002u32,
;

pub assume_specification[ x86::vmx::vmcs::control::VMENTRY_INTERRUPTION_INFO_FIELD ] -> u32
    returns
        0x4016u32,
;

pub assume_specification[ XAPIC_ID ] -> u32
    returns
        0x020u32,
;

pub assume_specification[ XAPIC_VERSION ] -> u32
    returns
        0x030u32,
;

pub assume_specification[ XAPIC_EOI ] -> u32
    returns
        0x0B0u32,
;

pub assume_specification[ XAPIC_SVR ] -> u32
    returns
        0x0F0u32,
;

pub assume_specification[ XAPIC_ESR ] -> u32
    returns
        0x280u32,
;

pub assume_specification[ XAPIC_ICR0 ] -> u32
    returns
        0x300u32,
;

pub assume_specification[ XAPIC_ICR1 ] -> u32
    returns
        0x310u32,
;

pub assume_specification[ XAPIC_LVT_TIMER ] -> u32
    returns
        0x320u32,
;

pub assume_specification[ XAPIC_TIMER_INIT_COUNT ] -> u32
    returns
        0x380u32,
;

pub assume_specification[ XAPIC_TIMER_CURRENT_COUNT ] -> u32
    returns
        0x390u32,
;

pub assume_specification[ XAPIC_TIMER_DIV_CONF ] -> u32
    returns
        0x3E0u32,
;

pub assume_specification[ IA32_APIC_BASE ] -> u32
    returns
        0x1bu32,
;

pub assume_specification[ IA32_VMX_CR0_FIXED0 ] -> u32
    returns
        0x486u32,
;

pub assume_specification[ IA32_VMX_CR0_FIXED1 ] -> u32
    returns
        0x487u32,
;

pub assume_specification[ IA32_VMX_CR4_FIXED0 ] -> u32
    returns
        0x488u32,
;

pub assume_specification[ IA32_VMX_CR4_FIXED1 ] -> u32
    returns
        0x489u32,
;

pub assume_specification[ IA32_X2APIC_APICID ] -> u32
    returns
        0x802u32,
;

pub assume_specification[ IA32_X2APIC_VERSION ] -> u32
    returns
        0x803u32,
;

pub assume_specification[ IA32_X2APIC_EOI ] -> u32
    returns
        0x80bu32,
;

pub assume_specification[ IA32_X2APIC_SIVR ] -> u32
    returns
        0x80fu32,
;

pub assume_specification[ IA32_X2APIC_ESR ] -> u32
    returns
        0x828u32,
;

pub assume_specification[ IA32_X2APIC_ICR ] -> u32
    returns
        0x830u32,
;

pub assume_specification[ IA32_X2APIC_LVT_TIMER ] -> u32
    returns
        0x832u32,
;

pub assume_specification[ IA32_X2APIC_INIT_COUNT ] -> u32
    returns
        0x838u32,
;

pub assume_specification[ IA32_X2APIC_CUR_COUNT ] -> u32
    returns
        0x839u32,
;

pub assume_specification[ IA32_X2APIC_DIV_CONF ] -> u32
    returns
        0x83eu32,
;

/// [x86::msr::rdmsr](https://docs.rs/x86/0.52.0/x86/msr/fn.rdmsr.html) returns an unconstrained value.
pub assume_specification[ x86::msr::rdmsr ](msr: u32) -> u64
    opens_invariants none
    no_unwind
;

/// [x86::msr::wrmsr](https://docs.rs/x86/0.52.0/x86/msr/fn.wrmsr.html).
pub assume_specification[ x86::msr::wrmsr ](msr: u32, value: u64)
    opens_invariants none
    no_unwind
;

/// `x86` 0.52.0 uses `bitflags` 1.3.2 with a private u32 field.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExPrimaryControls(PrimaryControls);

pub uninterp spec fn primary_controls_bits(controls: &PrimaryControls) -> u32;

#[verifier::when_used_as_spec(primary_controls_bits)]
pub assume_specification[ PrimaryControls::bits ](controls: &PrimaryControls) -> u32
    returns
        primary_controls_bits(controls),
    opens_invariants none
    no_unwind
;

pub assume_specification[ PrimaryControls::INTERRUPT_WINDOW_EXITING ] -> (controls: PrimaryControls)
    ensures
        controls.bits() == 4,
;

/// The `bitflags` backing field of `x86_64` 0.15.5's [`Cr0Flags`] is private.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCr0Flags(Cr0Flags);

pub spec const CR0_PE: u64 = 1;

pub spec const CR0_PG: u64 = 0x8000_0000;

pub uninterp spec fn cr0_flags_bits(flags: &Cr0Flags) -> u64;

#[verifier::when_used_as_spec(cr0_flags_bits)]
pub assume_specification[ Cr0Flags::bits ](flags: &Cr0Flags) -> u64
    returns
        cr0_flags_bits(flags),
    opens_invariants none
    no_unwind
;

pub assume_specification[ Cr0Flags::PROTECTED_MODE_ENABLE ] -> (flags: Cr0Flags)
    ensures
        flags.bits() == CR0_PE,
;

pub assume_specification[ Cr0Flags::PAGING ] -> (flags: Cr0Flags)
    ensures
        flags.bits() == CR0_PG,
;

/// `bitflags` implements OR as a total u64 union. The orphan rule prevents
/// implementing vstd's `BitOrSpecImpl` for this external type.
pub broadcast axiom fn axiom_cr0_flags_bitor_req(lhs: Cr0Flags, rhs: Cr0Flags)
    ensures
        #[trigger] <Cr0Flags as BitOrSpec>::bitor_req(lhs, rhs),
;

pub assume_specification[ <Cr0Flags as BitOr>::bitor ](lhs: Cr0Flags, rhs: Cr0Flags) -> (ret:
    Cr0Flags)
    ensures
        ret.bits() == (lhs.bits() | rhs.bits()),
;

/// Opaque external wrapper for the x86_64 crate's MSR handle.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExMsr(Msr);

/// [`Msr::new`](https://docs.rs/x86_64/0.15.5/x86_64/registers/model_specific/struct.Msr.html#method.new).
pub assume_specification[ Msr::new ](reg: u32) -> Msr
    opens_invariants none
    no_unwind
;

/// [`Msr::read`](https://docs.rs/x86_64/0.15.5/x86_64/registers/model_specific/struct.Msr.html#method.read)
/// returns an unconstrained value.
pub assume_specification[ Msr::read ](msr: &Msr) -> u64
    opens_invariants none
    no_unwind
;

/// [`Msr::write`](https://docs.rs/x86_64/0.15.5/x86_64/registers/model_specific/struct.Msr.html#method.write).
pub assume_specification[ Msr::write ](msr: &mut Msr, value: u64)
    opens_invariants none
    no_unwind
;

/// [`core::arch::x86_64::_rdtsc`](https://doc.rust-lang.org/core/arch/x86_64/fn._rdtsc.html)
/// returns an unconstrained value.
///
/// TODO: Upstream this specification to Verus `vstd`.
pub assume_specification[ core::arch::x86_64::_rdtsc ]() -> u64
    opens_invariants none
    no_unwind
;

} // verus!
