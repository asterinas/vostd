//! External specifications for the [`x86` crate](https://crates.io/crates/x86)
//! constants and MSR accessors. Constant values are trusted to match
//! the crate sources; the original constants are re-exported below. Also models the
//! [`x86_64` crate](https://crates.io/crates/x86_64) MSR accessors and
//! `core::arch::x86_64::_rdtsc`.
use vstd::{prelude::*, std_specs::ops::BitOrSpec};

use core::{arch::x86_64::CpuidResult, ops::BitOr};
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
use x86::{
    cpuid::CpuIdResult,
    msr as vmx_msr,
    vmx::vmcs::{
        control::{
            self, EntryControls, ExitControls, PinbasedControls, PrimaryControls, SecondaryControls,
        },
        guest,
    },
};
use x86_64::registers::{
    control::{Cr0, Cr0Flags},
    model_specific::{EferFlags, Msr},
};

verus! {

/// Exposes the four u32 result registers.
#[verifier::external_type_specification]
pub struct ExCpuIdResult(CpuIdResult);

/// Exposes the four u32 result registers of the `core::arch` CPUID intrinsics.
#[verifier::external_type_specification]
pub struct ExCpuidResult(CpuidResult);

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
// These encodings come from x86 0.52.0 and x86_64 0.15.5. Check each
// specification against the dependency during Rust constant evaluation.
macro_rules! specify_vmx_constants {
    ($module:ident; $($name:ident = $value:literal),+ $(,)?) => {
        pub use self::$module::{$($name),+};
        $(const _: () = assert!($name == $value);)+
        verus! {
            $(
                pub assume_specification[ $name ] -> u32
                    returns $value,
                ;
            )+
        }
    };
}

specify_vmx_constants! {
    vmx_msr;
    IA32_FEATURE_CONTROL = 0x3au32,
    IA32_VMX_BASIC = 0x480u32,
    IA32_VMX_PINBASED_CTLS = 0x481u32,
    IA32_VMX_PROCBASED_CTLS = 0x482u32,
    IA32_VMX_EXIT_CTLS = 0x483u32,
    IA32_VMX_ENTRY_CTLS = 0x484u32,
    IA32_VMX_PROCBASED_CTLS2 = 0x48bu32,
    IA32_VMX_TRUE_PINBASED_CTLS = 0x48du32,
    IA32_VMX_TRUE_PROCBASED_CTLS = 0x48eu32,
    IA32_VMX_TRUE_EXIT_CTLS = 0x48fu32,
    IA32_VMX_TRUE_ENTRY_CTLS = 0x490u32,
}

specify_vmx_constants! {
    guest;
    RIP = 0x681eu32,
}

specify_vmx_constants! {
    control;
    EPTP_FULL = 0x201au32,
    PINBASED_EXEC_CONTROLS = 0x4000u32,
    PRIMARY_PROCBASED_EXEC_CONTROLS = 0x4002u32,
    EXCEPTION_BITMAP = 0x4004u32,
    PAGE_FAULT_ERR_CODE_MASK = 0x4006u32,
    PAGE_FAULT_ERR_CODE_MATCH = 0x4008u32,
    CR3_TARGET_COUNT = 0x400au32,
    VMEXIT_CONTROLS = 0x400cu32,
    VMEXIT_MSR_STORE_COUNT = 0x400eu32,
    VMEXIT_MSR_LOAD_COUNT = 0x4010u32,
    VMENTRY_CONTROLS = 0x4012u32,
    VMENTRY_MSR_LOAD_COUNT = 0x4014u32,
    SECONDARY_PROCBASED_EXEC_CONTROLS = 0x401eu32,
}

// The bitflags backing fields are private, as for Cr0Flags.
macro_rules! specify_vmx_flags {
    ($ty:ident, $proxy:ident, $bits:ident, $word:ident, $group:ident; $($name:ident = $bit:literal),+ $(,)?) => {
        pub mod $group {
            use vstd::prelude::*;

            verus! {
                $(pub spec const $name: $word = (1 as $word) << $bit;)+
            }
        }
        $(const _: () = assert!($ty::$name.bits() == 1 << $bit);)+
        verus! {
            #[verifier::external_type_specification]
            #[verifier::external_body]
            pub struct $proxy($ty);

            pub uninterp spec fn $bits(flags: &$ty) -> $word;

            #[verifier::when_used_as_spec($bits)]
            pub assume_specification[ $ty::bits ](flags: &$ty) -> $word
                returns $bits(flags),
            ;

            $(
                pub assume_specification[ $ty::$name ] -> (flags: $ty)
                    ensures flags.bits() == $group::$name,
                ;
            )+
        }
    };
}

specify_vmx_flags! {
    PinbasedControls, ExPinbasedControls, pinbased_controls_bits, u32, vmx_pin;
    EXTERNAL_INTERRUPT_EXITING = 0,
    NMI_EXITING = 3,
    VMX_PREEMPTION_TIMER = 6,
}

specify_vmx_flags! {
    PrimaryControls, ExPrimaryControls, primary_controls_bits, u32, vmx_primary;
    HLT_EXITING = 7,
    CR3_LOAD_EXITING = 15,
    CR3_STORE_EXITING = 16,
    CR8_LOAD_EXITING = 19,
    CR8_STORE_EXITING = 20,
    MOV_DR_EXITING = 23,
    UNCOND_IO_EXITING = 24,
    SECONDARY_CONTROLS = 31,
}

specify_vmx_flags! {
    SecondaryControls, ExSecondaryControls, secondary_controls_bits, u32, vmx_secondary;
    ENABLE_EPT = 1,
    UNRESTRICTED_GUEST = 7,
}

specify_vmx_flags! {
    ExitControls, ExExitControls, exit_controls_bits, u32, vmx_exit;
    HOST_ADDRESS_SPACE_SIZE = 9,
    SAVE_IA32_PAT = 18,
    LOAD_IA32_PAT = 19,
    SAVE_IA32_EFER = 20,
    LOAD_IA32_EFER = 21,
}

specify_vmx_flags! {
    EntryControls, ExEntryControls, entry_controls_bits, u32, vmx_entry;
    IA32E_MODE_GUEST = 9,
    LOAD_IA32_PAT = 14,
    LOAD_IA32_EFER = 15,
}

specify_vmx_flags! {
    EferFlags, ExEferFlags, efer_flags_bits, u64, efer;
    LONG_MODE_ACTIVE = 10,
}

verus! {

/// Like rdmsr, a CR0 read returns an unconstrained value.
pub assume_specification[ Cr0::read_raw ]() -> u64
;

} // verus!
