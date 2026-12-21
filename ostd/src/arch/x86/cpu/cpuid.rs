// SPDX-License-Identifier: MPL-2.0
//! CPU information from the CPUID instruction.
use vstd::{bytes::spec_u32_to_le_bytes, prelude::*};
use vstd_extra::{
    once::{OnceImpl, OnceInitializer},
    resource_invariant::{TrivialResourceInvariant, ValueInvariant},
};

use crate::specs::context::{cpu_feature_model, cpuid_consistent};

use core::arch::x86_64::CpuidResult;

verus! {

ghost struct BasicLeaf;

impl ValueInvariant<u32> for BasicLeaf {
    open spec fn inv(value: u32) -> bool {
        value == cpu_feature_model().max_basic_leaf
    }
}

/* The verified once cell requires a non-unwinding initializer with a
 * postcondition for the basic CPUID leaf.
 * Origin Rust: <none; new executable code>
 */

struct ReadBasicLeaf;

impl OnceInitializer<u32, BasicLeaf> for ReadBasicLeaf {
    fn initialize(self) -> u32 {
        core::arch::x86_64::__cpuid_count(Leaf::Base as u32, 0).eax
    }
}

/* Hypervisor and extended base leaves use the same non-unwinding initializer.
 * Origin Rust: <none; new executable code>
 */

struct ReadOtherLeaf(u32);

impl OnceInitializer<u32, TrivialResourceInvariant> for ReadOtherLeaf {
    fn initialize(self) -> u32 {
        core::arch::x86_64::__cpuid_count(self.0, 0).eax
    }
}

/* OnceImpl carries the invariant of each cached value.
 * Origin Rust: static MAX_LEAF: Once<u32> = Once::new();
 * static MAX_HYPERVISOR_LEAF: Once<u32> = Once::new();
 * static MAX_EXTENDED_LEAF: Once<u32> = Once::new();
 */

exec static MAX_LEAF: OnceImpl<u32, BasicLeaf>
    ensures
        MAX_LEAF.wf(),
{
    OnceImpl::new(Ghost(BasicLeaf))
}

exec static MAX_HYPERVISOR_LEAF: OnceImpl<u32, TrivialResourceInvariant>
    ensures
        MAX_HYPERVISOR_LEAF.wf(),
{
    OnceImpl::new(Ghost(TrivialResourceInvariant))
}

exec static MAX_EXTENDED_LEAF: OnceImpl<u32, TrivialResourceInvariant>
    ensures
        MAX_EXTENDED_LEAF.wf(),
{
    OnceImpl::new(Ghost(TrivialResourceInvariant))
}

} // verus!
#[repr(u32)]
#[verus_verify]
enum Leaf {
    Base = 0x00,
    Xstate = 0x0d,
    Tsc = 0x15,

    HypervisorBase = 0x40000000,
    KvmFeatures = 0x40000001,
    ExtBase = 0x80000000,
}

/// Executes the CPUID instruction for the given leaf and subleaf.
///
/// This method will return `None` if the leaf is not supported.
#[verus_spec(ret =>
    ensures
        leaf < 0x4000_0000 ==> (ret is Some) == (leaf <= cpu_feature_model().max_basic_leaf),
        ret matches Some(result) ==> cpuid_consistent(cpu_feature_model(), leaf, subleaf, result),
)]
pub fn cpuid(leaf: u32, subleaf: u32) -> Option<CpuidResult> {
    #[verus_spec(ret => ensures cpuid_consistent(cpu_feature_model(), leaf, subleaf, ret))]
    fn raw_cpuid(leaf: u32, subleaf: u32) -> CpuidResult {
        core::arch::x86_64::__cpuid_count(leaf, subleaf)
    }

    let max_leaf = if leaf < Leaf::HypervisorBase as u32 {
        // Standard leaves (0x0000_0000 - 0x3FFF_FFFF)
        /* The verified cell accepts an initializer with a no_unwind contract.
         * Origin Rust: *MAX_LEAF.call_once(|| raw_cpuid(Leaf::Base as u32, 0).eax)
         */
        *MAX_LEAF.call_once(ReadBasicLeaf)
    } else if leaf < Leaf::ExtBase as u32 {
        // Hypervisor leaves (0x4000_0000 - 0x7FFF_FFFF)
        /* Verus tracks the initializer's no_unwind contract on ReadOtherLeaf.
         * Origin Rust: *MAX_HYPERVISOR_LEAF.call_once(|| raw_cpuid(Leaf::HypervisorBase as u32, 0).eax)
         */
        *MAX_HYPERVISOR_LEAF.call_once(ReadOtherLeaf(Leaf::HypervisorBase as u32))
    } else {
        // Extended leaves (0x8000_0000 - 0xFFFF_FFFF)
        /* Verus tracks the initializer's no_unwind contract on ReadOtherLeaf.
         * Origin Rust: *MAX_EXTENDED_LEAF.call_once(|| raw_cpuid(Leaf::ExtBase as u32, 0).eax)
         */
        *MAX_EXTENDED_LEAF.call_once(ReadOtherLeaf(Leaf::ExtBase as u32))
    };

    if leaf > max_leaf {
        None
    } else {
        Some(raw_cpuid(leaf, subleaf))
    }
}

/// Queries the frequency in Hz of the Time Stamp Counter (TSC).
///
/// This is based on the information given by the CPUID instruction in the Time Stamp Counter and
/// Nominal Core Crystal Clock Information Leaf.
///
/// Note that the CPUID leaf is currently only supported by new Intel CPUs. This method will return
/// `None` if it is not supported.
#[verus_spec(returns cpu_feature_model().tsc_frequency_hz())]
pub(in crate::arch) fn query_tsc_freq() -> Option<u64> {
    let CpuidResult {
        eax: denominator,
        ebx: numerator,
        ecx: crystal_freq,
        ..
    } = cpuid(Leaf::Tsc as u32, 0)?;

    if denominator == 0 || numerator == 0 {
        return None;
    }

    // If the nominal core crystal clock frequency is not enumerated, we can either obtain that
    // information from a hardcoded table or rely on the processor base frequency. The Intel
    // documentation recommends the first approach [1], but Linux uses the second approach because
    // the first approach is difficult to implement correctly for all corner cases [2]. However,
    // the second approach does not provide 100% accurate frequencies, so Linux must adjust them at
    // runtime [2]. For now, we avoid these headaches by faithfully reporting that the TSC
    // frequency is unavailable.
    //
    // [1]: Intel(R) 64 and IA-32 Architectures Software Developer’s Manual,
    //      Section 20.7.3, Determining the Processor Base Frequency
    // [2]: https://github.com/torvalds/linux/commit/604dc9170f2435d27da5039a3efd757dceadc684
    if crystal_freq == 0 {
        return None;
    }

    proof! {
        assert(crystal_freq as int * numerator <= u64::MAX) by (nonlinear_arith);
    }
    Some((crystal_freq as u64) * (numerator as u64) / (denominator as u64))
}

/// Queries the supported XSTATE features, i.e., the supported bits of `XCR0` and `IA32_XSS`.
#[verus_spec(ret =>
    ensures
        (ret is Some) == (0x0d <= cpu_feature_model().max_basic_leaf),
)]
pub(in crate::arch) fn query_xstate_max_features() -> Option<u64> {
    let res0 = cpuid(Leaf::Xstate as u32, 0)?;
    let res1 = cpuid(Leaf::Xstate as u32, 1)?;

    // Supported bits in `XCR0`.
    let xcr_bits = (res0.eax as u64) | ((res0.edx as u64) << 32);
    // Supported bits in `IA32_XSS`.
    let xss_bits = (res1.ecx as u64) | ((res1.edx as u64) << 32);

    Some(xcr_bits | xss_bits)
}

/// Queries the size in bytes of the XSAVE area containing states enabled by `XCRO` and `IA32_XSS`.
#[verus_spec(ret =>
    ensures
        (ret is Some) == (0x0d <= cpu_feature_model().max_basic_leaf),
)]
pub(in crate::arch) fn query_xsave_area_size() -> Option<u32> {
    cpuid(Leaf::Xstate as u32, 1).map(|res| res.ebx)
}

/// Queries whether the system is running in QEMU.
///
/// This function uses the CPUID instruction to detect the QEMU hypervisor signature.
#[verus_verify]
pub(in crate::arch) fn query_if_running_in_qemu() -> bool {
    let Some(signature) = query_hypervisor_signature() else {
        return false;
    };

    // Check for the QEMU hypervisor signature: "TCGTCGTCGTCG" or "KVMKVMKVM\0\0\0".
    // Reference: <https://wiki.osdev.org/QEMU_fw_cfg#Detecting_QEMU>
    //
    // TODO: The "KVMKVMKVM\0\0\0" signature is commonly shared by KVM-based VMMs
    // (not unique to QEMU). Detecting QEMU via its ACPI tables
    // (e.g., OEM IDs or the QEMU0002 device) would generally be more accurate.
    /* Verus does not support byte-string array patterns in `matches!`.
     * Origin Rust: matches!(&signature, b"TCGTCGTCGTCG" | b"KVMKVMKVM\0\0\0")
     */
    &signature == b"TCGTCGTCGTCG" || &signature == b"KVMKVMKVM\0\0\0"
}

/// Queries whether the system is running under KVM.
#[verus_verify]
pub(in crate::arch) fn query_if_running_under_kvm() -> bool {
    let Some(signature) = query_hypervisor_signature() else {
        return false;
    };

    /* Verus does not support byte-string array patterns in `matches!`.
     * Origin Rust: matches!(&signature, b"KVMKVMKVM\0\0\0")
     */
    &signature == b"KVMKVMKVM\0\0\0"
}

/// Queries the 12-byte hypervisor signature.
#[verus_spec(ret =>
    ensures
        ret matches Some(signature) ==> exists|res: CpuidResult|
            #[trigger] cpuid_consistent(cpu_feature_model(), 0x4000_0000, 0, res)
                && signature@ == spec_u32_to_le_bytes(res.ebx)
                    + spec_u32_to_le_bytes(res.ecx)
                    + spec_u32_to_le_bytes(res.edx),
)]
fn query_hypervisor_signature() -> Option<[u8; 12]> {
    let result = cpuid(Leaf::HypervisorBase as u32, 0)?;

    let mut signature = [0u8; 12];
    signature[0..4].copy_from_slice(&result.ebx.to_ne_bytes());
    signature[4..8].copy_from_slice(&result.ecx.to_ne_bytes());
    signature[8..12].copy_from_slice(&result.edx.to_ne_bytes());

    Some(signature)
}

/// Queries if the KVM feature indicated by `bit` is available.
#[verus_spec(
    requires
        bit < 32,
)]
pub(in crate::arch) fn query_kvm_feature(bit: u32) -> bool {
    cpuid(Leaf::KvmFeatures as u32, 0).is_some_and(|result| result.eax & (1 << bit) != 0)
}
