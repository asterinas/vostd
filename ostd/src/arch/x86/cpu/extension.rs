// SPDX-License-Identifier: MPL-2.0
//! x86 ISA extensions.
use vstd::prelude::*;
use vstd_extra::{once::OnceImpl, resource_invariant::ValueInvariant};

use crate::specs::context::cpu_feature_model;

use bitflags::bitflags;

use super::cpuid::cpuid;

verus! {

ghost struct DetectedExtensions;

impl ValueInvariant<IsaExtensions> for DetectedExtensions {
    open spec fn inv(flags: IsaExtensions) -> bool {
        &&& flags.contains(IsaExtensions::RDRAND) == cpu_feature_model().supports_rdrand
        &&& flags.contains(IsaExtensions::XAPIC) == cpu_feature_model().supports_xapic
        &&& flags.contains(IsaExtensions::X2APIC) == cpu_feature_model().supports_x2apic
    }
}

/* OnceImpl checks the relation between the published flags and CPUID.
 * Origin Rust: static GLOBAL_ISA_EXTENSIONS: Once<IsaExtensions> = Once::new();
 */

exec static GLOBAL_ISA_EXTENSIONS: OnceImpl<IsaExtensions, DetectedExtensions>
    ensures
        GLOBAL_ISA_EXTENSIONS.wf(),
{
    OnceImpl::new(Ghost(DetectedExtensions))
}

} // verus!
/// Detects available x86 ISA extensions.
pub(in crate::arch) fn init() {
    let global_isa_extensions = detect();
    crate::info!("Detected ISA extensions: {:?}", global_isa_extensions);
    /* Publish the detected flags in the verified once cell.
     * Origin Rust: GLOBAL_ISA_EXTENSIONS.call_once(|| global_isa_extensions);
     */
    GLOBAL_ISA_EXTENSIONS.init(global_isa_extensions);
}

/// Checks if the specified set of ISA extensions are available.
#[verus_spec(ret => ensures
    required == IsaExtensions::RDRAND ==> ret == cpu_feature_model().supports_rdrand,
    required == IsaExtensions::XAPIC ==> ret == cpu_feature_model().supports_xapic,
    required == IsaExtensions::X2APIC ==> ret == cpu_feature_model().supports_x2apic,
)]
pub fn has_extensions(required: IsaExtensions) -> bool {
    /* The early boot entry is disabled in VOSTD. Initialize on the first
     * query as well so that read_random remains callable before boot init.
     * Origin Rust: GLOBAL_ISA_EXTENSIONS.get().unwrap().contains(required)
     */
    super::cached(&GLOBAL_ISA_EXTENSIONS, detect).contains(required)
}

macro_rules! define_isa_extensions {
    { $(leaf $leaf:literal, subleaf $subleaf:literal => {
        $($name:ident, $reg:ident ($bit:literal), $doc:literal; )*
    })* } => {
        define_isa_extension_type! {
            $($($name, $doc;)*)*
        }

        /* Expand the original flag table at compile time so Verus sees the
         * CPUID register and bit associated with each modeled flag.
         * Origin Rust:
         * for ext_leaf in EXTENSION_TABLE.iter() {
         *     let Some(CpuidResult { ebx, ecx, edx, .. }) =
         *         cpuid(ext_leaf.leaf, ext_leaf.subleaf) else { continue; };
         *     for ext_data in ext_leaf.data.iter() {
         *         let bits = match ext_data.reg {
         *             Reg::Ebx => ebx, Reg::Ecx => ecx, Reg::Edx => edx,
         *         };
         *         if bits & (1 << ext_data.bit) != 0 {
         *             global_isa_extensions |= ext_data.flag;
         *         }
         *     }
         * }
         */
        #[verus_spec(flags => ensures DetectedExtensions::inv(flags))]
        fn detect() -> IsaExtensions {
            proof! { IsaExtensions::lemma_flag_bits(); }
            let mut bits = 0u128;
            $(
                if let Some(regs) = cpuid($leaf, $subleaf) {
                    $(
                        if bitflags::paste::paste! { regs.[<$reg:lower>] } & (1u32 << $bit) != 0 {
                            let mask = IsaExtensions::$name.bits();
                            bitflags::paste::paste! {
                                proof! {
                                    let index = IsaExtensions::[<$name _INDEX>];
                                    lemma_insert_bit(bits, index, IsaExtensions::RDRAND_INDEX);
                                    lemma_insert_bit(bits, index, IsaExtensions::XAPIC_INDEX);
                                    lemma_insert_bit(bits, index, IsaExtensions::X2APIC_INDEX);
                                }
                            }
                            bits |= mask;
                        }
                    )*
                }
            )*
            IsaExtensions::from_bits_retain(bits)
        }
    };
}

macro_rules! define_isa_extension_type {
    { $($name:ident, $doc:literal;)* } => {
        bitflags! {
            /// x86 ISA extensions.
            #[derive(Clone, Copy, Debug)]
            pub struct IsaExtensions: u128 {
                $(
                    #[doc = $doc]
                    const $name = 1u128 << ${index()};
                )*
            }
        }
        bitflags::paste::paste! {
            verus! {
                impl IsaExtensions {
                    $(spec const [<$name _INDEX>]: u32 = ${index()};)*

                    proof fn lemma_flag_bits()
                        ensures
                            $(Self::$name.bits() == (1u128 << Self::[<$name _INDEX>]),
                              (0u128 & Self::$name.bits()) != Self::$name.bits(),)*
                    {
                        broadcast use IsaExtensions::lemma_consts;
                        $(assert(0u128 & (1u128 << Self::[<$name _INDEX>]) != (1u128 << Self::[<$name _INDEX>])) by (compute);)*
                    }
                }
            }
        }
    };
}

define_isa_extensions! {
    leaf 1, subleaf 0 => {
        VMX,          Ecx(5),  "The processor supports Virtual Machine Extensions.";
        X2APIC,       Ecx(21), "The processor supports x2APIC feature.";
        TSC_DEADLINE, Ecx(24), "The processor's local APIC timer supports \
                                one-shot operation using a TSC deadline value.";
        XSAVE,        Ecx(26), "The processor supports the XSAVE/XRSTOR \
                                processor extended states feature, \
                                the XSETBV/XGETBV instructions, and XCR0.";
        AVX,          Ecx(28), "The processor supports the AVX instruction extensions.";
        RDRAND,       Ecx(30), "The processor supports RDRAND instruction.";

        XAPIC,        Edx( 9), "APIC On-Chip.";
    }

    leaf 7, subleaf 0 => {
        FSGSBASE,     Ebx( 0), "Supports RDFSBASE/RDGSBASE/WRFSBASE/WRGSBASE.";
        AVX512F,      Ebx(16), "Supports the AVX512F instruction extensions.";
    }
}

verus! {

#[verifier::bit_vector]
proof fn lemma_insert_bit(bits: u128, index: u32, watched: u32)
    requires
        index < 128,
        watched < 128,
    ensures
        ({
            let mask = 1u128 << watched;
            ((bits | (1u128 << index)) & mask == mask) == (index == watched || bits & mask == mask)
        }),
{
}

} // verus!
