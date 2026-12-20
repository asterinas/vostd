// SPDX-License-Identifier: MPL-2.0
//! x86 ISA extensions.
use vstd::prelude::*;

use crate::specs::context::{cpu_feature_model, cpuid_consistent};

use core::arch::x86_64::CpuidResult;

use bitflags::bitflags;
use spin::Once;

use super::cpuid::cpuid;

/// Detects available x86 ISA extensions.
pub(in crate::arch) fn init() {
    /* Verify the table traversal separately from logging and spin::Once publication.
     * Origin Rust:
     * let mut global_isa_extensions = IsaExtensions::empty();
     *
     * for ext_leaf in EXTENSION_TABLE.iter() {
     *     let Some(CpuidResult { ebx, ecx, edx, .. }) = cpuid(ext_leaf.leaf, ext_leaf.subleaf) else {
     *         continue;
     *     };
     *
     *     for ext_data in ext_leaf.data.iter() {
     *         let bits = match ext_data.reg {
     *             Reg::Ebx => ebx,
     *             Reg::Ecx => ecx,
     *             Reg::Edx => edx,
     *         };
     *         if bits & (1 << ext_data.bit) != 0 {
     *             global_isa_extensions |= ext_data.flag;
     *         }
     *     }
     * }
     */
    let global_isa_extensions = detect();
    crate::info!("Detected ISA extensions: {:?}", global_isa_extensions);

    GLOBAL_ISA_EXTENSIONS.call_once(|| global_isa_extensions);
}

/// Checks if the specified set of ISA extensions are available.
#[verus_verify(external_body)]
#[verus_spec(ret =>
    ensures
        required == IsaExtensions::RDRAND ==> ret == cpu_feature_model().supports_rdrand,
        required == IsaExtensions::XAPIC ==> ret == cpu_feature_model().supports_xapic,
        required == IsaExtensions::X2APIC ==> ret == cpu_feature_model().supports_x2apic,
        required == IsaExtensions::AVX ==> ret == cpu_feature_model().supports_avx,
        required == IsaExtensions::AVX512F ==> ret == cpu_feature_model().supports_avx512f,
)]
pub fn has_extensions(required: IsaExtensions) -> bool {
    GLOBAL_ISA_EXTENSIONS.get().unwrap().contains(required)
}

static GLOBAL_ISA_EXTENSIONS: Once<IsaExtensions> = Once::new();

macro_rules! define_isa_extensions {
    { $(leaf $leaf:literal, subleaf $subleaf:literal => {
        $($name:ident, $reg:ident ($bit:literal), $doc:literal; )*
    })* } => {
        define_isa_extension_type! {
            $($($name, $doc;)*)*
        }

        bitflags::paste::paste! {
            verus! {
                spec fn valid_extension_table(t: Seq<ExtensionLeaf>) -> bool {
                    &&& t.len() == ${count($leaf)}
                    $(
                        &&& t[${index()}].leaf == $leaf
                        &&& t[${index()}].subleaf == $subleaf
                        &&& t[${index()}].data@.len() == ${count($name)}
                        $(
                            &&& t[${index(1)}].data[${index()}].reg is $reg
                            &&& t[${index(1)}].data[${index()}].bit == $bit
                            &&& t[${index(1)}].data[${index()}].flag == IsaExtensions::$name
                        )*
                    )*
                }

                impl IsaExtensions {
                    $($(
                        spec const [<$name _ROW>]: int = ${index(1)};
                        spec const [<$name _COL>]: int = ${index()};
                    )*)*
                }

                exec const EXTENSION_TABLE: &[ExtensionLeaf]
                    ensures valid_extension_table(EXTENSION_TABLE@),
                {
                    &[
                        $(ExtensionLeaf {
                            leaf: $leaf,
                            subleaf: $subleaf,
                            data: &[
                                $(ExtensionData {
                                    reg: Reg::$reg,
                                    bit: $bit,
                                    flag: IsaExtensions::$name,
                                },)*
                            ]
                        },)*
                    ]
                }

                proof fn lemma_flag_step(t: Seq<ExtensionLeaf>, i: int, j: int, regs: CpuidResult,
                    before: IsaExtensions, after: IsaExtensions)
                    requires
                        valid_extension_table(t), 0 <= i < t.len(), 0 <= j < t[i].data@.len(),
                        correct_prefix(before, i, j), t[i].leaf <= cpu_feature_model().max_basic_leaf,
                        cpuid_consistent(cpu_feature_model(), t[i].leaf, t[i].subleaf, regs),
                        after.bits() == if t[i].data[j].present(regs) {
                            before.bits() | t[i].data[j].flag.bits()
                        } else { before.bits() },
                    ensures correct_prefix(after, i, j + 1),
                {
                    IsaExtensions::lemma_flag_bits();
                    $($(
                        if i == ${index(1)} && j == ${index()} {
                            let index = IsaExtensions::[<$name _INDEX>];
                            lemma_insert_bit(before.bits(), index, IsaExtensions::RDRAND_INDEX);
                            lemma_insert_bit(before.bits(), index, IsaExtensions::VMX_INDEX);
                            lemma_insert_bit(before.bits(), index, IsaExtensions::TSC_DEADLINE_INDEX);
                            lemma_insert_bit(before.bits(), index, IsaExtensions::XSAVE_INDEX);
                            lemma_insert_bit(before.bits(), index, IsaExtensions::FSGSBASE_INDEX);
                            lemma_insert_bit(before.bits(), index, IsaExtensions::AVX_INDEX);
                            lemma_insert_bit(before.bits(), index, IsaExtensions::AVX512F_INDEX);
                            lemma_insert_bit(before.bits(), index, IsaExtensions::XAPIC_INDEX);
                            lemma_insert_bit(before.bits(), index, IsaExtensions::X2APIC_INDEX);
                        }
                    )*)*
                }
            }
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

verus! {

/// Extensions that describe in a CPUID leaf.
struct ExtensionLeaf {
    leaf: u32,
    subleaf: u32,
    data: &'static [ExtensionData],
}

/// An extension and its position (i.e., the register and the bit) in the CPUID result.
struct ExtensionData {
    reg: Reg,
    bit: u32,
    flag: IsaExtensions,
}

enum Reg {
    Ebx,
    Ecx,
    Edx,
}

impl ExtensionData {
    spec fn present(self, regs: CpuidResult) -> bool {
        let bits = match self.reg {
            Reg::Ebx => regs.ebx,
            Reg::Ecx => regs.ecx,
            Reg::Edx => regs.edx,
        };
        bits & (1u32 << self.bit) != 0
    }
}

spec fn passed(row: int, col: int, flag_row: int, flag_col: int) -> bool {
    flag_row < row || (row == flag_row && flag_col < col)
}

spec fn correct_prefix(flags: IsaExtensions, i: int, j: int) -> bool {
    &&& flags.contains(IsaExtensions::RDRAND) == (passed(
        i,
        j,
        IsaExtensions::RDRAND_ROW,
        IsaExtensions::RDRAND_COL,
    ) && cpu_feature_model().supports_rdrand)
    &&& flags.contains(IsaExtensions::XAPIC) == (passed(
        i,
        j,
        IsaExtensions::XAPIC_ROW,
        IsaExtensions::XAPIC_COL,
    ) && cpu_feature_model().supports_xapic)
    &&& flags.contains(IsaExtensions::X2APIC) == (passed(
        i,
        j,
        IsaExtensions::X2APIC_ROW,
        IsaExtensions::X2APIC_COL,
    ) && cpu_feature_model().supports_x2apic)
    &&& flags.contains(IsaExtensions::VMX) == (passed(
        i,
        j,
        IsaExtensions::VMX_ROW,
        IsaExtensions::VMX_COL,
    ) && cpu_feature_model().supports_vmx)
    &&& flags.contains(IsaExtensions::TSC_DEADLINE) == (passed(
        i,
        j,
        IsaExtensions::TSC_DEADLINE_ROW,
        IsaExtensions::TSC_DEADLINE_COL,
    ) && cpu_feature_model().supports_tsc_deadline)
    &&& flags.contains(IsaExtensions::XSAVE) == (passed(
        i,
        j,
        IsaExtensions::XSAVE_ROW,
        IsaExtensions::XSAVE_COL,
    ) && cpu_feature_model().supports_xsave)
    &&& flags.contains(IsaExtensions::FSGSBASE) == (passed(
        i,
        j,
        IsaExtensions::FSGSBASE_ROW,
        IsaExtensions::FSGSBASE_COL,
    ) && cpu_feature_model().supports_fsgsbase)
    &&& flags.contains(IsaExtensions::AVX) == (passed(
        i,
        j,
        IsaExtensions::AVX_ROW,
        IsaExtensions::AVX_COL,
    ) && cpu_feature_model().supports_avx)
    &&& flags.contains(IsaExtensions::AVX512F) == (passed(
        i,
        j,
        IsaExtensions::AVX512F_ROW,
        IsaExtensions::AVX512F_COL,
    ) && cpu_feature_model().supports_avx512f)
}

fn detect() -> (flags: IsaExtensions)
    ensures
        flags.contains(IsaExtensions::RDRAND) == cpu_feature_model().supports_rdrand,
        flags.contains(IsaExtensions::XAPIC) == cpu_feature_model().supports_xapic,
        flags.contains(IsaExtensions::X2APIC) == cpu_feature_model().supports_x2apic,
        flags.contains(IsaExtensions::VMX) == cpu_feature_model().supports_vmx,
        flags.contains(IsaExtensions::TSC_DEADLINE) == cpu_feature_model().supports_tsc_deadline,
        flags.contains(IsaExtensions::XSAVE) == cpu_feature_model().supports_xsave,
        flags.contains(IsaExtensions::FSGSBASE) == cpu_feature_model().supports_fsgsbase,
        flags.contains(IsaExtensions::AVX) == cpu_feature_model().supports_avx,
        flags.contains(IsaExtensions::AVX512F) == cpu_feature_model().supports_avx512f,
{
    proof {
        IsaExtensions::lemma_flag_bits();
    }
    let mut global_isa_extensions = IsaExtensions::empty();
    for ext_leaf in rows: EXTENSION_TABLE.iter()
        invariant
            valid_extension_table(rows.seq().unref()),
            correct_prefix(global_isa_extensions, rows.index(), 0),
    {
        let Some(CpuidResult { ebx, ecx, edx, .. }) = cpuid(ext_leaf.leaf, ext_leaf.subleaf) else {
            continue;
        };
        for ext_data in entries: ext_leaf.data.iter()
            invariant
                valid_extension_table(rows.seq().unref()),
                0 <= rows.index() < rows.seq().len(),
                *ext_leaf == *rows.seq()[rows.index()],
                entries.seq().unref() == ext_leaf.data@,
                ext_leaf.leaf <= cpu_feature_model().max_basic_leaf,
                cpuid_consistent(
                    cpu_feature_model(),
                    ext_leaf.leaf,
                    ext_leaf.subleaf,
                    CpuidResult { eax: 0, ebx, ecx, edx },
                ),
                correct_prefix(global_isa_extensions, rows.index(), entries.index()),
        {
            let ghost before = global_isa_extensions;
            let bits = match ext_data.reg {
                Reg::Ebx => ebx,
                Reg::Ecx => ecx,
                Reg::Edx => edx,
            };
            if bits & (1 << ext_data.bit) != 0 {
                global_isa_extensions |= ext_data.flag;
            }
            proof {
                lemma_flag_step(
                    rows.seq().unref(),
                    rows.index(),
                    entries.index(),
                    CpuidResult { eax: 0, ebx, ecx, edx },
                    before,
                    global_isa_extensions,
                );
            }
        }
    }
    global_isa_extensions
}

} // verus!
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
