// SPDX-License-Identifier: MPL-2.0
//! Types that represent guest-visible x86 CPU state.
use vstd::prelude::*;

/// Guest general-purpose registers, instruction pointer, and flags.
#[verus_verify]
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct VcpuRegs {
    /// The `RAX` register.
    pub rax: usize,
    /// The `RBX` register.
    pub rbx: usize,
    /// The `RCX` register.
    pub rcx: usize,
    /// The `RDX` register.
    pub rdx: usize,
    /// The `RSI` register.
    pub rsi: usize,
    /// The `RDI` register.
    pub rdi: usize,
    /// The `RBP` register.
    pub rbp: usize,
    /// The stack pointer.
    pub rsp: usize,
    /// The `R8` register.
    pub r8: usize,
    /// The `R9` register.
    pub r9: usize,
    /// The `R10` register.
    pub r10: usize,
    /// The `R11` register.
    pub r11: usize,
    /// The `R12` register.
    pub r12: usize,
    /// The `R13` register.
    pub r13: usize,
    /// The `R14` register.
    pub r14: usize,
    /// The `R15` register.
    pub r15: usize,
    /// The instruction pointer.
    pub rip: usize,
    /// The flags register.
    pub rflags: usize,
}

#[verus_verify]
impl VcpuRegs {
    /// Creates zeroed registers with the fixed bit of `RFLAGS` set.
    #[verifier::when_used_as_spec(new_spec)]
    #[verus_spec(returns Self::new_spec())]
    pub const fn new() -> Self {
        const RFLAGS_FIXED_BIT: usize = 1 << 1;

        proof! {
            assert(1usize << 1 == 2) by (bit_vector);
        }

        Self {
            rax: 0,
            rbx: 0,
            rcx: 0,
            rdx: 0,
            rsi: 0,
            rdi: 0,
            rbp: 0,
            rsp: 0,
            r8: 0,
            r9: 0,
            r10: 0,
            r11: 0,
            r12: 0,
            r13: 0,
            r14: 0,
            r15: 0,
            rip: 0,
            rflags: RFLAGS_FIXED_BIT,
        }
    }

    verus! {

pub open spec fn new_spec() -> Self {
    Self {
        rax: 0,
        rbx: 0,
        rcx: 0,
        rdx: 0,
        rsi: 0,
        rdi: 0,
        rbp: 0,
        rsp: 0,
        r8: 0,
        r9: 0,
        r10: 0,
        r11: 0,
        r12: 0,
        r13: 0,
        r14: 0,
        r15: 0,
        rip: 0,
        rflags: 2,
    }
}

} // verus!
}

#[verus_verify]
impl Default for VcpuRegs {
    #[verus_spec(returns Self::new())]
    fn default() -> Self {
        Self::new()
    }
}

/// Guest special-register state.
#[verus_verify]
#[repr(C)]
#[derive(Clone, Copy, Debug, /* Default, */ Eq, PartialEq)]
pub struct VcpuSregs {
    /// The code segment.
    pub cs: VcpuSegment,
    /// The data segment.
    pub ds: VcpuSegment,
    /// The extra data segment.
    pub es: VcpuSegment,
    /// The `FS` segment, including the `IA32_FS_BASE` MSR value.
    pub fs: VcpuSegment,
    /// The `GS` segment, including the `IA32_GS_BASE` MSR value.
    pub gs: VcpuSegment,
    /// The stack segment.
    pub ss: VcpuSegment,
    /// The task register and its cached segment descriptor.
    pub tr: VcpuSegment,
    /// The local descriptor-table register and its cached segment descriptor.
    pub ldt: VcpuSegment,
    /// The global descriptor-table register.
    pub gdt: VcpuDescTable,
    /// The interrupt descriptor-table register.
    pub idt: VcpuDescTable,
    /// The `CR0` control register.
    pub cr0: u64,
    /// The page-fault linear address.
    pub cr2: u64,
    /// The page-table root and control bits.
    pub cr3: u64,
    /// The `CR4` control register.
    pub cr4: u64,
    /// The extended feature enable register.
    pub efer: u64,
    /// The local APIC base address and control bits.
    pub apic_base: u64,
    /// The pending interrupt vectors, with one bit per vector.
    pub interrupt_bitmap: [u64; 4],
}

verus! {

impl VcpuSregs {
    pub open spec fn default_spec() -> Self {
        Self {
            cs: VcpuSegment::default_spec(),
            ds: VcpuSegment::default_spec(),
            es: VcpuSegment::default_spec(),
            fs: VcpuSegment::default_spec(),
            gs: VcpuSegment::default_spec(),
            ss: VcpuSegment::default_spec(),
            tr: VcpuSegment::default_spec(),
            ldt: VcpuSegment::default_spec(),
            gdt: VcpuDescTable::default_spec(),
            idt: VcpuDescTable::default_spec(),
            cr0: 0,
            cr2: 0,
            cr3: 0,
            cr4: 0,
            efer: 0,
            apic_base: 0,
            interrupt_bitmap: [0, 0, 0, 0],
        }
    }
}

} // verus!
/* Implement the derived zero default explicitly to give it a Verus specification.
 * Origin Rust: #[derive(Default)]
 */
#[verus_verify]
impl Default for VcpuSregs {
    #[verus_spec(returns Self::default_spec())]
    fn default() -> Self {
        Self {
            cs: VcpuSegment::default(),
            ds: VcpuSegment::default(),
            es: VcpuSegment::default(),
            fs: VcpuSegment::default(),
            gs: VcpuSegment::default(),
            ss: VcpuSegment::default(),
            tr: VcpuSegment::default(),
            ldt: VcpuSegment::default(),
            gdt: VcpuDescTable::default(),
            idt: VcpuDescTable::default(),
            cr0: 0,
            cr2: 0,
            cr3: 0,
            cr4: 0,
            efer: 0,
            apic_base: 0,
            interrupt_bitmap: [0, 0, 0, 0],
        }
    }
}

#[verus_verify]
impl VcpuSregs {
    /// Creates real-mode state with zero-based 64-KiB segments and paging disabled.
    #[verifier::when_used_as_spec(new_real_mode_spec)]
    #[verus_spec(returns Self::new_real_mode_spec())]
    pub fn new_real_mode() -> Self {
        const CR0_EXTENSION_TYPE: u64 = 1 << 4;
        const DATA_READ_WRITE_ACCESSED: u8 = 0x3;
        const CODE_EXEC_READ_ACCESSED: u8 = 0xb;
        const BUSY_TSS: u8 = 0xb;

        proof! {
            assert(1u64 << 4 == 16) by (bit_vector);
        }

        let data = VcpuSegment {
            limit: 0xffff,
            type_: DATA_READ_WRITE_ACCESSED,
            present: 1,
            s: 1,
            ..VcpuSegment::default()
        };

        Self {
            cs: VcpuSegment {
                type_: CODE_EXEC_READ_ACCESSED,
                ..data
            },
            ds: data,
            es: data,
            fs: data,
            gs: data,
            ss: data,
            tr: VcpuSegment {
                type_: BUSY_TSS,
                s: 0,
                ..data
            },
            ldt: VcpuSegment {
                unusable: 1,
                ..VcpuSegment::default()
            },
            cr0: CR0_EXTENSION_TYPE,
            ..Self::default()
        }
    }

    verus! {

pub open spec fn new_real_mode_spec() -> Self {
    let data = VcpuSegment {
        limit: 0xffff,
        type_: 3,
        present: 1,
        s: 1,
        ..VcpuSegment::default_spec()
    };
    Self {
        cs: VcpuSegment { type_: 0xb, ..data },
        ds: data,
        es: data,
        fs: data,
        gs: data,
        ss: data,
        tr: VcpuSegment { type_: 0xb, s: 0, ..data },
        ldt: VcpuSegment { unusable: 1, ..VcpuSegment::default_spec() },
        cr0: 0x10,
        ..Self::default_spec()
    }
}

} // verus!
}

/// Guest segment-register state.
///
/// Refer to: Intel SDM Vol. 3A, 3.4.5 "Segment Descriptors".
#[verus_verify]
#[repr(C)]
#[derive(Clone, Copy, Debug, /* Default, */ Eq, PartialEq)]
pub struct VcpuSegment {
    /// The segment base address.
    pub base: u64,
    /// The effective segment limit in bytes, with granularity already applied.
    pub limit: u32,
    /// The segment selector.
    pub selector: u16,
    /// The four-bit segment type.
    pub type_: u8,
    /// The segment-present bit.
    pub present: u8,
    /// The descriptor privilege level.
    pub dpl: u8,
    /// The default operation size or upper-bound bit.
    pub db: u8,
    /// The descriptor class bit: zero for system, one for code or data.
    pub s: u8,
    /// The 64-bit code-segment bit.
    pub l: u8,
    /// The granularity bit: zero for byte, one for 4-KiB granularity.
    pub g: u8,
    /// The descriptor bit available to software.
    pub avl: u8,
    /// The VMX unusable-segment bit.
    pub unusable: u8,
    /// The reserved padding byte.
    pub padding: u8,
}

verus! {

impl VcpuSegment {
    pub open spec fn default_spec() -> Self {
        Self {
            base: 0,
            limit: 0,
            selector: 0,
            type_: 0,
            present: 0,
            dpl: 0,
            db: 0,
            s: 0,
            l: 0,
            g: 0,
            avl: 0,
            unusable: 0,
            padding: 0,
        }
    }
}

} // verus!
/* Implement the derived zero default explicitly to give it a Verus specification.
 * Origin Rust: #[derive(Default)]
 */
#[verus_verify]
impl Default for VcpuSegment {
    #[verus_spec(returns Self::default_spec())]
    fn default() -> Self {
        Self {
            base: 0,
            limit: 0,
            selector: 0,
            type_: 0,
            present: 0,
            dpl: 0,
            db: 0,
            s: 0,
            l: 0,
            g: 0,
            avl: 0,
            unusable: 0,
            padding: 0,
        }
    }
}

/// Guest descriptor-table state.
#[verus_verify]
#[repr(C)]
#[derive(Clone, Copy, Debug, /* Default, */ Eq, PartialEq)]
pub struct VcpuDescTable {
    /// The linear base address of the descriptor table.
    pub base: u64,
    /// The table size in bytes minus one.
    pub limit: u16,
    /// The reserved padding words.
    pub padding: [u16; 3],
}

verus! {

impl VcpuDescTable {
    pub open spec fn default_spec() -> Self {
        Self { base: 0, limit: 0, padding: [0, 0, 0] }
    }
}

} // verus!
/* Implement the derived zero default explicitly to give it a Verus specification.
 * Origin Rust: #[derive(Default)]
 */
#[verus_verify]
impl Default for VcpuDescTable {
    #[verus_spec(returns Self::default_spec())]
    fn default() -> Self {
        Self {
            base: 0,
            limit: 0,
            padding: [0, 0, 0],
        }
    }
}

/// Guest MSR state that is not already stored in [`VcpuSregs`].
#[verus_verify]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct VcpuMsrs {
    /// The page attribute table.
    pub pat: u64,
    /// The kernel GS base exchanged by `SWAPGS`.
    pub kernel_gs_base: u64,
    /// The `SYSCALL` and `SYSRET` segment selectors.
    pub star: u64,
    /// The 64-bit `SYSCALL` entry point.
    pub lstar: u64,
    /// The flags cleared on `SYSCALL` entry.
    pub syscall_mask: u64,
    /// The accumulated TSC adjustment.
    pub tsc_adjust: u64,
    /// The auxiliary TSC value returned by `RDTSCP`.
    pub tsc_aux: u64,
    /// The `SYSENTER` code-segment selector.
    pub sysenter_cs: u64,
    /// The `SYSENTER` stack pointer.
    pub sysenter_esp: u64,
    /// The `SYSENTER` instruction pointer.
    pub sysenter_eip: u64,
    /// The miscellaneous processor feature controls.
    pub misc_enable: u64,
}

/// A guest external interrupt.
#[verus_verify]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GuestInterrupt {
    /// The interrupt vector, in the range 32 through 255.
    pub vector: u8,
}

/// An instant on the guest's TSC timeline.
#[verus_verify]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GuestTimerInstant {
    /// The timestamp-counter value.
    pub tsc: u64,
}
