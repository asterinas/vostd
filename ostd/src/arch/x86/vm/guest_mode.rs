// SPDX-License-Identifier: MPL-2.0
use vstd::{
    arithmetic::{
        div_mod::{lemma_div_is_ordered, lemma_div_is_ordered_by_denominator},
        power2::{lemma_pow2_strictly_increases, lemma2_to64, pow2},
    },
    bits::{lemma_u64_shl_is_mul, lemma_u64_shr_is_div},
    prelude::*,
};
use vstd_extra::external::x86::{control, guest, msr};

use crate::specs::arch::vmcs::{VmcsAccess, VmcsTrace};

/*use x86_64::{VirtAddr, instructions::tables::lgdt, structures::DescriptorTablePointer};

*/
use super::{
    /*GuestContext, GuestExitInfo,*/
    VcpuArchState, /*VmxExitReason, exit,*/
    vmx::{/*VmxGuard,*/ vmcs::CurrentVmcs},
};
use crate::{
    Error,
    arch::{
        self, /*
             cpu::context::GsBase,
             trap::{gdt, syscall},*/
    },
    /*irq::DisabledLocalIrqGuard,*/
    prelude::*,
    /*vm::{GuestModeHooks, GuestPhysMemSpace},*/
};

/*/// An execution object that keeps VMX operation enabled.
pub(crate) struct ArchGuestMode {
    vmx_guard: VmxGuard,
}

impl ArchGuestMode {
    /// Creates a guest execution object without entering a guest.
    pub(crate) fn new() -> Result<Self> {
        Ok(Self {
            vmx_guard: VmxGuard::acquire_vmx()?,
        })
    }

    /// Attempts one guest entry and returns an exit that needs higher-level handling.
    ///
    /// Returns `None` for an internally handled exit, with local IRQs enabled.
    ///
    /// # Panics
    ///
    /// Local IRQs must be enabled.
    pub(crate) fn execute_once<H: GuestModeHooks + ?Sized>(
        &self,
        context: &mut GuestContext,
        guest_mem: &GuestPhysMemSpace,
        hooks: &H,
    ) -> Result<Option<GuestExitInfo>> {
        let (arch, vmcs) = context.arch_and_vmcs();

        let mut irq_guard = None;
        let current_vmcs = vmcs.load(&self.vmx_guard, &mut irq_guard)?;
        hooks.pre_guest_run(arch, current_vmcs.irq_guard());
        let result = current_vmcs.run_guest(arch, guest_mem, &self.vmx_guard);
        hooks.post_guest_run(arch, current_vmcs.irq_guard());
        let exit = result?;

        // `ACK_INTERRUPT_ON_EXIT` is clear, so enabling IRQs delivers
        // pending host interrupts through the normal IRQ path.
        drop(current_vmcs);
        drop(irq_guard);

        match VmxExitReason::try_from(exit.exit_reason) {
            Ok(VmxExitReason::EXTERNAL_INTERRUPT | VmxExitReason::INTERRUPT_WINDOW) => Ok(None),
            _ => Ok(Some(exit)),
        }
    }
}

*/
#[verus_verify]
impl CurrentVmcs<'_> {
    /*/// Runs a guest and restores host state before returning, including on errors.
        fn run_guest(
            &self,
            arch: &mut VcpuArchState,
            guest_mem: &GuestPhysMemSpace,
            vmx_guard: &VmxGuard,
        ) -> Result<GuestExitInfo> {
            // SAFETY: The borrowed `guest_mem` ensures EPT isolation and frame lifetimes.
            unsafe { self.sync_controls(guest_mem.root_paddr(), arch.sregs.efer) }?;
            self.load_guest_context(arch, vmx_guard)?;
            let is_interrupt_armed = self.prepare_events(arch)?;
            self.sync_host()?;

            let kernel_gs_base_restorer = KernelGsBaseRestorer::new(self.irq_guard());
            // SAFETY: `syscall_msrs_restorer` is always dropped below.
            let syscall_msrs_restorer = unsafe { arch.load_run_state(self.irq_guard()) }?;

            // SAFETY:
            // 1. The controls and host state have been installed in this current VMCS.
            // 2. `self` and `guest_mem` keep the VMCS and EPT resources alive.
            unsafe { self.run(&mut arch.regs) }?;
            let exit = exit::exit_info(self)?;

            arch.save_run_state(self.irq_guard());

            drop(syscall_msrs_restorer);
            drop(kernel_gs_base_restorer);

            if is_interrupt_armed {
                arch.pending_interrupt = None;
            }
            self.save_guest_context(arch)?;
            Ok(exit)
        }

    */

    /// Prepares events and returns whether a new external interrupt is armed.
    #[verus_spec(ret =>
        with Tracked(trace): Tracked<&mut EventTrace>,
        ensures final(trace).valid(arch, ret),
    )]
    fn prepare_events(&self, arch: &VcpuArchState) -> Result<bool> {
        proof! {
            trace.timer = None;
            trace.vmcs.accesses = Seq::empty();
        }
        let timer_count = if let Some(deadline) = arch.timer_deadline {
            // SAFETY: `self` keeps VMX enabled, so `IA32_VMX_MISC` exists.
            /* Record both hardware samples without re-reading them in the proof.
             * Origin Rust: let rate = unsafe { msr::rdmsr(msr::IA32_VMX_MISC) } & 0x1f;
             * let cycles = deadline.tsc.saturating_sub(arch::read_tsc());
             */
            let misc = unsafe { msr::rdmsr(msr::IA32_VMX_MISC) };
            let rate = misc & 0x1f;
            let now = arch::read_tsc();
            let cycles = deadline.tsc.saturating_sub(now);
            proof! {
                trace.timer = Some((misc, now));
                assert(rate <= 31) by(bit_vector)
                    requires rate == misc & 0x1fu64;
                lemma2_to64();
                lemma_pow2_strictly_increases(rate as nat, 32);
                lemma_u64_shl_is_mul(1, rate);
                let tick = pow2(rate as nat) as int;
                let rounded = cycles + tick - 1;
                let sum = cycles.saturating_add(((1u64 << rate) - 1) as u64);
                lemma_u64_shr_is_div(sum, rate);
                if deadline.tsc <= now {
                    vstd::arithmetic::div_mod::lemma_basic_div(rounded, tick);
                }
                if rounded > u64::MAX {
                    lemma_div_is_ordered_by_denominator(u64::MAX as int, tick, 0x100000000);
                    lemma_div_is_ordered(u64::MAX as int, rounded, tick);
                }
            }
            u32::try_from(cycles.saturating_add((1 << rate) - 1) >> rate).unwrap_or(u32::MAX)
        } else {
            u32::MAX
        };
        // SAFETY: This only bounds guest execution.
        unsafe {
            #[verus_spec(with Tracked(&mut trace.vmcs))]
            self.write(guest::VMX_PREEMPTION_TIMER_VALUE, timer_count as usize)
        }?;

        let interrupt = if let Some(interrupt) = arch.pending_interrupt {
            if interrupt.vector < 32 {
                return Err(Error::InvalidArgs);
            }
            let rflags = #[verus_spec(with Tracked(&mut trace.vmcs))]
            self.read(guest::RFLAGS)?;
            let blocking = #[verus_spec(with Tracked(&mut trace.vmcs))]
            self.read(guest::INTERRUPTIBILITY_STATE)?;
            proof! { assert(1usize << 9 == 0x200usize) by(bit_vector); }
            if rflags & (1 << 9) == 0 || blocking & 3 != 0 {
                None
            } else {
                Some(interrupt)
            }
        } else {
            None
        };

        let mut primary = #[verus_spec(with Tracked(&mut trace.vmcs))]
        self.read(control::PRIMARY_PROCBASED_EXEC_CONTROLS)?;
        proof! {
            let controls = primary;
            assert(((controls | 4usize) & 4usize) != 0
                && ((controls & !4usize) & 4usize) == 0
                && ((controls | 4usize) & !4usize) == controls & !4usize
                && ((controls & !4usize) & !4usize) == controls & !4usize) by(bit_vector);
        }
        if arch.pending_interrupt.is_some() && interrupt.is_none() {
            primary |= control::PrimaryControls::INTERRUPT_WINDOW_EXITING.bits() as usize;
        } else {
            primary &= !(control::PrimaryControls::INTERRUPT_WINDOW_EXITING.bits() as usize);
        }
        // SAFETY: This only enables exits when the guest can accept an interrupt.
        unsafe {
            #[verus_spec(with Tracked(&mut trace.vmcs))]
            self.write(control::PRIMARY_PROCBASED_EXEC_CONTROLS, primary)
        }?;

        let vector = interrupt.map_or(
            0,
            #[verus_spec(encoded: usize => ensures encoded == 0x8000_0000int + interrupt.vector)]
            |interrupt| {
                proof! {
                    let v = interrupt.vector;
                    assert((1usize << 31) | (v as usize) == 0x8000_0000usize + (v as usize)) by(bit_vector);
                }
                (1 << 31) | usize::from(interrupt.vector)
            },
        );
        // SAFETY: This only provides details about the event to be injected into the guest.
        unsafe {
            #[verus_spec(with Tracked(&mut trace.vmcs))]
            self.write(control::VMENTRY_INTERRUPTION_INFO_FIELD, vector)
        }?;

        Ok(interrupt.is_some())
    }
}
/*

struct KernelGsBaseRestorer<'a> {
    kernel_gs_base: GsBase,
    irq_guard: &'a DisabledLocalIrqGuard,
}

impl<'a> KernelGsBaseRestorer<'a> {
    fn new(irq_guard: &'a DisabledLocalIrqGuard) -> Self {
        let mut kernel_gs_base = GsBase::default();
        kernel_gs_base.save(irq_guard);
        Self {
            kernel_gs_base,
            irq_guard,
        }
    }
}

impl<'a> Drop for KernelGsBaseRestorer<'a> {
    fn drop(&mut self) {
        self.kernel_gs_base.load(self.irq_guard);
    }
}

pub(super) struct SyscallMsrsRestorer<'a> {
    irq_guard: &'a DisabledLocalIrqGuard,
}

impl<'a> SyscallMsrsRestorer<'a> {
    pub(super) fn new(irq_guard: &'a DisabledLocalIrqGuard) -> Self {
        Self { irq_guard }
    }
}

impl<'a> Drop for SyscallMsrsRestorer<'a> {
    fn drop(&mut self) {
        // VM exits set GDTR limits to 0xffff, so reload the host GDTR.
        let gdtr = DescriptorTablePointer {
            limit: gdt::gdt_limit(),
            base: VirtAddr::new(gdt::gdt_base(self.irq_guard) as u64),
        };
        // SAFETY: The GDT is valid to load because it is the correct one for the current CPU.
        unsafe { lgdt(&gdtr) };

        syscall::configure_msrs(self.irq_guard);
    }
}
*/

verus! {

tracked struct EventTrace {
    ghost timer: Option<(u64, u64)>,
    vmcs: VmcsTrace,
}

impl EventTrace {
    spec fn valid(&self, arch: &VcpuArchState, ret: Result<bool>) -> bool {
        let ops = self.vmcs.accesses;
        &&& ops.len() > 0
        &&& ops[0] matches VmcsAccess::Write(field, count, status) && {
            &&& field == guest::VMX_PREEMPTION_TIMER_VALUE
            &&& match (arch.timer_deadline, self.timer) {
                (None, None) => count == u32::MAX,
                (Some(deadline), Some((misc, now))) => {
                    let tick = pow2((misc & 0x1f) as nat) as int;
                    let ticks = (deadline.tsc - now + tick - 1) / tick;
                    count == if deadline.tsc <= now {
                        0int
                    } else if ticks > u32::MAX {
                        u32::MAX as int
                    } else {
                        ticks
                    }
                },
                _ => false,
            }
            &&& match (status, arch.pending_interrupt) {
                (Err(e), _) => ops.len() == 1 && ret == Err(e),
                (Ok(()), None) => self.controls_valid(1, false, None, ret),
                (Ok(()), Some(irq)) if irq.vector < 32 => ops.len() == 1 && ret == Err(
                    Error::InvalidArgs,
                ),
                (Ok(()), Some(irq)) => self.interrupt_valid(irq.vector, ret),
            }
        }
    }

    spec fn interrupt_valid(&self, vector: u8, ret: Result<bool>) -> bool {
        let ops = self.vmcs.accesses;
        &&& ops.len() >= 2
        &&& match ops[1] {
            VmcsAccess::Read(f, Err(e)) => f == guest::RFLAGS && ops.len() == 2 && ret == Err(e),
            VmcsAccess::Read(f, Ok(flags)) => {
                &&& f == guest::RFLAGS
                &&& ops.len() >= 3
                &&& ops[2] matches VmcsAccess::Read(b, blocking) && {
                    &&& b == guest::INTERRUPTIBILITY_STATE
                    &&& match blocking {
                        Err(e) => ops.len() == 3 && ret == Err(e),
                        Ok(state) => {
                            let armed = flags & 0x200 != 0 && state & 3 == 0;
                            self.controls_valid(
                                3,
                                true,
                                if armed {
                                    Some(vector)
                                } else {
                                    None
                                },
                                ret,
                            )
                        },
                    }
                }
            },
            _ => false,
        }
    }

    spec fn controls_valid(
        &self,
        i: int,
        pending: bool,
        vector: Option<u8>,
        ret: Result<bool>,
    ) -> bool {
        let ops = self.vmcs.accesses;
        &&& 0 <= i < ops.len()
        &&& ops[i] matches VmcsAccess::Read(f, primary) && {
            &&& f == control::PRIMARY_PROCBASED_EXEC_CONTROLS
            &&& match primary {
                Err(e) => ops.len() == i + 1 && ret == Err(e),
                Ok(before) => {
                    &&& i + 1 < ops.len()
                    &&& ops[i + 1] matches VmcsAccess::Write(g, updated, status) && {
                        &&& g == f
                        &&& updated & !4usize == before & !4usize
                        &&& (updated & 4 != 0 <==> pending && vector is None)
                        &&& match status {
                            Err(e) => ops.len() == i + 2 && ret == Err(e),
                            Ok(()) => self.entry_valid(i + 2, vector, ret),
                        }
                    }
                },
            }
        }
    }

    spec fn entry_valid(&self, i: int, vector: Option<u8>, ret: Result<bool>) -> bool {
        let ops = self.vmcs.accesses;
        &&& 0 <= i && ops.len() == i + 1
        &&& ops[i] matches VmcsAccess::Write(field, info, result) && {
            &&& field == control::VMENTRY_INTERRUPTION_INFO_FIELD
            &&& info == match vector {
                None => 0int,
                Some(v) => 0x8000_0000int + v,
            }
            &&& ret == match result {
                Err(e) => Err(e),
                Ok(()) => Ok(vector is Some),
            }
        }
    }
}

} // verus!
