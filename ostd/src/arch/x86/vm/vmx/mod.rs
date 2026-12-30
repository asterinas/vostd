// SPDX-License-Identifier: MPL-2.0
//! Intel VMX platform lifecycle management.
use vstd::{
    prelude::*,
    resource::{Loc, frac_opt::Empty},
};
use vstd_extra::external::x86::{IA32_VMX_PROCBASED_CTLS2, vmx_primary};

use crate::cpu::CpuId;

use super::vmcs::{controls, lemma_fixed_control, lemma_secondary_msr, selected};

/*pub(super) mod context_switch;*/
mod instructions;
/*pub(super) mod invept;*/
pub(super) mod vmcs;

use x86::msr::{
    IA32_FEATURE_CONTROL, IA32_VMX_BASIC, IA32_VMX_CR0_FIXED0, IA32_VMX_CR0_FIXED1,
    IA32_VMX_CR4_FIXED0, IA32_VMX_CR4_FIXED1, rdmsr, wrmsr,
};
use x86_64::registers::control::{Cr0 /*, Cr4, Cr4Flags*/};

use super::vmcs::VMCS_CONTROLS;
use crate::{
    Error,
    arch::cpu::extension::{IsaExtensions, has_extensions},
    /*cpu::{CpuSet, all_cpus},
    cpu_local,*/
    irq::DisabledLocalIrqGuard,
    /*mm::{Frame, FrameAllocOptions, paddr_to_vaddr},*/
    prelude::*,
    /*sync::{LocalIrqDisabled, Mutex, SpinLock},
    task::atomic_mode,*/
};

#[verus_verify]
const FEATURE_CONTROL_LOCKED: u64 = 1;
#[verus_verify]
const FEATURE_CONTROL_VMX_OUTSIDE_SMX: u64 = 1 << 2;

#[verus_spec(
    with Tracked(access): Tracked<&mut Ghost<(Option<u64>, Option<u64>)>>,
    ensures
        final(access)@.1 == match final(access)@.0 {
            Some(old_value) if old_value & 1u64 == 0 => Some(5u64),
            _ => None,
        },
)]
pub(super) fn init_feature_control() {
    if !has_extensions(IsaExtensions::VMX) {
        proof! { *access = Ghost((None, None)); }
        return;
    }

    let feature_control = unsafe { rdmsr(IA32_FEATURE_CONTROL) };
    proof! { *access = Ghost((Some(feature_control), None)); }
    if feature_control & FEATURE_CONTROL_LOCKED == 0 {
        unsafe {
            wrmsr(
                IA32_FEATURE_CONTROL,
                FEATURE_CONTROL_LOCKED | FEATURE_CONTROL_VMX_OUTSIDE_SMX,
            );
        }
        proof! {
            assert(1u64 | (1u64 << 2) == 5u64) by (bit_vector);
            *access = Ghost((Some(feature_control), Some(FEATURE_CONTROL_LOCKED | FEATURE_CONTROL_VMX_OUTSIDE_SMX)));
        }
    }
}

/*struct VmxonRegionMeta;
crate::impl_frame_meta_for!(VmxonRegionMeta);

struct VmxCpuState {
    is_enabled: bool,
    region: Option<Frame<VmxonRegionMeta>>,
    last_error: Option<Error>,
}

impl VmxCpuState {
    const fn new() -> Self {
        Self {
            is_enabled: false,
            region: None,
            last_error: None,
        }
    }
}

cpu_local! {
    static VMX_CPU_STATE: SpinLock<VmxCpuState, LocalIrqDisabled> =
        SpinLock::new(VmxCpuState::new());
}

struct VmxGuardState {
    active_guards: usize,
    is_poisoned: bool,
}

impl VmxGuardState {
    const fn new() -> Self {
        Self {
            active_guards: 0,
            is_poisoned: false,
        }
    }
}

static VMX_GUARD_STATE: Mutex<VmxGuardState> = Mutex::new(VmxGuardState::new());*/

/// A guard that keeps VMX operation enabled.
#[must_use]
#[verus_verify]
pub(super) struct VmxGuard {
    _private: (),
}

/*impl VmxGuard {
    /// Acquires a lease on the VMX platform lifecycle.
    ///
    /// # Panics
    ///
    /// Panics if this method or [`Drop::drop`] is called in
    /// [atomic mode](crate::task::atomic_mode).
    pub(super) fn acquire_vmx() -> Result<VmxGuard> {
        atomic_mode::might_sleep();

        let mut state = VMX_GUARD_STATE.lock();
        state.acquire_vmx()?;

        Ok(VmxGuard { _private: () })
    }
}

impl Drop for VmxGuard {
    fn drop(&mut self) {
        atomic_mode::might_sleep();

        let mut state = VMX_GUARD_STATE.lock();
        state.drop_vmx();
    }
}

impl VmxGuardState {
    fn acquire_vmx(&mut self) -> Result<()> {
        if self.is_poisoned {
            return Err(Error::InvalidArgs);
        }
        if self.active_guards == usize::MAX {
            return Err(Error::Overflow);
        }
        if self.active_guards != 0 {
            self.active_guards += 1;
            return Ok(());
        }

        VmxCpuState::prepare_vmxon_regions()?;
        if let Err(err) = self.run_on_all_cpus(VmxCpuState::enable_vmx) {
            // SAFETY: No `VmxGuard`s have been issued.
            let is_rollback_completed = self
                .run_on_all_cpus(|| unsafe { VmxCpuState::disable_vmx() })
                .is_ok();
            VmxCpuState::cleanup_prepared_regions();
            if !is_rollback_completed {
                self.is_poisoned = true;
            }
            return Err(err);
        }

        self.active_guards += 1;

        Ok(())
    }

    fn drop_vmx(&mut self) {
        self.active_guards -= 1;
        if self.active_guards != 0 {
            return;
        }

        // SAFETY: No `VmxGuard`s remain.
        if self
            .run_on_all_cpus(|| unsafe { VmxCpuState::disable_vmx() })
            .is_err()
        {
            self.is_poisoned = true;
        }
        VmxCpuState::cleanup_prepared_regions();
    }

    fn run_on_all_cpus(&mut self, handler: fn()) -> Result<()> {
        let targets = CpuSet::new_full();
        crate::smp::inter_processor_call(&targets, handler).wait();
        for cpu in targets.iter() {
            if let Some(error) = VMX_CPU_STATE.get_on_cpu(cpu).lock().last_error {
                return Err(error);
            }
        }
        Ok(())
    }
}

impl VmxCpuState {
    /// Enables VMX on the current CPU.
    fn enable_vmx() {
        let irq_guard = crate::irq::disable_local();
        let cpu_state = VMX_CPU_STATE.get_with(&irq_guard);
        let mut cpu_state = cpu_state.lock();

        if cpu_state.is_enabled {
            cpu_state.last_error = None;
            return;
        }

        let region_paddr = cpu_state
            .region
            .as_ref()
            .expect("VMX region should be prepared")
            .paddr();

        let cr4 = Cr4::read_raw();
        debug_assert!(cr4 & Cr4Flags::VIRTUAL_MACHINE_EXTENSIONS.bits() == 0);
        let vmx_cr4 = cr4 | Cr4Flags::VIRTUAL_MACHINE_EXTENSIONS.bits();
        let revision_id = match read_and_validate_capability(vmx_cr4, &irq_guard) {
            Ok(revision_id) => revision_id,
            Err(err) => {
                cpu_state.last_error = Some(err);
                return;
            }
        };
        // SAFETY: `read_and_validate_capability` checked VMX support.
        if let Err(err) = unsafe { invept::check_ept_support(&irq_guard) } {
            cpu_state.last_error = Some(err);
            return;
        }

        // SAFETY: `vmx_cr4` preserves the current `CR4` value, adds only
        // `CR4.VMXE`, and was validated by `read_and_validate_capability` above.
        unsafe { Cr4::write_raw(vmx_cr4) };

        // SAFETY:
        // 1. `prepare_vmxon_regions` allocated a page-aligned frame, which is a
        //    valid VMXON region.
        // 2. `cpu_state.is_enabled` is false, so the VMXON region is not enabled.
        unsafe { initialize_vmxon_region(region_paddr, revision_id) };

        // SAFETY:
        // 1. `cpu_state.is_enabled` is false, so this CPU is outside VMX operation.
        // 2. `read_and_validate_capability` checked VMX support above.
        // 3. `read_and_validate_capability` validated the CR0/CR4 fixed bits, and
        //    the write above set `CR4.VMXE` while preserving all other CR4 bits.
        // 4. `read_and_validate_capability` checked that VMX outside SMX is allowed.
        // 5. The frame allocated by `prepare_vmxon_regions` is page-aligned and
        //    was initialized above. `cpu_state.region` retains exclusive ownership;
        //    the lifecycle does not access its contents while VMX is enabled,
        //    and `cleanup_prepared_regions` retains it if `VMXOFF` fails.
        if let Err(error) = unsafe { instructions::vmxon(region_paddr, &irq_guard) } {
            // SAFETY: A failed `VMXON` leaves this CPU outside VMX operation.
            unsafe { clear_vmx_enable(&irq_guard) };
            cpu_state.last_error = Some(error);
            return;
        }

        cpu_state.is_enabled = true;
        cpu_state.last_error = None;
    }

    /// Disables VMX on the current CPU.
    ///
    /// # Safety
    ///
    /// No VMX users may remain, and new users must be excluded throughout the call.
    unsafe fn disable_vmx() {
        let irq_guard = crate::irq::disable_local();
        let cpu_state = VMX_CPU_STATE.get_with(&irq_guard);
        let mut cpu_state = cpu_state.lock();

        if !cpu_state.is_enabled {
            cpu_state.last_error = None;
            return;
        }

        // A local shutdown can run before queued IPI callbacks on this CPU.
        // Drain EPT invalidations while VMX is still enabled; later callbacks
        // will find no pending work.
        invept::flush_pending();

        // SAFETY:
        // 1. `cpu_state.is_enabled` means this CPU is in VMX operation.
        // 2. The caller excludes concurrent VMX users.
        if let Err(err) = unsafe { vmcs::LocalVmcsState::deactivate_all(&irq_guard) } {
            cpu_state.last_error = Some(err);
            return;
        }

        // SAFETY:
        // 1. `cpu_state.is_enabled` means this CPU is in VMX operation.
        // 2. `deactivate_all` cleared every active VMCS above.
        if let Err(err) = unsafe { instructions::vmxoff(&irq_guard) } {
            cpu_state.last_error = Some(err);
            return;
        }

        // SAFETY: A successful `VMXOFF` leaves this CPU outside VMX operation.
        unsafe { clear_vmx_enable(&irq_guard) };

        cpu_state.is_enabled = false;
        cpu_state.last_error = None;
    }

    fn prepare_vmxon_regions() -> Result<()> {
        for cpu in all_cpus() {
            let region = match FrameAllocOptions::new().alloc_frame_with(VmxonRegionMeta) {
                Ok(region) => region,
                Err(error) => {
                    Self::cleanup_prepared_regions();
                    return Err(error);
                }
            };

            let mut state = VMX_CPU_STATE.get_on_cpu(cpu).lock();
            state.set_region(region);
        }

        Ok(())
    }

    fn cleanup_prepared_regions() {
        for cpu in all_cpus() {
            let region = {
                let mut state = VMX_CPU_STATE.get_on_cpu(cpu).lock();
                state.take_region()
            };
            drop(region);
        }
    }

    fn set_region(&mut self, region: Frame<VmxonRegionMeta>) {
        if self.is_enabled {
            return;
        }
        self.region = Some(region);
    }

    fn take_region(&mut self) -> Option<Frame<VmxonRegionMeta>> {
        if self.is_enabled {
            return None;
        }
        self.region.take()
    }
}*/

verus! {

/// One CPU's read-only capability MSRs for one VMX enablement. Retire the
/// token when disabling VMX or changing the CPU's capability configuration.
pub(super) tracked struct VmxCapabilities {
    tracked epoch: Empty<()>,
    ghost cpu: CpuId,
}

uninterp spec fn capability_value(epoch: Loc, cpu: CpuId, msr: u32) -> u64;

impl VmxCapabilities {
    pub(super) closed spec fn value(self, msr: u32) -> u64 {
        capability_value(self.epoch.id(), self.cpu, msr)
    }

    pub(super) open spec fn basic(self) -> u64 {
        self.value(IA32_VMX_BASIC)
    }

    pub(super) open spec fn control(self, i: int) -> u64 {
        self.value(controls()[i].capability_msr(self.basic()))
    }

    pub(super) open spec fn validated(self) -> bool {
        forall|i: int|
            0 <= i < 5 ==> {
                let cap = #[trigger] self.control(i);
                controls()[i].supported_by(cap) && controls()[i].fixed_valid(cap)
            }
    }
}

} // verus!
/// Reads a stable VMX capability for this CPU and enablement.
///
/// # Safety
/// The caller must be pinned to the token's CPU for this read and ensure
/// that the selected VMX capability MSR exists in this enablement.
/* Generic rdmsr has no CPU or lifetime parameter for stable capability reads.
 * Origin Rust: <none; new executable code>
 */
#[inline(always)]
#[verus_verify(external_body)]
#[verus_spec(
    with Tracked(caps): Tracked<&VmxCapabilities>,
    requires
        msr == IA32_VMX_BASIC || exists|i: int| 0 <= i < 5 &&
            msr == #[trigger] controls()[i].capability_msr(caps.basic()),
    returns caps.value(msr),
)]
pub(super) unsafe fn read_capability_msr(msr: u32) -> u64 {
    // SAFETY: The caller guarantees support for this MSR on the pinned CPU.
    unsafe { rdmsr(msr) }
}

verus! {

ghost struct CapabilityReads {
    feature_control: u64,
    basic: u64,
    cr0: Option<u64>,
    cr0_fixed0: u64,
    cr0_fixed1: u64,
    cr4_fixed0: u64,
    cr4_fixed1: u64,
    capabilities: Seq<(u32, u64)>,
}

impl CapabilityReads {
    spec fn host_valid(self, cr4: u64) -> bool {
        &&& self.feature_control & FEATURE_CONTROL_VMX_OUTSIDE_SMX != 0
        &&& self.cr0 matches Some(cr0) && control_register_is_valid_spec(
            cr0,
            self.cr0_fixed0,
            self.cr0_fixed1,
        )
        &&& control_register_is_valid_spec(cr4, self.cr4_fixed0, self.cr4_fixed1)
        &&& (self.basic >> 50) & 0xf == 6
    }

    spec fn checked(self, n: int) -> bool {
        forall|i: int|
            0 <= i < n ==> controls()[i].supported_by((#[trigger] self.capabilities[i]).1)
    }

    spec fn ordered(self) -> bool {
        &&& selected(self.basic, self.capabilities)
        &&& forall|i: int|
            0 <= i < self.capabilities.len() && (#[trigger] self.capabilities[i]).0
                == IA32_VMX_PROCBASED_CTLS2 ==> i == 2 && (self.capabilities[1].1 >> 32) as u32
                & vmx_primary::SECONDARY_CONTROLS != 0
    }

    spec fn outcome(self, cr4: u64, result: Result<u32>) -> bool {
        let n = self.capabilities.len();
        if self.feature_control & FEATURE_CONTROL_VMX_OUTSIDE_SMX == 0 {
            self.cr0 is None && n == 0 && result == Err(Error::AccessDenied)
        } else if !self.host_valid(cr4) {
            self.cr0 is Some && n == 0 && result == Err(Error::NotEnoughResources)
        } else if n == 5 && self.checked(5) {
            result == Ok(self.basic as u32 & 0x7fff_ffff)
        } else {
            &&& 1 <= n <= 5
            &&& self.checked(n - 1)
            &&& !controls()[n - 1].supported_by(self.capabilities.last().1)
            &&& result == Err(Error::NotEnoughResources)
        }
    }
}

} // verus!
#[verus_spec(result =>
    with
        Ghost(cpu): Ghost<CpuId>,
        Tracked(reads): Tracked<&mut Ghost<Option<CapabilityReads>>>,
        -> validated: Tracked<Option<VmxCapabilities>>,
    ensures
        validated@ is Some <==> result is Ok,
        validated@ matches Some(caps) ==> {
            &&& caps.cpu == cpu
            &&& caps.validated()
            &&& final(reads)@ matches Some(r) && {
                &&& r.basic == caps.basic()
                &&& r.capabilities.len() == 5
                &&& forall|i: int| 0 <= i < 5 ==> (#[trigger] r.capabilities[i]).1 == caps.control(i)
            }
        },
        match final(reads)@ {
            None => result == Err(Error::NotEnoughResources),
            Some(r) => {
                &&& r.ordered()
                &&& r.outcome(vmx_cr4, result)
                &&& result is Ok ==> forall|i: int| 0 <= i < 5 ==>
                    controls()[i].fixed_valid((#[trigger] r.capabilities[i]).1)
            },
        },
)]
fn read_and_validate_capability(vmx_cr4: u64, _irq_guard: &DisabledLocalIrqGuard) -> Result<u32> {
    if !has_extensions(IsaExtensions::VMX) {
        proof! { *reads = Ghost(None); }
        return #[verus_spec(with |= Tracked(None))]
        Err(Error::NotEnoughResources);
    }

    proof_decl! { let tracked caps = VmxCapabilities { epoch: Empty::new(), cpu }; }
    // SAFETY: A CPU that enumerates VMX provides the architectural VMX MSRs read below.
    let (feature_control, vmx_basic, cr0_fixed0, cr0_fixed1, cr4_fixed0, cr4_fixed1) = unsafe {
        (
            rdmsr(IA32_FEATURE_CONTROL),
            /* Bind the read to this CPU's VMX capability token.
             * Origin Rust: rdmsr(IA32_VMX_BASIC),
             */
            #[verus_spec(with Tracked(&caps))]
            read_capability_msr(IA32_VMX_BASIC),
            rdmsr(IA32_VMX_CR0_FIXED0),
            rdmsr(IA32_VMX_CR0_FIXED1),
            rdmsr(IA32_VMX_CR4_FIXED0),
            rdmsr(IA32_VMX_CR4_FIXED1),
        )
    };

    proof_decl! {
        let ghost mut observed = CapabilityReads {
            feature_control,
            basic: vmx_basic,
            cr0: None,
            cr0_fixed0,
            cr0_fixed1,
            cr4_fixed0,
            cr4_fixed1,
            capabilities: Seq::empty(),
        };
    }
    if feature_control & FEATURE_CONTROL_VMX_OUTSIDE_SMX == 0 {
        proof! { *reads = Ghost(Some(observed)); }
        return #[verus_spec(with |= Tracked(None))]
        Err(Error::AccessDenied);
    }

    proof_decl! { let ghost mut cr0: u64; }
    if !#[verus_spec(with => Ghost(cr0))]
    control_register_is_valid(Cr0::read_raw(), cr0_fixed0, cr0_fixed1)
        || !#[verus_spec(with => _)]
        control_register_is_valid(vmx_cr4, cr4_fixed0, cr4_fixed1)
    {
        proof! {
            observed.cr0 = Some(cr0);
            *reads = Ghost(Some(observed));
        }
        return #[verus_spec(with |= Tracked(None))]
        Err(Error::NotEnoughResources);
    }
    proof! {
        observed.cr0 = Some(cr0);
        *reads = Ghost(Some(observed));
    }

    // OSTD's linear mapping uses write-back memory. See Intel SDM,
    // Vol. 3D, Appendix A.1, for the VMCS memory-type requirement.
    const VMCS_MEMORY_TYPE_WB: u64 = 6;
    if (vmx_basic >> 50) & 0xf != VMCS_MEMORY_TYPE_WB {
        return #[verus_spec(with |= Tracked(None))]
        Err(Error::NotEnoughResources);
    }

    #[verus_spec(rows =>
        invariant
            rows.seq().unref() == controls()@,
            observed.host_valid(vmx_cr4),
            observed.basic == vmx_basic,
            vmx_basic == caps.basic(),
            forall|i: int| 0 <= i < observed.capabilities.len() ==> (#[trigger] observed.capabilities[i]).1 == caps.control(i),
            observed.capabilities.len() == rows.index(),
            observed.checked(rows.index()),
            observed.ordered(),
            reads@ == Some(observed),
    )]
    for control in &VMCS_CONTROLS {
        proof! { lemma_secondary_msr(vmx_basic, observed.capabilities); }
        // SAFETY: VMX is supported, and `vmx_basic` selects supported true-control MSRs.
        // Primary controls precede secondary controls in `VMCS_CONTROLS`, so secondary-control
        // support is checked before reading its MSR.
        /* Bind the selected control MSR to the same capability token.
         * Origin Rust: let capability = unsafe { rdmsr(control.capability_msr(vmx_basic)) };
         */
        let capability = unsafe {
            #[verus_spec(with Tracked(&caps))]
            read_capability_msr(control.capability_msr(vmx_basic))
        };
        proof! {
            observed.capabilities = observed.capabilities.push((control.capability_msr(vmx_basic), capability));
            *reads = Ghost(Some(observed));
        }
        let can_set = control.required_bits | control.runtime_bits;
        let can_clear = control.forbidden_bits | control.runtime_bits;
        // Intel SDM, Vol. 3D, Appendix A: low bits require 1, high bits allow 1.
        if (capability >> 32) as u32 & can_set != can_set || capability as u32 & can_clear != 0 {
            proof! {
                assert(!control.supported_by(capability));
            }
            return #[verus_spec(with |= Tracked(None))]
            Err(Error::NotEnoughResources);
        }
    }

    proof! {
        assert forall|i: int| 0 <= i < 5 implies
            controls()[i].supported_by(#[trigger] caps.control(i)) && controls()[i].fixed_valid(caps.control(i)) by {
            assert(observed.capabilities[i].1 == caps.control(i));
            lemma_fixed_control(i, caps.control(i));
        }
    }
    proof_with!(|= Tracked(Some(caps)));
    Ok(vmx_basic as u32 & 0x7fff_ffff)
}

#[verus_spec(
    with -> checked: Ghost<u64>,
    returns
        (control_register_is_valid_spec(value, fixed0, fixed1), Ghost(value)),
)]
fn control_register_is_valid(value: u64, fixed0: u64, fixed1: u64) -> bool {
    proof_with! { |= Ghost(value) }
    value & fixed0 == fixed0 && value & !fixed1 == 0
}

verus! {

pub(super) open spec fn control_register_is_valid_spec(
    value: u64,
    fixed0: u64,
    fixed1: u64,
) -> bool {
    value & fixed0 == fixed0 && value & !fixed1 == 0
}

} // verus!
/*/// Initializes the VMXON region with the given revision ID.
///
/// # Safety
///
/// 1. `region_paddr` points to a valid, page-aligned VMXON region.
/// 2. The VMXON region is not enabled and is exclusively owned by the caller.
unsafe fn initialize_vmxon_region(region_paddr: usize, revision_id: u32) {
    let region_ptr = paddr_to_vaddr(region_paddr) as *mut u32;

    // SAFETY: The caller ensures safety.
    unsafe { region_ptr.write(revision_id) };
}

/// Clears `CR4.VMXE` without changing any other `CR4` bits.
///
/// # Safety
///
/// The current CPU must be outside VMX operation.
unsafe fn clear_vmx_enable(_irq_guard: &DisabledLocalIrqGuard) {
    let cr4 = Cr4::read_raw();
    // SAFETY: The caller ensures safety.
    unsafe { Cr4::write_raw(cr4 & !Cr4Flags::VIRTUAL_MACHINE_EXTENSIONS.bits()) };
}

#[cfg(ktest)]
mod test {
    use super::*;

    #[ktest]
    fn multiple_vmx_guards_lifecycle() {
        // Passes if VMX is not supported.
        if !has_extensions(IsaExtensions::VMX) {
            crate::early_print!(" [skipped: VMX unavailable]");
            return;
        }

        let guard1 = VmxGuard::acquire_vmx().expect("Failed to acquire VMX guard");
        // SAFETY: `guard1` makes sure every CPU is in VMX operation.
        assert_eq!(
            unsafe { instructions::vmptrst(&crate::irq::disable_local()) },
            u64::MAX
        );

        let guard2 = VmxGuard::acquire_vmx().expect("Failed to acquire VMX guard");
        // SAFETY: `guard2` makes sure every CPU is in VMX operation.
        assert_eq!(
            unsafe { instructions::vmptrst(&crate::irq::disable_local()) },
            u64::MAX
        );

        drop(guard1);
        // SAFETY: Dropping `guard1` leaves `guard2` alive, so the final-release
        // shutdown has not run. Every CPU remains in VMX operation.
        assert_eq!(
            unsafe { instructions::vmptrst(&crate::irq::disable_local()) },
            u64::MAX
        );

        drop(guard2);
        let irq_guard = crate::irq::disable_local();
        let state = VMX_CPU_STATE.get_with(&irq_guard);
        assert!(!state.lock().is_enabled);
        let cr4 = Cr4::read_raw();
        assert_eq!(cr4 & Cr4Flags::VIRTUAL_MACHINE_EXTENSIONS.bits(), 0);
    }
}*/
