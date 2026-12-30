// SPDX-License-Identifier: MPL-2.0
//! VMCS execution controls and host/guest state synchronization.
use vstd::prelude::*;
use vstd_extra::{
    SpecAccessors,
    external::x86::{
        self as vmx_spec, CR0_PE, CR0_PG, axiom_cr0_flags_bitor_req,
        efer::LONG_MODE_ACTIVE,
        vmx_entry::{self, IA32E_MODE_GUEST},
        vmx_exit, vmx_pin, vmx_primary, vmx_secondary,
    },
};

use super::vmx::{
    VmxCapabilities, control_register_is_valid_spec,
    vmcs::{VmcsAccess, VmcsEvent, committed, lemma_commit_event},
};

use ::x86::{
    msr,
    /*segmentation,*/
    vmx::vmcs::{
        control::{
            self, EntryControls, ExitControls, PinbasedControls, PrimaryControls, SecondaryControls,
        },
        /*guest, host,*/
    },
};
use x86_64::registers::{
    control::{/*Cr0,*/ Cr0Flags /*, Cr4, Cr4Flags*/},
    model_specific::EferFlags,
};

use super::{
    /*context::VcpuArchState,*/
    types::VcpuSegment,
    vmx::{VmxGuard, /*context_switch,*/ vmcs::CurrentVmcs},
    /*x86,*/
};
use crate::{Error, /*arch::trap::{gdt, idt},*/ irq::DisabledLocalIrqGuard, prelude::*};

/// A VMCS control field and its capability requirements.
#[verus_verify]
#[derive(SpecAccessors)]
pub(super) struct VmcsControl {
    /* Verus requires all fields to be visible to vmx for direct access to the control masks.
     * Origin Rust: field: u32,
     * #[spec_accessor(pub(super))]
     * msr: u32,
     * #[spec_accessor(pub(super))]
     * msr_with_true_controls: u32,
     */
    #[spec_accessor(pub(super))]
    pub(super) field: u32,
    #[spec_accessor(pub(super))]
    pub(super) msr: u32,
    #[spec_accessor(pub(super))]
    pub(super) msr_with_true_controls: u32,
    pub(super) required_bits: u32,
    pub(super) forbidden_bits: u32,
    #[spec_accessor(pub(super))]
    pub(super) runtime_bits: u32,
}

#[verus_verify]
impl VmcsControl {
    /// Selects the capability MSR using the current CPU's `IA32_VMX_BASIC` value.
    #[verifier::when_used_as_spec(capability_msr_spec)]
    #[verus_spec(returns self.capability_msr_spec(vmx_basic))]
    pub(super) fn capability_msr(&self, vmx_basic: u64) -> u32 {
        if vmx_basic & (1 << 55) != 0 {
            self.msr_with_true_controls
        } else {
            self.msr
        }
    }

    verus! {

pub(super) open spec fn supported_by(&self, capability: u64) -> bool {
    supported(self.required_bits, self.forbidden_bits, self.runtime_bits, capability)
}

spec fn disjoint(&self) -> bool {
    &&& self.required_bits & (self.forbidden_bits | self.runtime_bits) == 0
    &&& (self.required_bits | self.forbidden_bits) & self.runtime_bits == 0
}

pub(super) open spec fn valid(&self, cap: u64, value: u32) -> bool {
    valid_control(self.required_bits, self.forbidden_bits, cap, value)
}

pub(super) open spec fn fixed(&self, cap: u64) -> u32 {
    (self.required_bits | cap as u32) & (cap >> 32) as u32
}

pub(super) open spec fn fixed_valid(&self, cap: u64) -> bool {
    let value = self.fixed(cap);
    self.valid(cap, value) && value & self.runtime_bits_spec() == 0
}

pub(super) open spec fn capability_msr_spec(&self, vmx_basic: u64) -> u32 {
    if vmx_basic & (1u64 << 55) != 0 {
        self.msr_with_true_controls_spec()
    } else {
        self.msr_spec()
    }
}

} // verus!
}

#[verus_spec(ensures VMCS_CONTROLS == controls())]
pub(super) const VMCS_CONTROLS: [VmcsControl; 5] = [
    VmcsControl {
        field: control::PINBASED_EXEC_CONTROLS,
        msr: msr::IA32_VMX_PINBASED_CTLS,
        msr_with_true_controls: msr::IA32_VMX_TRUE_PINBASED_CTLS,
        required_bits: PinbasedControls::EXTERNAL_INTERRUPT_EXITING.bits()
            | PinbasedControls::NMI_EXITING.bits()
            | PinbasedControls::VMX_PREEMPTION_TIMER.bits(),
        forbidden_bits: 0,
        runtime_bits: 0,
    },
    VmcsControl {
        field: control::PRIMARY_PROCBASED_EXEC_CONTROLS,
        msr: msr::IA32_VMX_PROCBASED_CTLS,
        msr_with_true_controls: msr::IA32_VMX_TRUE_PROCBASED_CTLS,
        required_bits: PrimaryControls::HLT_EXITING.bits()
            | PrimaryControls::CR8_LOAD_EXITING.bits()
            | PrimaryControls::CR8_STORE_EXITING.bits()
            | PrimaryControls::MOV_DR_EXITING.bits()
            | PrimaryControls::UNCOND_IO_EXITING.bits()
            | PrimaryControls::SECONDARY_CONTROLS.bits(),
        forbidden_bits: PrimaryControls::CR3_LOAD_EXITING.bits()
            | PrimaryControls::CR3_STORE_EXITING.bits(),
        runtime_bits: 0,
    },
    VmcsControl {
        field: control::SECONDARY_PROCBASED_EXEC_CONTROLS,
        msr: msr::IA32_VMX_PROCBASED_CTLS2,
        msr_with_true_controls: msr::IA32_VMX_PROCBASED_CTLS2,
        required_bits: SecondaryControls::ENABLE_EPT.bits()
            | SecondaryControls::UNRESTRICTED_GUEST.bits(),
        forbidden_bits: 0,
        runtime_bits: 0,
    },
    VmcsControl {
        field: control::VMEXIT_CONTROLS,
        msr: msr::IA32_VMX_EXIT_CTLS,
        msr_with_true_controls: msr::IA32_VMX_TRUE_EXIT_CTLS,
        required_bits: ExitControls::HOST_ADDRESS_SPACE_SIZE.bits()
            | ExitControls::SAVE_IA32_PAT.bits()
            | ExitControls::LOAD_IA32_PAT.bits()
            | ExitControls::SAVE_IA32_EFER.bits()
            | ExitControls::LOAD_IA32_EFER.bits(),
        forbidden_bits: 0,
        runtime_bits: 0,
    },
    VmcsControl {
        field: control::VMENTRY_CONTROLS,
        msr: msr::IA32_VMX_ENTRY_CTLS,
        msr_with_true_controls: msr::IA32_VMX_TRUE_ENTRY_CTLS,
        required_bits: EntryControls::LOAD_IA32_PAT.bits() | EntryControls::LOAD_IA32_EFER.bits(),
        forbidden_bits: 0,
        runtime_bits: EntryControls::IA32E_MODE_GUEST.bits(),
    },
];

verus! {

pub(super) open spec fn supported(required: u32, forbidden: u32, runtime: u32, cap: u64) -> bool {
    let set = required | runtime;
    let clear = forbidden | runtime;
    (cap >> 32) as u32 & set == set && cap as u32 & clear == 0
}

pub(super) open spec fn valid_control(required: u32, forbidden: u32, cap: u64, value: u32) -> bool {
    let must = cap as u32;
    let allowed = (cap >> 32) as u32;
    &&& value & required == required
    &&& value & forbidden == 0
    &&& value & !allowed == 0
    &&& must & !allowed == 0 ==> value & must == must
}

pub(super) open spec fn selected(basic: u64, caps: Seq<(u32, u64)>) -> bool {
    &&& caps.len() <= 5
    &&& forall|i: int|
        0 <= i < caps.len() ==> (#[trigger] caps[i]).0 == controls()[i].capability_msr(basic)
}

pub(super) proof fn lemma_secondary_msr(basic: u64, caps: Seq<(u32, u64)>)
    requires
        caps.len() < 5,
        forall|i: int| 0 <= i < caps.len() ==> controls()[i].supported_by((#[trigger] caps[i]).1),
    ensures
        controls()[caps.len() as int].capability_msr(basic) == vmx_spec::IA32_VMX_PROCBASED_CTLS2
            ==> caps.len() == 2 && (caps[1].1 >> 32) as u32 & vmx_primary::SECONDARY_CONTROLS != 0,
{
    if caps.len() == 2 {
        let cap = caps[1].1;

        let primary = controls()[1];
        assert(controls()[1].required_bits & vmx_primary::SECONDARY_CONTROLS != 0) by (compute);
        let required = primary.required_bits;
        let forbidden = primary.forbidden_bits;
        let runtime = primary.runtime_bits;
        assert(supported(required, forbidden, runtime, cap) && required
            & vmx_primary::SECONDARY_CONTROLS != 0 ==> (cap >> 32) as u32
            & vmx_primary::SECONDARY_CONTROLS != 0) by (bit_vector);
    }
}

spec fn row(
    field: u32,
    msr: u32,
    msr_with_true_controls: u32,
    required_bits: u32,
    forbidden_bits: u32,
    runtime_bits: u32,
) -> VmcsControl {
    VmcsControl { field, msr, msr_with_true_controls, required_bits, forbidden_bits, runtime_bits }
}

pub(super) closed spec fn controls() -> [VmcsControl; 5] {
    [
        row(
            control::PINBASED_EXEC_CONTROLS,
            msr::IA32_VMX_PINBASED_CTLS,
            msr::IA32_VMX_TRUE_PINBASED_CTLS,
            vmx_pin::EXTERNAL_INTERRUPT_EXITING | vmx_pin::NMI_EXITING
                | vmx_pin::VMX_PREEMPTION_TIMER,
            0,
            0,
        ),
        row(
            control::PRIMARY_PROCBASED_EXEC_CONTROLS,
            msr::IA32_VMX_PROCBASED_CTLS,
            msr::IA32_VMX_TRUE_PROCBASED_CTLS,
            vmx_primary::HLT_EXITING | vmx_primary::CR8_LOAD_EXITING
                | vmx_primary::CR8_STORE_EXITING | vmx_primary::MOV_DR_EXITING
                | vmx_primary::UNCOND_IO_EXITING | vmx_primary::SECONDARY_CONTROLS,
            vmx_primary::CR3_LOAD_EXITING | vmx_primary::CR3_STORE_EXITING,
            0,
        ),
        row(
            control::SECONDARY_PROCBASED_EXEC_CONTROLS,
            msr::IA32_VMX_PROCBASED_CTLS2,
            msr::IA32_VMX_PROCBASED_CTLS2,
            vmx_secondary::ENABLE_EPT | vmx_secondary::UNRESTRICTED_GUEST,
            0,
            0,
        ),
        row(
            control::VMEXIT_CONTROLS,
            msr::IA32_VMX_EXIT_CTLS,
            msr::IA32_VMX_TRUE_EXIT_CTLS,
            vmx_exit::HOST_ADDRESS_SPACE_SIZE | vmx_exit::SAVE_IA32_PAT | vmx_exit::LOAD_IA32_PAT
                | vmx_exit::SAVE_IA32_EFER | vmx_exit::LOAD_IA32_EFER,
            0,
            0,
        ),
        row(
            control::VMENTRY_CONTROLS,
            msr::IA32_VMX_ENTRY_CTLS,
            msr::IA32_VMX_TRUE_ENTRY_CTLS,
            vmx_entry::LOAD_IA32_PAT | vmx_entry::LOAD_IA32_EFER,
            0,
            IA32E_MODE_GUEST,
        ),
    ]
}

} // verus!
macro_rules! write_vmcs_fields {
    ($vmcs:ident, $writes:ident; $( [$field:expr, $value:expr] ),+ $(,)?) => {{
        $(
            verus_exec_expr! {
                #[verus_spec(with Tracked($writes))]
                $vmcs.write($field, $value as usize)
            }?;
        )+
        Result::<()>::Ok(())
    }};
}

/*macro_rules! read_vmcs_fields {
    ($vmcs:ident; $( [$field:expr, $dest:expr] ),+ $(,)?) => {
        $( $dest = $vmcs.read($field)? as _; )+
    };
}*/

verus! {

broadcast use lemma_commit_event;

pub(super) open spec fn configured(
    source: VmxCapabilities,
    caps: Seq<(u32, u64)>,
    writes: Seq<VmcsEvent>,
    result: Result<()>,
) -> bool {
    &&& caps.len() <= 5
    &&& caps.len() <= writes.len()
    &&& forall|i: int|
        0 <= i < caps.len() ==> {
            let c = controls()[i];
            let cap = (#[trigger] caps[i]).1;
            let value = c.fixed(cap);
            &&& writes[i] == VmcsEvent::Write(
                c.field_spec(),
                value as usize,
                if i == writes.len() - 1 {
                    result
                } else {
                    Ok(())
                },
            )
            &&& cap == source.control(i)
            &&& c.fixed_valid(cap)
        }
}

pub(super) open spec fn fixed_writes(
    source: VmxCapabilities,
    caps: Seq<(u32, u64)>,
    writes: Seq<VmcsEvent>,
    result: Result<()>,
) -> bool {
    let fields = seq![
        control::EXCEPTION_BITMAP,
        control::PAGE_FAULT_ERR_CODE_MASK,
        control::PAGE_FAULT_ERR_CODE_MATCH,
        control::CR3_TARGET_COUNT,
        control::VMEXIT_MSR_STORE_COUNT,
        control::VMEXIT_MSR_LOAD_COUNT,
        control::VMENTRY_MSR_LOAD_COUNT,
    ];
    &&& 1 <= writes.len() <= 12
    &&& caps.len() == if writes.len() < 5 {
        writes.len()
    } else {
        5
    }
    &&& configured(source, caps, writes, result)
    &&& forall|i: int|
        5 <= i < writes.len() ==> #[trigger] writes[i] == VmcsEvent::Write(
            fields[i - 5],
            0usize,
            if i == writes.len() - 1 {
                result
            } else {
                Ok(())
            },
        )
    &&& if result is Ok {
        writes.len() == 12
    } else {
        result == Err(Error::InvalidArgs)
    }
}

pub(super) open spec fn guest_entry(current: usize, efer: u64) -> usize {
    let mask = IA32E_MODE_GUEST as usize;
    let base = current & !mask;
    if efer & LONG_MODE_ACTIVE != 0 {
        base | mask
    } else {
        base
    }
}

pub(super) open spec fn guest_mode_valid(current: usize, efer: u64) -> bool {
    let entry = guest_entry(current, efer);
    let c = controls()[4];
    &&& (entry & (IA32E_MODE_GUEST as usize) != 0) == (efer & LONG_MODE_ACTIVE != 0)
    &&& (entry ^ current) & !(IA32E_MODE_GUEST as usize) == 0
    &&& forall|cap: u64| #[trigger]
        c.supported_by(cap) && c.valid(cap, current as u32) ==> c.valid(cap, entry as u32)
}

} // verus!
#[verus_verify]
impl CurrentVmcs<'_> {
    /// Initializes the fixed execution controls.
    #[verus_spec(result =>
        with
            Tracked(reads): Tracked<&mut Ghost<(u64, Seq<(u32, u64)>)>>,
            Tracked(writes): Tracked<&mut VmcsAccess>,
        requires
            self.owns(*old(writes)),
        ensures
            self.owns(*final(writes)),
            final(writes).fields() == committed(old(writes).fields(), final(writes)@),
            final(reads)@.0 == self.capabilities().basic(),
            selected(final(reads)@.0, final(reads)@.1),
            fixed_writes(self.capabilities(), final(reads)@.1, final(writes)@, result),
            result is Ok ==> forall|i: int| 0 <= i < 5 ==> {
                let c = controls()[i];
                let cap = #[trigger] self.capabilities().control(i);
                let value = c.fixed(cap);
                &&& final(writes).fields().contains_pair(c.field_spec(), value as usize)
                &&& c.valid(cap, value)
            },
            final(writes)@.all(|w: VmcsEvent| w matches VmcsEvent::Write(f, v, Ok(())) ==> final(writes).fields().contains_pair(f, v)),
    )]
    pub(super) fn setup_fixed_controls(&self, _vmx_guard: &VmxGuard) -> Result<()> {
        proof_decl! { let tracked caps = self.borrow_capabilities(); }
        // SAFETY: `_vmx_guard` guarantees VMX support on every CPU.
        /* Reuse the CPU-local capability source checked at VMX enablement.
         * Origin Rust: let vmx_basic = unsafe { msr::rdmsr(msr::IA32_VMX_BASIC) };
         */
        let vmx_basic = unsafe {
            #[verus_spec(with Tracked(caps))]
            super::vmx::read_capability_msr(msr::IA32_VMX_BASIC)
        };

        proof! {
            *reads = Ghost((vmx_basic, Seq::empty()));
            self.begin_trace(writes);
        }
        #[verus_spec(rows =>
            invariant
                rows.seq().unref() == controls()@,
                *caps == self.capabilities(),
                caps.validated(),
                vmx_basic == caps.basic(),
                reads@.0 == vmx_basic,
                selected(vmx_basic, reads@.1),
                reads@.1.len() == rows.index(),
                writes@.len() == rows.index(),
                configured(*caps, reads@.1, writes@, Ok(())),
                forall|i: int| 0 <= i < rows.index() ==> (#[trigger] writes@[i])->Write_0 == controls()[i].field,
                writes@.all(|w: VmcsEvent| w matches VmcsEvent::Write(f, v, Ok(())) && writes.fields().contains_pair(f, v)),
                self.owns(*writes),
                writes.fields() == committed(old(writes).fields(), writes@),
        )]
        for control in &VMCS_CONTROLS {
            // SAFETY: `_vmx_guard` guarantees support for these capability MSRs,
            // and `vmx_basic` determines whether to select true-control MSRs.
            /* Use the validated source for the selected control MSR.
             * Origin Rust: let capability = unsafe { msr::rdmsr(control.capability_msr(vmx_basic)) };
             */
            let capability = unsafe {
                #[verus_spec(with Tracked(caps))]
                super::vmx::read_capability_msr(control.capability_msr(vmx_basic))
            };
            let value = (control.required_bits | capability as u32) & (capability >> 32) as u32;

            proof! {
                assert(capability == caps.control(rows.index()));
                *reads = Ghost((vmx_basic, reads@.1.push((control.capability_msr(vmx_basic), capability))));
            }
            // SAFETY: `_vmx_guard` validated the controls in `VMCS_CONTROLS`.
            unsafe {
                #[verus_spec(with Tracked(writes))]
                self.write(control.field, value as usize)
            }?;
        }

        proof! {
            assert forall|i: int| 0 <= i < 5 implies {
                let c = controls()[i];
                let cap = #[trigger] caps.control(i);
                writes.fields().contains_pair(c.field_spec(), c.fixed(cap) as usize)
            } by {
                assert(reads@.1[i].1 == caps.control(i));
                assert(writes@[i] == VmcsEvent::Write(
                    controls()[i].field_spec(), controls()[i].fixed(caps.control(i)) as usize, Ok(()),
                ));
            }
        }
        // SAFETY: Exceptions remain in the guest and MSR lists are disabled.
        unsafe {
            write_vmcs_fields!(self, writes;
                [control::EXCEPTION_BITMAP, 0],
                [control::PAGE_FAULT_ERR_CODE_MASK, 0],
                [control::PAGE_FAULT_ERR_CODE_MATCH, 0],
                [control::CR3_TARGET_COUNT, 0],

                [control::VMEXIT_MSR_STORE_COUNT, 0],
                [control::VMEXIT_MSR_LOAD_COUNT, 0],
                [control::VMENTRY_MSR_LOAD_COUNT, 0],
            )
        }
    }

    /// Synchronizes the guest execution mode and EPT pointer.
    ///
    /// # Safety
    ///
    /// `eptp` must identify a valid EPT that isolates guest memory from the host.
    /// Page-table and backing frames must remain alive while the guest can access them.
    #[verus_spec(result =>
        with Tracked(access): Tracked<&mut VmcsAccess>,
        requires self.owns(*old(access)),
        ensures
            self.owns(*final(access)),
            final(access).fields() == committed(old(access).fields(), final(access)@),
            final(access)@.len() < 3 ==> final(access).fields() == old(access).fields(),
            result is Err ==> result == Err(Error::InvalidArgs),
            final(access)@[0] matches VmcsEvent::Read(field, sample) && {
                &&& field == control::VMENTRY_CONTROLS
                &&& old(access).agrees(field, sample)
                &&& match sample {
                    Err(e) => result == Err(e) && final(access)@.len() == 1,
                    Ok(old_entry) => {
                        let entry = guest_entry(old_entry, guest_efer);
                        let ept = (eptp | 0x1eu64) as usize;
                        &&& guest_mode_valid(old_entry, guest_efer)
                        &&& final(access)@.len() == 3 ==> final(access).fields().contains_pair(field, entry as u32 as usize)
                        &&& result is Ok ==> final(access).fields().contains_pair(control::EPTP_FULL, ept)
                        &&& (result is Err && final(access)@.len() == 2 && final(access)@[1] == VmcsEvent::Write(field, entry, result))
                            || (final(access)@.len() == 3 && final(access)@[1] == VmcsEvent::Write(field, entry, Ok(()))
                            && final(access)@[2] == VmcsEvent::Write(control::EPTP_FULL, ept, result))
                    },
                }
            },
    )]
    pub(super) unsafe fn sync_controls(&self, eptp: u64, guest_efer: u64) -> Result<()> {
        const EPT_MEM_TYPE_WB: u64 = 6;
        const EPT_PAGE_WALK_LENGTH_4_LEVELS: u64 = 3 << 3;

        proof! { self.begin_trace(access); }
        let mut entry = (#[verus_spec(with Tracked(access))]
        self.read(control::VMENTRY_CONTROLS))?
            & !(EntryControls::IA32E_MODE_GUEST.bits() as usize);
        if guest_efer & EferFlags::LONG_MODE_ACTIVE.bits() != 0 {
            entry |= EntryControls::IA32E_MODE_GUEST.bits() as usize;
        }

        proof! {
            let old_entry = access@[0]->Read_1->Ok_0;
            let c = controls()[4];
            lemma_control_masks(4);
            assert((guest_entry(old_entry, guest_efer) & (IA32E_MODE_GUEST as usize) != 0)
                == (guest_efer & LONG_MODE_ACTIVE != 0)) by (bit_vector);
            assert((guest_entry(old_entry, guest_efer) ^ old_entry) & !(IA32E_MODE_GUEST as usize)
                == 0) by (bit_vector);
            assert(eptp | 6u64 | (3u64 << 3) == eptp | 0x1eu64) by (bit_vector);
            assert forall|cap: u64| #[trigger] c.supported_by(cap)
                && c.valid(cap, old_entry as u32)
                implies c.valid(cap, entry as u32) by {
                lemma_mode_valid(c.required_bits, c.forbidden_bits, old_entry, guest_efer, cap);
            }
        }
        let eptp = eptp | EPT_MEM_TYPE_WB | EPT_PAGE_WALK_LENGTH_4_LEVELS;

        // SAFETY: `VmxGuard` validates both guest modes, and the caller guarantees
        // EPT isolation and frame lifetimes.
        unsafe {
            write_vmcs_fields!(self, access;
                [control::VMENTRY_CONTROLS, entry],
                [control::EPTP_FULL, eptp],
            )
        }
    }

    /*/// Initializes host state that is stable on this CPU.
    pub(super) fn setup_fixed_host(&self) -> Result<()> {
        use x86_64::registers::segmentation::{GS, Segment64};

        // SAFETY: These fields restore the kernel's code segment, CPU-local base,
        // MSRs and descriptor tables, and return to the VM-exit handler.
        unsafe {
            write_vmcs_fields!(self;
                [host::CS_SELECTOR, gdt::KERNEL_CS.0],
                [host::GS_BASE, GS::read_base().as_u64()],

                [host::IA32_PAT_FULL, msr::rdmsr(msr::IA32_PAT)],
                [host::IA32_EFER_FULL, msr::rdmsr(msr::IA32_EFER)],
                [host::IA32_SYSENTER_CS, 0],
                [host::IA32_SYSENTER_ESP, 0],
                [host::IA32_SYSENTER_EIP, 0],

                [host::TR_SELECTOR, gdt::TSS_SEL.0],
                [host::TR_BASE, gdt::tss_base(self.irq_guard())],
                [host::GDTR_BASE, gdt::gdt_base(self.irq_guard())],
                [host::IDTR_BASE, idt::idt_base()],

                [host::RIP, context_switch::vm_exit_handler_virtaddr()],
            )
        }
    }

    /// Refreshes host state for a VM exit on the current task.
    pub(super) fn sync_host(&self) -> Result<()> {
        use x86_64::registers::segmentation::{FS, Segment64};

        // SAFETY: These fields restore the host's live control registers, selectors and FS base.
        unsafe {
            write_vmcs_fields!(self;
                [host::CR0, Cr0::read_raw()],
                [host::CR3, x86::read_cr3_raw()],
                [host::CR4, Cr4::read_raw()],

                [host::ES_SELECTOR, segmentation::es().bits()],
                [host::SS_SELECTOR, segmentation::ss().bits()],
                [host::DS_SELECTOR, segmentation::ds().bits()],
                [host::FS_SELECTOR, segmentation::fs().bits()],
                [host::GS_SELECTOR, segmentation::gs().bits()],
                [host::FS_BASE, FS::read_base().as_u64()],
            )
        }
    }

    /// Loads guest architectural state into the VMCS.
    pub(super) fn load_guest_context(
        &self,
        arch: &VcpuArchState,
        vmx_guard: &VmxGuard,
    ) -> Result<()> {
        let sregs = &arch.sregs;

        // We do not currently support 32-bit PAE paging in guests.
        if sregs.cr0 & Cr0Flags::PAGING.bits() != 0
            && sregs.cr4 & Cr4Flags::PHYSICAL_ADDRESS_EXTENSION.bits() != 0
            && sregs.efer & EferFlags::LONG_MODE_ACTIVE.bits() == 0
        {
            return Err(Error::InvalidArgs);
        }

        // SAFETY: These writes do not affect host state.
        unsafe {
            self.write_segment(&sregs.cs, CS)?;
            self.write_segment(&sregs.ds, DS)?;
            self.write_segment(&sregs.es, ES)?;
            self.write_segment(&sregs.fs, FS)?;
            self.write_segment(&sregs.gs, GS)?;
            self.write_segment(&sregs.ss, SS)?;
            self.write_segment(&sregs.tr, TR)?;
            self.write_segment(&sregs.ldt, LDTR)?;

            write_vmcs_fields!(self;
                [guest::CR0, fix_guest_cr0(sregs.cr0, vmx_guard, self.irq_guard())],
                [guest::CR4, fix_guest_cr4(sregs.cr4, vmx_guard, self.irq_guard())],
                [control::CR0_GUEST_HOST_MASK, usize::MAX],
                [control::CR4_GUEST_HOST_MASK, usize::MAX],
                [control::CR0_READ_SHADOW, sregs.cr0],
                [control::CR4_READ_SHADOW, sregs.cr4],
                [guest::CR3, sregs.cr3],

                [guest::GDTR_BASE, sregs.gdt.base],
                [guest::GDTR_LIMIT, sregs.gdt.limit],
                [guest::IDTR_BASE, sregs.idt.base],
                [guest::IDTR_LIMIT, sregs.idt.limit],

                [guest::RIP, arch.regs.rip],
                [guest::RSP, arch.regs.rsp],
                [guest::RFLAGS, arch.regs.rflags | 2],

                [guest::IA32_EFER_FULL, sregs.efer],
                [guest::IA32_PAT_FULL, arch.msrs.pat],
                [guest::IA32_SYSENTER_CS, arch.msrs.sysenter_cs],
                [guest::IA32_SYSENTER_ESP, arch.msrs.sysenter_esp],
                [guest::IA32_SYSENTER_EIP, arch.msrs.sysenter_eip],

                // HLT exits are handled in software, so every explicit entry is active.
                [guest::ACTIVITY_STATE, 0],
                [guest::LINK_PTR_FULL, usize::MAX],
            )
        }
    }

    /// Saves VMCS guest state into the architectural context.
    pub(super) fn save_guest_context(&self, arch: &mut VcpuArchState) -> Result<()> {
        let (sregs, regs) = (&mut arch.sregs, &mut arch.regs);

        sregs.cs = self.read_segment(CS)?;
        sregs.ds = self.read_segment(DS)?;
        sregs.es = self.read_segment(ES)?;
        sregs.fs = self.read_segment(FS)?;
        sregs.gs = self.read_segment(GS)?;
        sregs.ss = self.read_segment(SS)?;
        sregs.tr = self.read_segment(TR)?;
        sregs.ldt = self.read_segment(LDTR)?;

        read_vmcs_fields!(self;
            [guest::GDTR_BASE, sregs.gdt.base],
            [guest::GDTR_LIMIT, sregs.gdt.limit],
            [guest::IDTR_BASE, sregs.idt.base],
            [guest::IDTR_LIMIT, sregs.idt.limit],
            [guest::CR3, sregs.cr3],

            [guest::RIP, regs.rip],
            [guest::RSP, regs.rsp],
            [guest::RFLAGS, regs.rflags],
        );

        Ok(())
    }

    /// Writes a guest segment's VMCS fields.
    ///
    /// # Safety
    ///
    /// The caller should supply guest segment fields, which
    /// do not affect the host state restored on VM exit.
    unsafe fn write_segment(
        &self,
        segment: &VcpuSegment,
        [selector, base, limit, rights]: [u32; 4],
    ) -> Result<()> {
        // SAFETY: The caller ensures safety.
        unsafe {
            write_vmcs_fields!(self;
                [selector, segment.selector],
                [base, segment.base],
                [limit, segment.limit],
                [rights, segment.vmcs_access_rights()],
            )
        }
    }

    /// Reads a guest segment's VMCS fields.
    fn read_segment(&self, [selector, base, limit, rights]: [u32; 4]) -> Result<VcpuSegment> {
        let mut segment = VcpuSegment::default();
        let access: usize;

        read_vmcs_fields!(self;
            [rights, access],
            [base, segment.base],
            [limit, segment.limit],
            [selector, segment.selector],
        );

        segment.set_vmcs_access_rights(access);
        Ok(segment)
    }
    */
}

#[verus_verify]
impl VcpuSegment {
    #[verifier::when_used_as_spec(vmcs_access_rights_spec)]
    #[verus_spec(access =>
        ensures
            self.with_access_rights(access) == (Self {
                type_: self.type_ & 0xf,
                present: self.present & 1,
                dpl: self.dpl & 3,
                db: self.db & 1,
                s: self.s & 1,
                l: self.l & 1,
                g: self.g & 1,
                avl: self.avl & 1,
                unusable: self.unusable & 1,
                ..*self
            }),
        returns self.vmcs_access_rights_spec(),
    )]
    fn vmcs_access_rights(&self) -> usize {
        let mut access = usize::from(self.type_ & 0xf);
        access |= usize::from(self.s & 1) << 4;
        access |= usize::from(self.dpl & 3) << 5;
        access |= usize::from(self.present & 1) << 7;
        access |= usize::from(self.avl & 1) << 12;
        access |= usize::from(self.l & 1) << 13;
        access |= usize::from(self.db & 1) << 14;
        access |= usize::from(self.g & 1) << 15;
        access |= usize::from(self.unusable & 1) << 16;
        proof! {
            let Self { type_, s, dpl, present, avl, l, db, g, unusable, .. } = *self;
            assert({
                let access = Self::pack_access_rights(type_, s, dpl, present, avl, l, db, g, unusable);
                &&& (access & 0xf) as u8 == type_ & 0xf
                &&& ((access >> 4) & 1) as u8 == s & 1
                &&& ((access >> 5) & 3) as u8 == dpl & 3
                &&& ((access >> 7) & 1) as u8 == present & 1
                &&& ((access >> 12) & 1) as u8 == avl & 1
                &&& ((access >> 13) & 1) as u8 == l & 1
                &&& ((access >> 14) & 1) as u8 == db & 1
                &&& ((access >> 15) & 1) as u8 == g & 1
                &&& ((access >> 16) & 1) as u8 == unusable & 1
            }) by (bit_vector);
        }
        access
    }

    #[verus_spec(ensures
        *final(self) == old(self).with_access_rights(access),
        final(self).vmcs_access_rights() == access & 0x1_f0ff,
    )]
    fn set_vmcs_access_rights(&mut self, access: usize) {
        self.type_ = (access & 0xf) as u8;
        self.present = ((access >> 7) & 1) as u8;
        self.dpl = ((access >> 5) & 3) as u8;
        self.db = ((access >> 14) & 1) as u8;
        self.s = ((access >> 4) & 1) as u8;
        self.l = ((access >> 13) & 1) as u8;
        self.g = ((access >> 15) & 1) as u8;
        self.avl = ((access >> 12) & 1) as u8;
        self.unusable = ((access >> 16) & 1) as u8;
        proof! {
            assert(Self::pack_access_rights(
                (access & 0xf) as u8,
                ((access >> 4) & 1) as u8,
                ((access >> 5) & 3) as u8,
                ((access >> 7) & 1) as u8,
                ((access >> 12) & 1) as u8,
                ((access >> 13) & 1) as u8,
                ((access >> 14) & 1) as u8,
                ((access >> 15) & 1) as u8,
                ((access >> 16) & 1) as u8,
            ) == access & 0x1_f0ff) by (bit_vector);
        }
    }

    verus! {

spec fn vmcs_access_rights_spec(&self) -> usize {
    Self::pack_access_rights(
        self.type_,
        self.s,
        self.dpl,
        self.present,
        self.avl,
        self.l,
        self.db,
        self.g,
        self.unusable,
    )
}

spec fn pack_access_rights(
    type_: u8,
    s: u8,
    dpl: u8,
    present: u8,
    avl: u8,
    l: u8,
    db: u8,
    g: u8,
    unusable: u8,
) -> usize {
    ((type_ & 0xf) as usize) | (((s & 1) as usize) << 4) | (((dpl & 3) as usize) << 5) | (((present
        & 1) as usize) << 7) | (((avl & 1) as usize) << 12) | (((l & 1) as usize) << 13) | (((db
        & 1) as usize) << 14) | (((g & 1) as usize) << 15) | (((unusable & 1) as usize) << 16)
}

spec fn with_access_rights(&self, access: usize) -> Self {
    Self {
        type_: (access & 0xf) as u8,
        present: ((access >> 7) & 1) as u8,
        dpl: ((access >> 5) & 3) as u8,
        db: ((access >> 14) & 1) as u8,
        s: ((access >> 4) & 1) as u8,
        l: ((access >> 13) & 1) as u8,
        g: ((access >> 15) & 1) as u8,
        avl: ((access >> 12) & 1) as u8,
        unusable: ((access >> 16) & 1) as u8,
        ..*self
    }
}

} // verus!
}

verus! {

spec fn guest_cr_is_fixed(value: u64, result: u64, fixed0: u64, fixed1: u64) -> bool {
    &&& result == (value | fixed0) & fixed1
    &&& fixed0 & !fixed1 == 0 ==> control_register_is_valid_spec(result, fixed0, fixed1)
    &&& (result ^ value) & (fixed1 & !fixed0) == 0
}

} // verus!
#[verus_spec(result =>
    with -> masks: Ghost<(u64, u64)>,
    ensures
        guest_cr_is_fixed(cr0, result, masks@.0 & !(CR0_PE | CR0_PG), masks@.1),
)]
fn fix_guest_cr0(cr0: u64, _vmx_guard: &VmxGuard, _irq_guard: &DisabledLocalIrqGuard) -> u64 {
    proof! { broadcast use axiom_cr0_flags_bitor_req; }
    // SAFETY: `_vmx_guard` guarantees VMX support on every CPU.
    let (fixed0, fixed1) = unsafe {
        (
            msr::rdmsr(msr::IA32_VMX_CR0_FIXED0),
            msr::rdmsr(msr::IA32_VMX_CR0_FIXED1),
        )
    };
    proof_decl! { let ghost raw_masks = (fixed0, fixed1); }
    // Unrestricted guests need not have PE or PG set. The read shadow retains
    // the architectural value, including bits forced by VMX requirements.
    let fixed0 = fixed0 & !(Cr0Flags::PROTECTED_MODE_ENABLE | Cr0Flags::PAGING).bits();
    proof! { lemma_fix_guest_cr(cr0, fixed0, fixed1); }
    proof_with!(|= Ghost(raw_masks));
    (cr0 | fixed0) & fixed1
}

#[verus_spec(result =>
    with -> masks: Ghost<(u64, u64)>,
    ensures
        guest_cr_is_fixed(cr4, result, masks@.0, masks@.1),
)]
fn fix_guest_cr4(cr4: u64, _vmx_guard: &VmxGuard, _irq_guard: &DisabledLocalIrqGuard) -> u64 {
    // SAFETY: `_vmx_guard` guarantees VMX support on every CPU.
    let (fixed0, fixed1) = unsafe {
        (
            msr::rdmsr(msr::IA32_VMX_CR4_FIXED0),
            msr::rdmsr(msr::IA32_VMX_CR4_FIXED1),
        )
    };
    proof! { lemma_fix_guest_cr(cr4, fixed0, fixed1); }
    proof_with!(|= Ghost((fixed0, fixed1)));
    (cr4 | fixed0) & fixed1
}

/*// Each tuple names selector, base, limit and access-rights fields.
const CS: [u32; 4] = [
    guest::CS_SELECTOR,
    guest::CS_BASE,
    guest::CS_LIMIT,
    guest::CS_ACCESS_RIGHTS,
];
const DS: [u32; 4] = [
    guest::DS_SELECTOR,
    guest::DS_BASE,
    guest::DS_LIMIT,
    guest::DS_ACCESS_RIGHTS,
];
const ES: [u32; 4] = [
    guest::ES_SELECTOR,
    guest::ES_BASE,
    guest::ES_LIMIT,
    guest::ES_ACCESS_RIGHTS,
];
const FS: [u32; 4] = [
    guest::FS_SELECTOR,
    guest::FS_BASE,
    guest::FS_LIMIT,
    guest::FS_ACCESS_RIGHTS,
];
const GS: [u32; 4] = [
    guest::GS_SELECTOR,
    guest::GS_BASE,
    guest::GS_LIMIT,
    guest::GS_ACCESS_RIGHTS,
];
const SS: [u32; 4] = [
    guest::SS_SELECTOR,
    guest::SS_BASE,
    guest::SS_LIMIT,
    guest::SS_ACCESS_RIGHTS,
];
const TR: [u32; 4] = [
    guest::TR_SELECTOR,
    guest::TR_BASE,
    guest::TR_LIMIT,
    guest::TR_ACCESS_RIGHTS,
];
const LDTR: [u32; 4] = [
    guest::LDTR_SELECTOR,
    guest::LDTR_BASE,
    guest::LDTR_LIMIT,
    guest::LDTR_ACCESS_RIGHTS,
];*/

// Auxiliary proofs for fixed controls and guest state.
verus! {

proof fn lemma_control_masks(i: int)
    requires
        0 <= i < 5,
    ensures
        controls()[i].disjoint(),
{
    assert(controls()[0].disjoint() && controls()[1].disjoint() && controls()[2].disjoint()
        && controls()[3].disjoint() && controls()[4].disjoint()) by (compute);
}

pub(super) proof fn lemma_fixed_control(i: int, cap: u64)
    requires
        0 <= i < 5,
    ensures
        controls()[i].supported_by(cap) ==> controls()[i].fixed_valid(cap),
{
    let c = controls()[i];
    lemma_control_masks(i);
    lemma_fixed(c.required_bits, c.forbidden_bits, c.runtime_bits, cap);
}

#[verifier::bit_vector]
proof fn lemma_fixed(required: u32, forbidden: u32, runtime: u32, cap: u64)
    requires
        required & (forbidden | runtime) == 0,
    ensures
        supported(required, forbidden, runtime, cap) ==> ({
            let value = (required | cap as u32) & (cap >> 32) as u32;
            valid_control(required, forbidden, cap, value) && value & runtime == 0
        }),
{
}

#[verifier::bit_vector]
proof fn lemma_mode_valid(required: u32, forbidden: u32, old_entry: usize, efer: u64, cap: u64)
    requires
        (required | forbidden) & IA32E_MODE_GUEST == 0,
        supported(required, forbidden, IA32E_MODE_GUEST, cap),
        valid_control(required, forbidden, cap, old_entry as u32),
    ensures
        valid_control(required, forbidden, cap, guest_entry(old_entry, efer) as u32),
{
}

#[verifier::bit_vector]
proof fn lemma_fix_guest_cr(value: u64, fixed0: u64, fixed1: u64)
    ensures
        guest_cr_is_fixed(value, (value | fixed0) & fixed1, fixed0, fixed1),
{
}

} // verus!
