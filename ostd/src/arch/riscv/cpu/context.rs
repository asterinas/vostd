// SPDX-License-Identifier: MPL-2.0
//! CPU execution context control.
use vstd::prelude::*;

use core::fmt::Debug;

/* Migrate to `riscv` 0.15.0 (bumped in #1000).
 * Origin Rust: use riscv::register::scause::{Exception, Interrupt, Trap};
 */
use riscv::interrupt::{
    Trap,
    supervisor::{Exception, Interrupt},
};

use crate::{
    arch::{
        /*timer::handle_timer_interrupt,*/
        trap::{RawUserContext, TrapFrame},
    },
    user::{/*ReturnReason,*/ UserContextApi, UserContextApiInternal},
};

/// Userspace CPU context, including general-purpose registers and exception information.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct UserContext {
    user_context: RawUserContext,
    /* Migrate to `riscv` 0.15.0 generic `Trap<I, E>`.
     * Origin Rust: trap: Trap,
     */
    trap: Trap<Interrupt, Exception>,
    cpu_exception_info: Option<CpuExceptionInfo>,
}

/// General registers.
#[verus_verify]
#[derive(Debug, /*Default,*/ Clone, Copy)]
#[repr(C)]
#[expect(missing_docs)]
pub struct GeneralRegs {
    pub zero: usize,
    pub ra: usize,
    pub sp: usize,
    pub gp: usize,
    pub tp: usize,
    pub t0: usize,
    pub t1: usize,
    pub t2: usize,
    pub s0: usize,
    pub s1: usize,
    pub a0: usize,
    pub a1: usize,
    pub a2: usize,
    pub a3: usize,
    pub a4: usize,
    pub a5: usize,
    pub a6: usize,
    pub a7: usize,
    pub s2: usize,
    pub s3: usize,
    pub s4: usize,
    pub s5: usize,
    pub s6: usize,
    pub s7: usize,
    pub s8: usize,
    pub s9: usize,
    pub s10: usize,
    pub s11: usize,
    pub t3: usize,
    pub t4: usize,
    pub t5: usize,
    pub t6: usize,
}

/// CPU exception information.
//
// TODO: Refactor the struct into an enum (similar to x86's `CpuException`).
#[verus_verify]
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct CpuExceptionInfo {
    /// The type of the exception.
    pub code: Exception,
    /// The error code associated with the exception.
    pub page_fault_addr: usize,
    pub error_code: usize, // TODO
}

verus! {

pub ghost struct UserContextView {
    pub frame: TrapFrame,
    pub trap: Trap<Interrupt, Exception>,
    pub exception: Option<CpuExceptionInfo>,
}

impl UserContextView {
    pub open spec fn with_general(self, general: GeneralRegs) -> Self {
        Self { frame: TrapFrame { general, ..self.frame }, ..self }
    }
}

impl GeneralRegs {
    pub open spec fn default_spec() -> Self {
        Self {
            zero: 0,
            ra: 0,
            sp: 0,
            gp: 0,
            tp: 0,
            t0: 0,
            t1: 0,
            t2: 0,
            s0: 0,
            s1: 0,
            a0: 0,
            a1: 0,
            a2: 0,
            a3: 0,
            a4: 0,
            a5: 0,
            a6: 0,
            a7: 0,
            s2: 0,
            s3: 0,
            s4: 0,
            s5: 0,
            s6: 0,
            s7: 0,
            s8: 0,
            s9: 0,
            s10: 0,
            s11: 0,
            t3: 0,
            t4: 0,
            t5: 0,
            t6: 0,
        }
    }
}

impl View for UserContext {
    type V = UserContextView;

    closed spec fn view(&self) -> UserContextView {
        UserContextView {
            frame: TrapFrame {
                general: self.user_context.general,
                sstatus: self.user_context.sstatus,
                sepc: self.user_context.sepc,
            },
            trap: self.trap,
            exception: self.cpu_exception_info,
        }
    }
}

} // verus!
/* Implement the derived zero default explicitly to give it a Verus specification.
 * Origin Rust: #[derive(Default)]
 */
#[verus_verify]
impl Default for GeneralRegs {
    #[verus_spec(returns Self::default_spec())]
    fn default() -> Self {
        Self {
            zero: usize::default(),
            ra: usize::default(),
            sp: usize::default(),
            gp: usize::default(),
            tp: usize::default(),
            t0: usize::default(),
            t1: usize::default(),
            t2: usize::default(),
            s0: usize::default(),
            s1: usize::default(),
            a0: usize::default(),
            a1: usize::default(),
            a2: usize::default(),
            a3: usize::default(),
            a4: usize::default(),
            a5: usize::default(),
            a6: usize::default(),
            a7: usize::default(),
            s2: usize::default(),
            s3: usize::default(),
            s4: usize::default(),
            s5: usize::default(),
            s6: usize::default(),
            s7: usize::default(),
            s8: usize::default(),
            s9: usize::default(),
            s10: usize::default(),
            s11: usize::default(),
            t3: usize::default(),
            t4: usize::default(),
            t5: usize::default(),
            t6: usize::default(),
        }
    }
}

#[verus_verify]
impl Default for UserContext {
    #[verus_spec(r => ensures
        r@ == (UserContextView {
            frame: TrapFrame { general: GeneralRegs::default_spec(), sstatus: 0, sepc: 0 },
            trap: Trap::Exception(Exception::InstructionMisaligned),
            exception: None,
        }),
    )]
    fn default() -> Self {
        UserContext {
            user_context: RawUserContext::default(),
            /* `riscv` 0.15.0 removed `Exception::Unknown`; use variant 0.
             * Origin Rust: trap: Trap::Exception(Exception::Unknown),
             */
            trap: Trap::Exception(Exception::InstructionMisaligned),
            cpu_exception_info: None,
        }
    }
}

#[verus_verify]
impl Default for CpuExceptionInfo {
    #[verus_spec(returns (CpuExceptionInfo {
        code: Exception::InstructionMisaligned,
        page_fault_addr: 0,
        error_code: 0,
    }))]
    fn default() -> Self {
        CpuExceptionInfo {
            /* `riscv` 0.15.0 removed `Exception::Unknown`; use variant 0.
             * Origin Rust: code: Exception::Unknown,
             */
            code: Exception::InstructionMisaligned,
            page_fault_addr: 0,
            error_code: 0,
        }
    }
}

#[verus_verify]
impl CpuExceptionInfo {
    /// Get corresponding CPU exception
    #[verus_spec(returns self.code)]
    pub fn cpu_exception(&self) -> CpuException {
        self.code
    }
}

#[verus_verify]
impl UserContext {
    /// Returns a reference to the general registers.
    #[verus_spec(returns self@.frame.general)]
    pub fn general_regs(&self) -> &GeneralRegs {
        &self.user_context.general
    }

    /// Returns a mutable reference to the general registers
    #[verus_spec(r => ensures
        *r == old(self)@.frame.general,
        final(self)@ == old(self)@.with_general(*final(r)),
    )]
    pub fn general_regs_mut(&mut self) -> &mut GeneralRegs {
        &mut self.user_context.general
    }

    /// Returns the trap information.
    #[verus_spec(ensures
        final(self)@ == (UserContextView { exception: None, ..old(self)@ }),
        returns old(self)@.exception,
    )]
    pub fn take_exception(&mut self) -> Option<CpuExceptionInfo> {
        self.cpu_exception_info.take()
    }

    /// Sets thread-local storage pointer.
    #[verus_spec(ensures final(self)@ == old(self)@.with_general(
        GeneralRegs { tp: tls, ..old(self)@.frame.general }
    ))]
    pub fn set_tls_pointer(&mut self, tls: usize) {
        self.set_tp(tls)
    }

    /// Gets thread-local storage pointer.
    #[verus_spec(returns self@.frame.general.tp)]
    pub fn tls_pointer(&self) -> usize {
        self.tp()
    }

    /// Activates thread-local storage pointer on the current CPU.
    pub fn activate_tls_pointer(&self) {
        // No-op
    }
}

#[verus_verify]
impl UserContextApiInternal for UserContext {
    /*fn execute<F>(&mut self, mut has_kernel_event: F) -> ReturnReason
    where
        F: FnMut() -> bool,
    {
        let ret = loop {
            self.user_context.run();
            match riscv::register::scause::read().cause() {
                Trap::Interrupt(Interrupt::SupervisorTimer) => {
                    handle_timer_interrupt();
                }
                Trap::Interrupt(_) => todo!(),
                Trap::Exception(Exception::UserEnvCall) => {
                    self.user_context.sepc += 4;
                    break ReturnReason::UserSyscall;
                }
                Trap::Exception(e) => {
                    let stval = riscv::register::stval::read();
                    log::trace!("Exception, scause: {e:?}, stval: {stval:#x?}");
                    self.cpu_exception_info = Some(CpuExceptionInfo {
                        code: e,
                        page_fault_addr: stval,
                        error_code: 0,
                    });
                    break ReturnReason::UserException;
                }
            }

            if has_kernel_event() {
                break ReturnReason::KernelEvent;
            }
        };

        crate::arch::irq::enable_local();
        ret
    }*/

    #[verus_spec(returns self@.frame)]
    fn as_trap_frame(&self) -> TrapFrame {
        TrapFrame {
            general: self.user_context.general,
            sstatus: self.user_context.sstatus,
            sepc: self.user_context.sepc,
        }
    }
}

#[verus_verify]
impl UserContextApi for UserContext {
    /*fn trap_number(&self) -> usize {
        todo!()
    }

    fn trap_error_code(&self) -> usize {
        todo!()
    }*/

    #[verus_spec(returns self@.frame.sepc)]
    fn instruction_pointer(&self) -> usize {
        self.user_context.sepc
    }

    #[verus_spec(ensures
        final(self)@ == (UserContextView {
            frame: TrapFrame { sepc: ip, ..old(self)@.frame },
            ..old(self)@
        }),
    )]
    fn set_instruction_pointer(&mut self, ip: usize) {
        self.user_context.sepc = ip;
    }

    #[verus_spec(returns self@.frame.general.sp)]
    fn stack_pointer(&self) -> usize {
        self.sp()
    }

    #[verus_spec(ensures final(self)@ == old(self)@.with_general(
        GeneralRegs { sp, ..old(self)@.frame.general }
    ))]
    fn set_stack_pointer(&mut self, sp: usize) {
        self.set_sp(sp);
    }
}

macro_rules! cpu_context_impl_getter_setter {
    ( $( [ $field: ident, $setter_name: ident] ),*) => {
        #[verus_verify]
        impl UserContext {
            $(
                #[doc = concat!("Gets the value of ", stringify!($field))]
                #[inline(always)]
                #[verus_spec(returns self@.frame.general.$field)]
                pub fn $field(&self) -> usize {
                    self.user_context.general.$field
                }

                #[doc = concat!("Sets the value of ", stringify!($field))]
                #[inline(always)]
                #[verus_spec(ensures final(self)@ == old(self)@.with_general(
                    GeneralRegs { $field, ..old(self)@.frame.general }
                ))]
                pub fn $setter_name(&mut self, $field: usize) {
                    self.user_context.general.$field = $field;
                }
            )*
        }
    };
}

cpu_context_impl_getter_setter!(
    [ra, set_ra],
    [sp, set_sp],
    [gp, set_gp],
    [tp, set_tp],
    [t0, set_t0],
    [t1, set_t1],
    [t2, set_t2],
    [s0, set_s0],
    [s1, set_s1],
    [a0, set_a0],
    [a1, set_a1],
    [a2, set_a2],
    [a3, set_a3],
    [a4, set_a4],
    [a5, set_a5],
    [a6, set_a6],
    [a7, set_a7],
    [s2, set_s2],
    [s3, set_s3],
    [s4, set_s4],
    [s5, set_s5],
    [s6, set_s6],
    [s7, set_s7],
    [s8, set_s8],
    [s9, set_s9],
    [s10, set_s10],
    [s11, set_s11],
    [t3, set_t3],
    [t4, set_t4],
    [t5, set_t5],
    [t6, set_t6]
);

/// CPU exception.
pub type CpuException = Exception;

/// The FPU context of user task.
///
/// This could be used for saving both legacy and modern state format.
// FIXME: Implement FPU context on RISC-V platforms.
#[derive(Clone, Copy, Debug, Default)]
pub struct FpuContext;

impl FpuContext {
    /// Creates a new FPU context.
    pub fn new() -> Self {
        Self
    }

    /// Saves CPU's current FPU context to this instance, if needed.
    pub fn save(&mut self) {}

    /// Loads CPU's FPU context from this instance, if needed.
    pub fn load(&mut self) {}

    /// Returns the FPU context as a byte slice.
    pub fn as_bytes(&self) -> &[u8] {
        &[]
    }

    /// Returns the FPU context as a mutable byte slice.
    pub fn as_bytes_mut(&mut self) -> &mut [u8] {
        &mut []
    }
}
