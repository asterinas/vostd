// SPDX-License-Identifier: MPL-2.0
//! The architecture support of context switch.
use vstd::prelude::*;

use crate::task::TaskContextApi;

core::arch::global_asm!(include_str!("switch.S"));

#[verus_verify]
#[repr(C)]
#[derive(Clone, Debug)]
pub(crate) struct TaskContext {
    regs: CalleeRegs,
    ra: usize,
}

#[verus_verify]
impl TaskContext {
    /// Creates a new `TaskContext`.
    #[verus_verify(dual_spec)]
    #[verus_spec(ctx =>
        ensures
            ctx.stack_pointer_spec() == 0,
            ctx.ra_spec() == 0,
            ctx.saved_registers_spec() == [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        returns Self::new(),
    )]
    pub(crate) const fn new() -> Self {
        TaskContext {
            regs: CalleeRegs::new(),
            ra: 0,
        }
    }
}

/// Callee-saved registers.
#[verus_verify]
#[repr(C)]
#[derive(Clone, Debug)]
struct CalleeRegs {
    sp: usize,
    fp: usize,
    s0: usize,
    s1: usize,
    s2: usize,
    s3: usize,
    s4: usize,
    s5: usize,
    s6: usize,
    s7: usize,
    s8: usize,
}

#[verus_verify]
impl CalleeRegs {
    /// Creates a new `CalleeRegs`.
    #[verus_verify(dual_spec)]
    #[verus_spec(returns Self::new())]
    pub(self) const fn new() -> Self {
        CalleeRegs {
            sp: 0,
            fp: 0,
            s0: 0,
            s1: 0,
            s2: 0,
            s3: 0,
            s4: 0,
            s5: 0,
            s6: 0,
            s7: 0,
            s8: 0,
        }
    }
}

#[verus_verify]
impl TaskContextApi for TaskContext {
    #[verus_spec(ensures
        final(self).ra_spec() == ip,
        final(self).saved_registers_spec() == old(self).saved_registers_spec(),
        final(self).stack_pointer_spec() == old(self).stack_pointer_spec(),
    )]
    fn set_instruction_pointer(&mut self, ip: usize) {
        self.ra = ip;
    }

    #[verus_spec(ensures
        final(self).saved_registers_spec() == old(self).saved_registers_spec(),
        final(self).stack_pointer_spec() == sp,
        final(self).ra_spec() == old(self).ra_spec(),
    )]
    fn set_stack_pointer(&mut self, sp: usize) {
        self.regs.sp = sp;
    }
}

unsafe extern "C" {
    pub(crate) unsafe fn context_switch(nxt: *const TaskContext, cur: *mut TaskContext);
    pub(crate) unsafe fn first_context_switch(nxt: *const TaskContext);
    pub(crate) unsafe fn kernel_task_entry_wrapper();
}

verus! {

impl TaskContext {
    /// Callee-saved registers other than the stack pointer, in assembly save order.
    pub closed spec fn saved_registers_spec(&self) -> [usize; 10] {
        [
            self.regs.fp,
            self.regs.s0,
            self.regs.s1,
            self.regs.s2,
            self.regs.s3,
            self.regs.s4,
            self.regs.s5,
            self.regs.s6,
            self.regs.s7,
            self.regs.s8,
        ]
    }

    pub closed spec fn stack_pointer_spec(&self) -> usize {
        self.regs.sp
    }

    /// The saved instruction pointer, exposed through a closed specification.
    pub closed spec fn ra_spec(&self) -> usize {
        self.ra
    }
}

} // verus!
