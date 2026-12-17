// SPDX-License-Identifier: MPL-2.0
//! The architecture support of context switch.
use vstd::prelude::*;
use vstd_extra::SpecAccessors;

use crate::task::TaskContextApi;

core::arch::global_asm!(include_str!("switch.S"));

#[verus_verify]
#[repr(C)]
#[derive(Clone, Debug, SpecAccessors)]
pub(crate) struct TaskContext {
    regs: CalleeRegs,
    #[spec_accessor]
    lr: usize, // x30
}

#[verus_verify]
impl TaskContext {
    /// Creates a new `TaskContext`.
    #[verus_verify(dual_spec)]
    #[verus_spec(ctx =>
        ensures
            ctx.stack_pointer_spec() == 0,
            ctx.lr_spec() == 0,
            ctx.saved_registers_spec() == [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        returns Self::new(),
    )]
    pub(crate) const fn new() -> Self {
        TaskContext {
            regs: CalleeRegs::new(),
            lr: 0,
        }
    }
}

/// Callee-saved registers.
#[verus_verify]
#[repr(C)]
#[derive(Clone, Debug)]
struct CalleeRegs {
    x19: u64,
    x20: u64,
    x21: u64,
    x22: u64,
    x23: u64,
    x24: u64,
    x25: u64,
    x26: u64,
    x27: u64,
    x28: u64,
    x29: u64,
    sp: u64,
}

#[verus_verify]
impl CalleeRegs {
    /// Creates a new `CalleeRegs`.
    #[verus_verify(dual_spec)]
    #[verus_spec(returns Self::new())]
    pub(self) const fn new() -> Self {
        CalleeRegs {
            x19: 0,
            x20: 0,
            x21: 0,
            x22: 0,
            x23: 0,
            x24: 0,
            x25: 0,
            x26: 0,
            x27: 0,
            x28: 0,
            x29: 0,
            sp: 0,
        }
    }
}

#[verus_verify]
impl TaskContextApi for TaskContext {
    #[verus_spec(ensures
        final(self).lr_spec() == ip,
        final(self).saved_registers_spec() == old(self).saved_registers_spec(),
        final(self).stack_pointer_spec() == old(self).stack_pointer_spec(),
    )]
    fn set_instruction_pointer(&mut self, ip: usize) {
        self.lr = ip;
    }

    #[verus_spec(ensures
        final(self).saved_registers_spec() == old(self).saved_registers_spec(),
        final(self).stack_pointer_spec() == sp,
        final(self).lr_spec() == old(self).lr_spec(),
    )]
    fn set_stack_pointer(&mut self, sp: usize) {
        self.regs.sp = sp as u64;
    }
}

unsafe extern "C" {
    pub(crate) unsafe fn context_switch(nxt: *const TaskContext, cur: *mut TaskContext);
    pub(crate) unsafe fn first_context_switch(nxt: *const TaskContext);
    pub(crate) unsafe fn kernel_task_entry_wrapper();
}

verus! {

impl TaskContext {
    pub closed spec fn saved_registers_spec(&self) -> [u64; 11] {
        [
            self.regs.x19,
            self.regs.x20,
            self.regs.x21,
            self.regs.x22,
            self.regs.x23,
            self.regs.x24,
            self.regs.x25,
            self.regs.x26,
            self.regs.x27,
            self.regs.x28,
            self.regs.x29,
        ]
    }

    pub closed spec fn stack_pointer_spec(&self) -> usize {
        self.regs.sp as usize
    }
}

} // verus!
