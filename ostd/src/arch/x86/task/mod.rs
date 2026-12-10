// SPDX-License-Identifier: MPL-2.0
//! The architecture support of context switch.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::raw_ptr::PointsTo;

use crate::task::TaskContextApi;

core::arch::global_asm!(include_str!("switch.S"));

#[verus_verify]
#[repr(C)]
#[derive(Clone, Debug)]
pub(crate) struct TaskContext {
    regs: CalleeRegs,
    rip: usize,
}

#[verus_verify]
impl TaskContext {
    #[verus_verify(dual_spec)]
    #[verus_spec(ctx =>
        ensures
            ctx.stack_pointer_spec() == 0,
            ctx.rip_spec() == 0,
            ctx.saved_registers_spec() == [0, 0, 0, 0, 0, 0],
        returns Self::new(),
    )]
    pub(crate) const fn new() -> Self {
        Self {
            regs: CalleeRegs::new(),
            rip: 0,
        }
    }
}

/// Callee-saved registers.
#[verus_verify]
#[repr(C)]
#[derive(Clone, Debug)]
struct CalleeRegs {
    rsp: u64,
    rbx: u64,
    rbp: u64,
    r12: u64,
    r13: u64,
    r14: u64,
    r15: u64,
}

#[verus_verify]
impl CalleeRegs {
    /// Creates new `CalleeRegs`
    #[verus_verify(dual_spec)]
    #[verus_spec(returns Self::new())]
    pub(self) const fn new() -> Self {
        CalleeRegs {
            rsp: 0,
            rbx: 0,
            rbp: 0,
            r12: 0,
            r13: 0,
            r14: 0,
            r15: 0,
        }
    }
}

#[verus_verify]
impl TaskContextApi for TaskContext {
    #[verus_spec(ensures
        final(self).rip_spec() == ip,
        final(self).saved_registers_spec() == old(self).saved_registers_spec(),
        final(self).stack_pointer_spec() == old(self).stack_pointer_spec(),
    )]
    fn set_instruction_pointer(&mut self, ip: usize) {
        self.rip = ip;
    }

    #[verus_spec(ensures
        final(self).stack_pointer_spec() == sp,
        final(self).saved_registers_spec() == old(self).saved_registers_spec(),
        final(self).rip_spec() == old(self).rip_spec(),
    )]
    fn set_stack_pointer(&mut self, sp: usize) {
        self.regs.rsp = sp as u64;
    }
}

unsafe extern "C" {
    /// Switches from `cur` to `nxt` and returns when `cur` resumes.
    ///
    /// # Safety
    ///
    /// Disable local IRQs and hold both records exclusively. The records and return
    /// slots must be disjoint. Preserve the suspended stack and continuation until resumption.
    /// `nxt` needs a valid continuation, a writable slot at its saved RSP, and ABI alignment
    /// after `ret`. Any active shadow stack must permit the target RIP.
    #[cfg_attr(verus_keep_ghost, allow(improper_ctypes))]
    pub(crate) unsafe fn context_switch(
        nxt: *const TaskContext,
        cur: *mut TaskContext,
        #[cfg(verus_keep_ghost)] next: Tracked<PointsTo<TaskContext>>,
        #[cfg(verus_keep_ghost)] current: Tracked<&mut PointsTo<TaskContext>>,
    );
    pub(crate) unsafe fn first_context_switch(nxt: *const TaskContext);
    pub(crate) unsafe fn kernel_task_entry_wrapper();
}

verus! {

impl TaskContext {
    /// Callee-saved registers other than the stack pointer, in assembly save order.
    pub closed spec fn saved_registers_spec(&self) -> [u64; 6] {
        [self.regs.rbx, self.regs.rbp, self.regs.r12, self.regs.r13, self.regs.r14, self.regs.r15]
    }

    pub closed spec fn stack_pointer_spec(&self) -> usize {
        self.regs.rsp as usize
    }

    /// The saved instruction pointer, exposed through a closed specification.
    pub closed spec fn rip_spec(&self) -> usize {
        self.rip
    }
}

} // verus!
#[cfg(verus_keep_ghost)]
verus! {

pub(crate) assume_specification[ context_switch ](
    nxt: *const TaskContext,
    cur: *mut TaskContext,
    Tracked(next): Tracked<PointsTo<TaskContext>>,
    Tracked(current): Tracked<&mut PointsTo<TaskContext>>,
)
    requires
        old(current).ptr() == cur,
        next.ptr() == nxt,
        cur.addr() != nxt.addr(),
        next.is_init(),
    ensures
        final(current).ptr() == cur,
        final(current).is_init(),
        final(current).value().stack_pointer_spec() % 16 == 8,
;

} // verus!
