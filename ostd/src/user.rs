// SPDX-License-Identifier: MPL-2.0
//! User mode.
use vstd::prelude::*;

/* Use the architecture-specific TrapFrame (801ab865b) for the only active internal impl, on RISC-V.
 * Origin Rust: use crate::{cpu::context::UserContext, trap::TrapFrame};
 */
#[cfg(target_arch = "riscv64")]
use crate::arch::trap::TrapFrame;

verus! {

/* Enable only on RISC-V while LoongArch trap is disabled and x86's impl is commented out.
 * Origin Rust: pub(crate) trait UserContextApiInternal {
 */
/// Specific architectures need to implement this trait. This should only used in [`UserMode`]
///
/// Only visible in `ostd`.
#[cfg(target_arch = "riscv64")]
pub(crate) trait UserContextApiInternal {
    /*/// Starts executing in the user mode.
    fn execute<F>(&mut self, has_kernel_event: F) -> ReturnReason
    where
        F: FnMut() -> bool;*/
    /// The trap frame built from this user context.
    spec fn as_trap_frame_spec(&self) -> TrapFrame;

    /// Uses the information inside CpuContext to build a trapframe
    #[verifier::when_used_as_spec(as_trap_frame_spec)]
    fn as_trap_frame(&self) -> TrapFrame
        returns
            self.as_trap_frame(),
    ;
}

/// The common interface that every CPU architecture-specific [`UserContext`] implements.
pub trait UserContextApi {
    /* Only x86_64 exposes saved trap numbers and error codes through this API.
     * Origin Rust: fn trap_number(&self) -> usize; fn trap_error_code(&self) -> usize;
     */
    /// The saved trap vector number.
    #[cfg(target_arch = "x86_64")]
    spec fn trap_number_spec(&self) -> usize;

    /// The saved trap error code.
    #[cfg(target_arch = "x86_64")]
    spec fn trap_error_code_spec(&self) -> usize;

    /// The saved instruction pointer.
    spec fn instruction_pointer_spec(&self) -> usize;

    /// The saved stack pointer.
    spec fn stack_pointer_spec(&self) -> usize;

    /// Gets the trap number of this interrupt.
    #[cfg(target_arch = "x86_64")]
    #[verifier::when_used_as_spec(trap_number_spec)]
    fn trap_number(&self) -> usize
        returns
            self.trap_number(),
    ;

    /// Gets the trap error code of this interrupt.
    #[cfg(target_arch = "x86_64")]
    #[verifier::when_used_as_spec(trap_error_code_spec)]
    fn trap_error_code(&self) -> usize
        returns
            self.trap_error_code(),
    ;

    /// Sets the instruction pointer
    fn set_instruction_pointer(&mut self, ip: usize)
        ensures
            final(self).instruction_pointer() == ip,
            final(self).stack_pointer() == old(self).stack_pointer(),
            #[cfg(target_arch = "x86_64")]
            (final(self).trap_number() == old(self).trap_number()),
            #[cfg(target_arch = "x86_64")]
            (final(self).trap_error_code() == old(self).trap_error_code()),
    ;

    /// Gets the instruction pointer
    #[verifier::when_used_as_spec(instruction_pointer_spec)]
    fn instruction_pointer(&self) -> usize
        returns
            self.instruction_pointer(),
    ;

    /// Sets the stack pointer
    fn set_stack_pointer(&mut self, sp: usize)
        ensures
            final(self).stack_pointer() == sp,
            final(self).instruction_pointer() == old(self).instruction_pointer(),
            #[cfg(target_arch = "x86_64")]
            (final(self).trap_number() == old(self).trap_number()),
            #[cfg(target_arch = "x86_64")]
            (final(self).trap_error_code() == old(self).trap_error_code()),
    ;

    /// Gets the stack pointer
    #[verifier::when_used_as_spec(stack_pointer_spec)]
    fn stack_pointer(&self) -> usize
        returns
            self.stack_pointer(),
    ;
}

} // verus!
/*/// Code execution in the user mode.
///
/// This type enables executing the code in user space from a task in the kernel
/// space safely.
///
/// Here is a sample code on how to use `UserMode`.
///
/// ```no_run
/// use ostd::task::Task;
///
/// let current = Task::current();
/// let user_ctx = current.user_ctx()
///     .expect("the current task is not associated with a user context");
/// let mut user_mode = UserMode::new(UserContext::clone(user_ctx));
/// loop {
///     // Execute in the user space until some interesting events occur.
///     // Note: users should activate a suitable `VmSpace` before to support
///     // user-mode execution.
///     let return_reason = user_mode.execute(|| false);
///     todo!("handle the event, e.g., syscall");
/// }
/// ```
pub struct UserMode {
    context: UserContext,
}

// An instance of `UserMode` is bound to the current task. So it must not be sent to other tasks.
impl !Send for UserMode {}
// Note that implementing `!Sync` is unnecessary
// because entering the user space via `UserMode` requires taking a mutable reference.

impl UserMode {
    /// Creates a new `UserMode`.
    pub fn new(context: UserContext) -> Self {
        Self { context }
    }

    /// Starts executing in the user mode. Make sure current task is the task in `UserMode`.
    ///
    /// The method returns for one of three possible reasons indicated by [`ReturnReason`].
    /// 1. A system call is issued by the user space;
    /// 2. A CPU exception is triggered by the user space;
    /// 3. A kernel event is pending, as indicated by the given closure.
    ///
    /// After handling whatever user or kernel events that
    /// cause the method to return
    /// and updating the user-mode CPU context,
    /// this method can be invoked again to go back to the user space.
    #[track_caller]
    pub fn execute<F>(&mut self, has_kernel_event: F) -> ReturnReason
    where
        F: FnMut() -> bool,
    {
        crate::task::atomic_mode::might_sleep();
        self.context.execute(has_kernel_event)
    }

    /// Returns an immutable reference the user-mode CPU context.
    pub fn context(&self) -> &UserContext {
        &self.context
    }

    /// Returns a mutable reference the user-mode CPU context.
    pub fn context_mut(&mut self) -> &mut UserContext {
        &mut self.context
    }
}

#[derive(PartialEq, Eq, Debug)]
/// A reason as to why the control of the CPU is returned from
/// the user space to the kernel.
pub enum ReturnReason {
    /// A system call is issued by the user space.
    UserSyscall,
    /// A CPU exception is triggered by the user space.
    UserException,
    /// A kernel event is pending
    KernelEvent,
}*/
