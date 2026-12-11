// SPDX-License-Identifier: MPL-2.0
//! User mode.
use vstd::prelude::*;
use vstd_extra::SpecAccessors;

#[cfg(not(target_arch = "aarch64"))]
use crate::arch::{cpu::context::UserContext, trap::TrapFrame};
use crate::irq::DisabledLocalIrqGuard;

verus! {

/// The internal interface that every CPU architecture-specific [`UserContext`] implements.
///
/// This should only used in [`UserMode`]. It is only visible in `ostd`.
#[cfg(not(target_arch = "aarch64"))]
pub(crate) trait UserContextApiInternal {
    /*/// Starts executing in the user mode.
    fn execute<T: UserModeHooks>(&mut self, hooks: &T) -> ReturnReason;*/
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
    /// The saved instruction pointer.
    spec fn instruction_pointer_spec(&self) -> usize;

    /// The saved stack pointer.
    spec fn stack_pointer_spec(&self) -> usize;

    /// Sets the instruction pointer
    fn set_instruction_pointer(&mut self, ip: usize)
        ensures
            final(self).instruction_pointer() == ip,
            final(self).stack_pointer() == old(self).stack_pointer(),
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
    ;

    /// Gets the stack pointer
    #[verifier::when_used_as_spec(stack_pointer_spec)]
    fn stack_pointer(&self) -> usize
        returns
            self.stack_pointer(),
    ;
}

} // verus!
/// Code execution in the user mode.
///
/// This type enables executing the code in user space from a task in the kernel
/// space safely.
/*///
/// Here is a sample code on how to use `UserMode`.
///
/// ```no_run
/// # fn handle_return(_reason: crate::user::ReturnReason) {}
/// #
/// use crate::{
///     arch::cpu::context::UserContext,
///     user::{DummyUserHooks, UserMode},
/// };
///
/// let user_ctx = UserContext::default();
/// let mut user_mode = UserMode::new(user_ctx);
///
/// // Note: Users should activate a suitable `VmSpace` before to support
/// // user-mode execution.
///
/// loop {
///     // Execute in the user space until some interesting events occur.
///     let return_reason = user_mode.execute(&DummyUserHooks);
///     // Handle the event, e.g., a system call.
///     handle_return(return_reason);
/// }
/// ```*/
#[cfg(not(target_arch = "aarch64"))]
#[derive(SpecAccessors)]
#[verus_verify]
pub struct UserMode {
    context: UserContext,
}

// An instance of `UserMode` is bound to the current task. So it must not be sent to other tasks.
#[cfg(not(target_arch = "aarch64"))]
impl !Send for UserMode {}
// Note that implementing `!Sync` is unnecessary
// because entering the user space via `UserMode` requires taking a mutable reference.

#[cfg(not(target_arch = "aarch64"))]
#[verus_verify]
impl UserMode {
    /// Creates a new `UserMode`.
    #[verus_spec(ret => ensures ret.context_spec() == context)]
    pub fn new(context: UserContext) -> Self {
        Self { context }
    }

    /*/// Starts executing in the user mode. Make sure current task is the task in `UserMode`.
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
    pub fn execute<T: UserModeHooks>(&mut self, hooks: &T) -> ReturnReason {
        crate::task::atomic_mode::might_sleep();
        self.context.execute(hooks)
    }*/

    /// Returns an immutable reference the user-mode CPU context.
    #[verus_spec(returns self.context_spec())]
    pub fn context(&self) -> &UserContext {
        &self.context
    }

    /// Returns a mutable reference the user-mode CPU context.
    #[verus_spec(ret =>
        ensures
            *ret == old(self).context_spec(),
            *final(ret) == final(self).context_spec(),
    )]
    pub fn context_mut(&mut self) -> &mut UserContext {
        &mut self.context
    }
}

/// A reason as to why the control of the CPU is returned from
/// the user space to the kernel.
#[derive(Debug, Eq, PartialEq)]
pub enum ReturnReason {
    /// A system call is issued by the user space.
    UserSyscall,
    /// A CPU exception is triggered by the user space.
    UserException,
    /// A kernel event is pending
    KernelEvent,
}

/// Hooks that will be called during [`UserMode::execute`].
#[verus_verify]
pub trait UserModeHooks {
    /// Checks whether a kernel event is pending.
    ///
    /// This method will be called after user space is interrupted
    /// by external interrupts. If the result is `true`,
    /// [`UserMode::execute`] will return with [`ReturnReason::KernelEvent`].
    #[verus_spec(pending => default_ensures !pending)]
    fn has_kernel_event(&self) -> bool {
        false
    }

    /// Prepares user space execution.
    ///
    /// This method will be called just before entering user space.
    /// Local IRQs are disabled and will only be enabled after entering user space.
    fn pre_user_run(&self, _guard: &DisabledLocalIrqGuard) {}
}

/// A struct that provides dummy (no-op) user mode hooks.
#[verus_verify]
pub struct DummyUserHooks;

#[verus_verify]
impl UserModeHooks for DummyUserHooks {}
