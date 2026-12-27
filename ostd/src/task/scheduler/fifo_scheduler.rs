// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;
use vstd_extra::ownership::Inv;

use alloc::{/* boxed::Box, */ collections::VecDeque, sync::Arc, vec::Vec};

use super::{
    /* EnqueueFlags, */ LocalRunQueue, /* Scheduler, */ UpdateFlags,
    info::CommonSchedInfo,
    /* inject_scheduler, */
};
use crate::{
    /* cpu::{CpuId, PinCurrentCpu, num_cpus}, */
    sync::{PreemptDisabled, SpinLock},
    /* task::{Task, disable_preempt}, */
};

verus! {

/* pub fn init() {
    let fifo_scheduler = Box::new(FifoScheduler::default());
    let scheduler = Box::<FifoScheduler<Task>>::leak(fifo_scheduler);
    inject_scheduler(scheduler);
} */
/// A simple FIFO (First-In-First-Out) task scheduler.
struct FifoScheduler<T: CommonSchedInfo> {
    /// A thread-safe queue to hold tasks waiting to be executed.
    /* Verified SpinLock requires an explicit guardian type parameter.
     * Origin Rust: rq: Vec<SpinLock<FifoRunQueue<T>>>,
     */
    rq: Vec<SpinLock<FifoRunQueue<T>, PreemptDisabled>>,
}

impl<T: CommonSchedInfo> FifoScheduler<T> {
    /// Creates a new instance of `FifoScheduler`.
    fn new(nr_cpus: usize) -> (ret: Self)
        ensures
            ret.rq@.len() == nr_cpus,
    {
        let mut rq = Vec::new();
        for _ in cpus: 0..nr_cpus
            invariant
                rq@.len() == cpus.index(),
        {
            /* Verified SpinLock::new takes ghost/tracked invariant arguments that erase at runtime.
             * Origin Rust: rq.push(SpinLock::new(FifoRunQueue::new()));
             */
            rq.push(SpinLock::new(FifoRunQueue::new(), Ghost(()), Tracked(())));
        }
        Self { rq }
    }/* fn select_cpu(&self) -> CpuId {
        // FIXME: adopt more reasonable policy once we fully enable SMP.
        CpuId::bsp()
    } */

}

/* impl<T: CommonSchedInfo + Send + Sync> Scheduler<T> for FifoScheduler<T> {
    fn enqueue(&self, runnable: Arc<T>, flags: EnqueueFlags) -> Option<CpuId> {
        let (still_in_rq, target_cpu) = {
            let selected_cpu_id = self.select_cpu();

            if let Err(task_cpu_id) = runnable.cpu().set_if_is_none(selected_cpu_id) {
                debug_assert!(flags != EnqueueFlags::Spawn);
                (true, task_cpu_id)
            } else {
                (false, selected_cpu_id)
            }
        };

        let mut rq = self.rq[target_cpu.as_usize()].disable_irq().lock();
        if still_in_rq && let Err(_) = runnable.cpu().set_if_is_none(target_cpu) {
            return None;
        }
        rq.queue.push_back(runnable);

        // All tasks are important. Do not preempt the current task without good reason.
        None
    }

    fn local_rq_with(&self, f: &mut dyn FnMut(&dyn LocalRunQueue<T>)) {
        let preempt_guard = disable_preempt();
        let local_rq: &FifoRunQueue<T> = &self.rq[preempt_guard.current_cpu().as_usize()]
            .disable_irq()
            .lock();
        f(local_rq);
    }

    fn mut_local_rq_with(&self, f: &mut dyn FnMut(&mut dyn LocalRunQueue<T>)) {
        let preempt_guard = disable_preempt();
        let local_rq: &mut FifoRunQueue<T> = &mut self.rq[preempt_guard.current_cpu().as_usize()]
            .disable_irq()
            .lock();
        f(local_rq);
    }
} */

struct FifoRunQueue<T: CommonSchedInfo> {
    current: Option<Arc<T>>,
    queue: VecDeque<Arc<T>>,
}

impl<T: CommonSchedInfo> Inv for FifoRunQueue<T> {
    /// Well-formedness: waiting tasks are unique and disjoint from the current task.
    closed spec fn inv(self) -> bool {
        &&& self.queue@.no_duplicates()
        &&& (self.current matches Some(cur) ==> !self.queue@.contains(cur))
    }
}

impl<T: CommonSchedInfo> FifoRunQueue<T> {
    pub const fn new() -> (ret: Self)
        ensures
            ret.inv(),
            ret.current_spec() is None,
            ret.queue_spec() == Seq::empty(),
    {
        Self { current: None, queue: VecDeque::new() }
    }
}

impl<T: CommonSchedInfo> LocalRunQueue<T> for FifoRunQueue<T> {
    open spec fn inv_spec(&self) -> bool {
        (*self).inv()
    }

    closed spec fn current_spec(&self) -> Option<Arc<T>> {
        self.current
    }

    closed spec fn queue_spec(&self) -> Seq<Arc<T>> {
        self.queue@
    }

    closed spec fn has_next_task(&self) -> bool {
        self.queue_spec().len() > 0
    }

    closed spec fn pick_next_spec(&self) -> Option<(Arc<T>, Seq<Arc<T>>)> {
        if self.queue_spec().len() == 0 {
            None
        } else {
            let tail = self.queue_spec()[1..];
            let rotated = match self.current_spec() {
                Some(previous) => tail.push(previous),
                None => tail,
            };
            Some((self.queue_spec()[0], rotated))
        }
    }

    fn current(&self) -> Option<&Arc<T>> {
        self.current.as_ref()
    }

    /* Avoid `-W unused-qualifications`. Origin Rust: flags: super::UpdateFlags */
    fn update_current(&mut self, flags: UpdateFlags) -> bool
        ensures
            final(self).queue_spec() == old(self).queue_spec(),
        returns
            flags != UpdateFlags::Tick && old(self).queue_spec().len() > 0,
    {
        match flags {
            UpdateFlags::Tick => false,
            UpdateFlags::Wait | UpdateFlags::Yield | UpdateFlags::Exit => !self.queue.is_empty(),
        }
    }

    fn try_pick_next(&mut self) -> (ret: Option<&Arc<T>>)
        ensures
            ret is None <==> old(self).queue_spec().len() == 0,
    {
        let next_task = self.queue.pop_front()?;
        if let Some(prev_task) = self.current.replace(next_task) {
            self.queue.push_back(prev_task);
            proof {
                assert(self.queue@[self.queue@.len() - 1] == prev_task);
            }
        }
        self.current.as_ref()
    }

    /* The public signature lacks the tracked CPU permission needed by set_to_none. */
    #[verus_verify(external_body)]
    fn dequeue_current(&mut self) -> Option<Arc<T>> {
        self.current.take().inspect(|task| task.cpu().set_to_none())
    }
}

} // verus!
/* impl Default for FifoScheduler<Task> {
    fn default() -> Self {
        Self::new(num_cpus())
    }
} */
