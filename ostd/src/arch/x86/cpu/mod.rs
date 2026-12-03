// SPDX-License-Identifier: MPL-2.0
//! CPU context & state control and CPU local memory.
use vstd::prelude::*;
use vstd_extra::{once::OnceImpl, resource_invariant::ValueInvariant};

pub mod context;
pub mod cpuid;
pub mod extension;
// pub mod local;

verus! {

/// Concurrent first readers may sample their CPUs in parallel. Every reader
/// returns the value published by the winning CPU.
#[verifier::exec_allows_no_decreases_clause]
fn cached<V, I: ValueInvariant<V>, F: FnOnce() -> V>(cell: &OnceImpl<V, I>, read: F) -> (value: &V)
    requires
        cell.wf(),
        read.requires(()),
        forall|v: V| #[trigger] read.ensures((), v) ==> I::inv(v),
    ensures
        I::inv(*value),
{
    if let Some(value) = cell.get() {
        return value;
    }
    cell.init(read());
    loop
        invariant
            cell.wf(),
    {
        if let Some(value) = cell.get() {
            return value;
        }
        core::hint::spin_loop();
    }
}

} // verus!
