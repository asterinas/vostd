// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

use crate::Result;

verus! {

pub(crate) ghost enum VmcsAccess {
    Read(u32, Result<usize>),
    Write(u32, usize, Result<()>),
}

pub(crate) tracked struct VmcsTrace {
    pub ghost accesses: Seq<VmcsAccess>,
}

} // verus!
