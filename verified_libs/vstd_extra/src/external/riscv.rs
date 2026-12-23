// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

use riscv::interrupt::supervisor::Exception;

verus! {

#[verifier::external_type_specification]
pub struct ExException(Exception);

} // verus!
