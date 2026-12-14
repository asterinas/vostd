//! Opaque LoongArch trap values: `MachineError` has an inaccessible payload type.
//! No constructors, CSR operations, or trap-decoding guarantees are modeled.
use vstd::prelude::*;

use loongArch64::register::estat::{Exception, Trap};

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTrap(Trap);

#[verifier::external_type_specification]
pub struct ExException(Exception);

} // verus!
