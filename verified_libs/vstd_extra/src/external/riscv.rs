//! External type specifications for the [`riscv` crate](https://crates.io/crates/riscv)
//! supervisor trap and exception types.
use vstd::prelude::*;

use riscv::interrupt::{
    Trap,
    supervisor::{Exception, Interrupt},
};

verus! {

/// Exposes `riscv::interrupt::Trap` variants to Verus.
#[verifier::external_type_specification]
pub struct ExTrap<I, E>(Trap<I, E>);

/// Exposes `riscv::interrupt::supervisor::Exception` variants to Verus.
#[verifier::external_type_specification]
pub struct ExException(Exception);

/// Exposes `riscv::interrupt::supervisor::Interrupt` variants to Verus.
#[verifier::external_type_specification]
pub struct ExInterrupt(Interrupt);

} // verus!
