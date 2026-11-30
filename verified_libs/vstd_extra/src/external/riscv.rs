//! External type specifications for the [`riscv` crate](https://crates.io/crates/riscv)
//! supervisor trap and exception types.
use vstd::prelude::*;

use riscv::interrupt::{
    Trap,
    supervisor::{Exception, Interrupt},
};

verus! {

/// [`riscv::interrupt::Trap`](https://docs.rs/riscv/0.15.0/riscv/interrupt/enum.Trap.html).
#[verifier::external_type_specification]
pub struct ExTrap<I, E>(Trap<I, E>);

/// [`riscv::interrupt::supervisor::Exception`](https://docs.rs/riscv/0.15.0/riscv/interrupt/supervisor/enum.Exception.html).
#[verifier::external_type_specification]
pub struct ExException(Exception);

/// [`riscv::interrupt::supervisor::Interrupt`](https://docs.rs/riscv/0.15.0/riscv/interrupt/supervisor/enum.Interrupt.html).
#[verifier::external_type_specification]
pub struct ExInterrupt(Interrupt);

} // verus!
