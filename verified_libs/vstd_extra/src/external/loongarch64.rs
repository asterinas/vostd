//! External specifications for the [`loongArch64` crate](https://crates.io/crates/loongArch64)
//! IOCSR and ECFG register accessors.
use vstd::{prelude::*, std_specs::ops::BitOrSpec};

use core::ops::BitOr;
use loongArch64::{
    iocsr::{iocsr_read_d, iocsr_write_b, iocsr_write_d, iocsr_write_h},
    register::ecfg::{LineBasedInterrupt, set_lie},
};

verus! {

/// [`iocsr_read_d`](https://docs.rs/loongArch64/0.2.6/loongArch64/iocsr/fn.iocsr_read_d.html)
/// returns an unconstrained value.
pub assume_specification[ iocsr_read_d ](reg: usize) -> u64
    opens_invariants none
    no_unwind
;

/// [`iocsr_write_b`](https://docs.rs/loongArch64/0.2.6/loongArch64/iocsr/fn.iocsr_write_b.html).
pub assume_specification[ iocsr_write_b ](reg: usize, value: u8)
    opens_invariants none
    no_unwind
;

/// [`iocsr_write_h`](https://docs.rs/loongArch64/0.2.6/loongArch64/iocsr/fn.iocsr_write_h.html).
pub assume_specification[ iocsr_write_h ](reg: usize, value: u16)
    opens_invariants none
    no_unwind
;

/// [`iocsr_write_d`](https://docs.rs/loongArch64/0.2.6/loongArch64/iocsr/fn.iocsr_write_d.html).
pub assume_specification[ iocsr_write_d ](reg: usize, value: u64)
    opens_invariants none
    no_unwind
;

/// [`LineBasedInterrupt`](https://docs.rs/loongArch64/0.2.6/loongArch64/register/ecfg/struct.LineBasedInterrupt.html).
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExLineBasedInterrupt(LineBasedInterrupt);

pub assume_specification[ LineBasedInterrupt::HWI0 ] -> LineBasedInterrupt
;

pub assume_specification[ LineBasedInterrupt::HWI1 ] -> LineBasedInterrupt
;

pub assume_specification[ LineBasedInterrupt::HWI2 ] -> LineBasedInterrupt
;

pub assume_specification[ LineBasedInterrupt::HWI3 ] -> LineBasedInterrupt
;

pub assume_specification[ LineBasedInterrupt::HWI4 ] -> LineBasedInterrupt
;

pub assume_specification[ LineBasedInterrupt::HWI5 ] -> LineBasedInterrupt
;

pub assume_specification[ LineBasedInterrupt::HWI6 ] -> LineBasedInterrupt
;

pub assume_specification[ LineBasedInterrupt::HWI7 ] -> LineBasedInterrupt
;

/// Bitwise OR on [`LineBasedInterrupt`] flags is total and cannot panic.
/// Stated as an axiom because the orphan rule (E0117) prevents implementing
/// `BitOrSpecImpl` for `LineBasedInterrupt` here.
pub broadcast axiom fn axiom_line_based_interrupt_bitor_req(
    lhs: LineBasedInterrupt,
    rhs: LineBasedInterrupt,
)
    ensures
        #[trigger] <LineBasedInterrupt as BitOrSpec>::bitor_req(lhs, rhs),
;

/// Bitwise OR on [`LineBasedInterrupt`] flags.
pub assume_specification[ <LineBasedInterrupt as BitOr>::bitor ](
    lhs: LineBasedInterrupt,
    rhs: LineBasedInterrupt,
) -> LineBasedInterrupt
;

/// [`set_lie`](https://docs.rs/loongArch64/0.2.6/loongArch64/register/ecfg/fn.set_lie.html).
pub assume_specification[ set_lie ](lie: LineBasedInterrupt)
    opens_invariants none
;

} // verus!
