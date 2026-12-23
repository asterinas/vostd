//! External specifications for the [`loongArch64` crate](https://crates.io/crates/loongArch64).
use vstd::{prelude::*, std_specs::ops::BitOrSpec};

use core::ops::BitOr;
use loongArch64::{
    iocsr::{iocsr_read_d, iocsr_write_b, iocsr_write_d, iocsr_write_h},
    register::{
        ecfg::{LineBasedInterrupt, set_lie},
        estat::{Exception, Trap},
    },
};

verus! {

/// Opaque LoongArch trap values: `MachineError` has an inaccessible payload type.
/// No constructors, CSR operations, or trap-decoding guarantees are modeled.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTrap(Trap);

#[verifier::external_type_specification]
pub struct ExException(Exception);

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

/// Raw bitmask underlying a [`LineBasedInterrupt`] value.
pub uninterp spec fn line_based_interrupt_bits(lie: LineBasedInterrupt) -> usize;

pub assume_specification[ LineBasedInterrupt::HWI0 ] -> (ret: LineBasedInterrupt)
    ensures
        line_based_interrupt_bits(ret) == (1usize << 2),
;

pub assume_specification[ LineBasedInterrupt::HWI1 ] -> (ret: LineBasedInterrupt)
    ensures
        line_based_interrupt_bits(ret) == (1usize << 3),
;

pub assume_specification[ LineBasedInterrupt::HWI2 ] -> (ret: LineBasedInterrupt)
    ensures
        line_based_interrupt_bits(ret) == (1usize << 4),
;

pub assume_specification[ LineBasedInterrupt::HWI3 ] -> (ret: LineBasedInterrupt)
    ensures
        line_based_interrupt_bits(ret) == (1usize << 5),
;

pub assume_specification[ LineBasedInterrupt::HWI4 ] -> (ret: LineBasedInterrupt)
    ensures
        line_based_interrupt_bits(ret) == (1usize << 6),
;

pub assume_specification[ LineBasedInterrupt::HWI5 ] -> (ret: LineBasedInterrupt)
    ensures
        line_based_interrupt_bits(ret) == (1usize << 7),
;

pub assume_specification[ LineBasedInterrupt::HWI6 ] -> (ret: LineBasedInterrupt)
    ensures
        line_based_interrupt_bits(ret) == (1usize << 8),
;

pub assume_specification[ LineBasedInterrupt::HWI7 ] -> (ret: LineBasedInterrupt)
    ensures
        line_based_interrupt_bits(ret) == (1usize << 9),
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
) -> (ret: LineBasedInterrupt)
    ensures
        line_based_interrupt_bits(ret) == (line_based_interrupt_bits(lhs)
            | line_based_interrupt_bits(rhs)),
;

/// [`set_lie`](https://docs.rs/loongArch64/0.2.6/loongArch64/register/ecfg/fn.set_lie.html).
pub assume_specification[ set_lie ](lie: LineBasedInterrupt)
    requires
        line_based_interrupt_bits(lie) < (1usize << 13),
    opens_invariants none
    no_unwind when line_based_interrupt_bits(lie) < (1usize << 13)
;

} // verus!
