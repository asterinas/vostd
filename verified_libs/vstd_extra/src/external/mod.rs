//! Specifications for functions from Rust standard library but not specified in `vstd`.
//!
//! These specifications are determined with careful inspection of the std library source code and documentation, and trusted as TCB.
//! They are subject to change if `vstd` covers more cases in the future.
pub mod acpi;
mod array;
mod bitvec;
pub mod btree;
pub mod c_str;
pub mod cmp;
pub mod convert;
pub mod fmt;
pub mod ilog2;
pub mod int_specs;
#[cfg(target_arch = "x86_64")]
pub mod io_port;
pub mod iter;
pub mod log;
#[cfg(target_arch = "loongarch64")]
pub mod loongarch;
pub mod maybe_uninit;
pub mod nonnull;
pub mod option;
pub mod ptr;
pub mod range;
#[cfg(target_arch = "riscv64")]
pub mod riscv;
pub mod slice;
pub mod smallvec;
pub mod smart_ptr;
pub mod spin;
pub mod str;
#[cfg(target_arch = "x86_64")]
pub mod tdx_guest;
pub mod time;
pub mod uart_16550;
#[cfg(target_arch = "x86_64")]
pub mod uefi;
pub mod uefi_raw;
pub mod vec;
#[cfg(target_arch = "x86_64")]
pub mod x86;
pub mod xmas_elf;
mod zerocopy;

pub use acpi::*;
pub use bitvec::*;
pub use cmp::*;
pub use ilog2::*;
#[cfg(target_arch = "x86_64")]
pub use io_port::*;
pub use iter::*;
#[cfg(target_arch = "loongarch64")]
pub use loongarch::*;
pub use nonnull::*;
pub use ptr::*;
pub use slice::*;
pub use smallvec::*;
pub use smart_ptr::*;
pub use str::*;
pub use time::*;
#[cfg(target_arch = "x86_64")]
pub use x86::*;

use vstd::prelude::*;

verus! {

// TODO: Propose the opaque RefMut declaration to Verus and remove this model once vstd provides it.
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct ExRefMut<'b, T: ?Sized + 'b>(core::cell::RefMut<'b, T>);

pub assume_specification[ core::hint::spin_loop ]()
    opens_invariants none
    no_unwind
;

} // verus!
