extern crate self as ostd;
mod support;
use ostd_pod_derive::Pod;
pub use support::Pod;

#[derive(Clone, Copy, Pod)]
#[repr(C)]
struct Interior {
    a: u32,
    b: u64,
}

#[derive(Clone, Copy, Pod)]
#[repr(C)]
struct Tail(u64, u32);

#[derive(Clone, Copy, Pod)]
#[repr(C, align(16))]
struct Aligned(u64);

#[derive(Clone, Copy, Pod)]
#[repr(C, packed(2))]
struct PackedTwo(u8, u32);

fn main() {}
