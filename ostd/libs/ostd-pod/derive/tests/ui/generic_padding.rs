extern crate self as ostd;
mod support;
use ostd_pod_derive::Pod;
pub use support::Pod;

#[derive(Clone, Copy, Pod)]
#[repr(C)]
struct Generic<T: Copy> {
    a: u8,
    b: T,
}

#[derive(Clone, Copy, Pod)]
#[repr(C)]
struct ConstGeneric<const N: usize> {
    a: [u8; N],
    b: u32,
}

#[derive(Clone, Copy, Pod)]
#[repr(C)]
#[repr(align(16))]
struct Aligned<T: Copy>(T);

#[derive(Clone, Copy, Pod)]
#[repr(C, align(16))]
struct AlignedConst<const N: usize>([u8; N]);

#[derive(Clone, Copy, Pod)]
#[repr(C)]
union GenericUnion<T: Copy> {
    bytes: [u8; 8],
    value: T,
}

fn main() {}
