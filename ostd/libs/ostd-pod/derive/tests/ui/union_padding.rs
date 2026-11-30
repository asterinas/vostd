extern crate self as ostd;
mod support;
use ostd_pod_derive::Pod;
pub use support::Pod;

#[derive(Clone, Copy, Pod)]
#[repr(C)]
union Unequal {
    bytes: [u8; 8],
    integer: u32,
}

#[derive(Clone, Copy, Pod)]
#[repr(C, align(16))]
union Aligned {
    bytes: [u8; 8],
    integer: u64,
}

fn main() {}
