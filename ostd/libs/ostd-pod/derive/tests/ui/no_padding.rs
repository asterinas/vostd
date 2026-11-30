extern crate self as ostd;
mod support;
use ostd_pod_derive::Pod;
pub use support::Pod;

#[derive(Clone, Copy, Pod)]
#[repr(C)]
struct Explicit {
    a: u32,
    padding: [u8; 4],
    b: u64,
}

#[derive(Clone, Copy, Pod)]
#[repr(C)]
struct Nested(Explicit, [Explicit; 2]);

#[derive(Clone, Copy, Pod)]
#[repr(C, packed)]
struct Packed(u8, u64);

#[derive(Clone, Copy, Pod)]
#[repr(C, align(16))]
struct Aligned([u64; 2]);

#[derive(Clone, Copy, Pod)]
#[repr(C)]
struct Generic<T: Copy>(T);

#[derive(Clone, Copy, Pod)]
#[repr(C)]
struct WithWhere<T>
where
    T: Copy,
{
    value: T,
}

#[derive(Clone, Copy, Pod)]
#[repr(C)]
struct ConstGeneric<const N: usize>([u8; N]);

#[derive(Clone, Copy, Pod)]
#[repr(C)]
union Equal {
    bytes: [u8; 8],
    integer: u64,
}

fn require_pod<T: Pod>() {}

fn main() {
    require_pod::<Explicit>();
    require_pod::<Nested>();
    require_pod::<Packed>();
    require_pod::<Aligned>();
    require_pod::<Generic<u64>>();
    require_pod::<WithWhere<u32>>();
    require_pod::<ConstGeneric<0>>();
    require_pod::<ConstGeneric<7>>();
    require_pod::<Equal>();
}
