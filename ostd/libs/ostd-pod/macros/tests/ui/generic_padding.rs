use ostd_pod::Pod;
use ostd_pod_macros::derive;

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

fn require_pod<T: Pod>() {}
fn main() {
    require_pod::<Generic<u64>>();
    require_pod::<ConstGeneric<1>>();
    require_pod::<Aligned<u64>>();
    require_pod::<AlignedConst<8>>();
    require_pod::<GenericUnion<u32>>();
}
