use ostd_pod_macros::derive;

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
