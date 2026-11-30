// The derive only needs the marker trait. Keep these layout tests independent
// of the Verus toolchain needed to build ostd-pod itself.
pub unsafe trait Pod: Copy {}

unsafe impl Pod for u8 {}
unsafe impl Pod for u32 {}
unsafe impl Pod for u64 {}
unsafe impl<T: Pod, const N: usize> Pod for [T; N] {}
