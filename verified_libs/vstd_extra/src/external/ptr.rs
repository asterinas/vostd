use core::marker::PointeeSized;
use vstd::{
    prelude::*,
    raw_ptr::{MemContents, PointsTo, PtrData, ptr_mut_from_data},
};

verus! {

pub assume_specification<T: PointeeSized>[ <*const T>::map_addr ](
    ptr: *const T,
    f: impl FnOnce(usize) -> usize,
) -> (ret: *const T)
    requires
        f.requires((ptr@.addr,)),
    ensures
        ret@.metadata == ptr@.metadata,
        ret@.provenance == ptr@.provenance,
        f.ensures((ptr@.addr,), ret@.addr),
;

pub assume_specification<T: PointeeSized>[ <*mut T>::map_addr ](
    ptr: *mut T,
    f: impl FnOnce(usize) -> usize,
) -> (ret: *mut T)
    requires
        f.requires((ptr@.addr,)),
    ensures
        ret@.metadata == ptr@.metadata,
        ret@.provenance == ptr@.provenance,
        f.ensures((ptr@.addr,), ret@.addr),
;

#[verifier::inline]
pub open spec fn ptr_cast_spec<T: PointeeSized, U>(ptr: *const T) -> *const U {
    ptr as *const U
}

#[verifier::inline]
pub open spec fn ptr_mut_cast_spec<T: PointeeSized, U>(ptr: *mut T) -> *mut U {
    ptr as *mut U
}

#[verifier::inline]
pub open spec fn ptr_mut_cast_const_spec<T: PointeeSized>(ptr: *mut T) -> *const T {
    ptr as *const T
}

#[verifier::inline]
pub open spec fn ptr_cast_mut_spec<T: PointeeSized>(ptr: *const T) -> *mut T {
    ptr as *mut T
}

#[verifier::inline]
pub open spec fn ptr_is_null_spec<T: PointeeSized>(ptr: *const T) -> bool {
    ptr.addr() == 0
}

#[verifier::inline]
pub open spec fn ptr_mut_is_null_spec<T: PointeeSized>(ptr: *mut T) -> bool {
    ptr.addr() == 0
}

#[verifier::when_used_as_spec(ptr_cast_spec)]
pub assume_specification<T: PointeeSized, U>[ <*const T>::cast::<U> ](ptr: *const T) -> *const U
    returns
        ptr as *const U,
    opens_invariants none
    no_unwind
;

#[verifier::when_used_as_spec(ptr_mut_cast_spec)]
pub assume_specification<T: PointeeSized, U>[ <*mut T>::cast::<U> ](ptr: *mut T) -> *mut U
    returns
        ptr as *mut U,
    opens_invariants none
    no_unwind
;

#[verifier::when_used_as_spec(ptr_mut_cast_const_spec)]
pub assume_specification<T: PointeeSized>[ <*mut T>::cast_const ](ptr: *mut T) -> *const T
    returns
        ptr as *const T,
    opens_invariants none
    no_unwind
;

#[verifier::when_used_as_spec(ptr_cast_mut_spec)]
pub assume_specification<T: PointeeSized>[ <*const T>::cast_mut ](ptr: *const T) -> *mut T
    returns
        ptr as *mut T,
    opens_invariants none
    no_unwind
;

/// [<*const T>::is_null](https://doc.rust-lang.org/std/primitive.pointer.html#method.is_null) only checks the raw data pointer.
#[verifier::when_used_as_spec(ptr_is_null_spec)]
pub assume_specification<T: PointeeSized>[ <*const T>::is_null ](ptr: *const T) -> bool
    returns
        ptr.addr() == 0,
    opens_invariants none
    no_unwind
;

/// [<*mut T>::is_null](https://doc.rust-lang.org/std/primitive.pointer.html#method.is_null-1) only checks the raw data pointer.
#[verifier::when_used_as_spec(ptr_mut_is_null_spec)]
pub assume_specification<T: PointeeSized>[ <*mut T>::is_null ](ptr: *mut T) -> bool
    returns
        ptr.addr() == 0,
    opens_invariants none
    no_unwind
;

/// [`<*mut T>::is_aligned`](https://doc.rust-lang.org/std/primitive.pointer.html#method.is_aligned-1)
pub assume_specification<T>[ <*mut T>::is_aligned ](ptr: *mut T) -> bool
    returns
        ptr.addr() % align_of::<T>() == 0,
    opens_invariants none
    no_unwind
;

/// Models wrapping pointer addition.
#[verifier::inline]
pub open spec fn ptr_mut_add_spec<T: PointeeSized + Sized>(p: *mut T, count: usize) -> *mut T {
    ptr_mut_from_data(
        PtrData::<T> {
            addr: ((p.addr() + count * size_of::<T>()) % (usize::MAX as int + 1)) as usize,
            ..p@
        },
    )
}

} // verus!
trait VolatileAccess: Sized {
    unsafe fn read(ptr: *const Self) -> Self;
    unsafe fn write(ptr: *mut Self, value: Self);
}

impl<T> VolatileAccess for T {
    default unsafe fn read(ptr: *const T) -> T {
        // SAFETY: the caller upholds read_volatile's requirements.
        unsafe { core::ptr::read_volatile(ptr) }
    }

    default unsafe fn write(ptr: *mut T, value: T) {
        // SAFETY: the caller upholds write_volatile's requirements.
        unsafe { core::ptr::write_volatile(ptr, value) }
    }
}

#[cfg(target_arch = "x86_64")]
#[repr(transparent)]
#[verus_verify]
struct X86Mmio<T>(T);

#[cfg(target_arch = "x86_64")]
impl<T> VolatileAccess for X86Mmio<T> {
    unsafe fn read(ptr: *const Self) -> Self {
        let ptr = ptr.cast::<T>();
        Self(unsafe { read_x86_mmio_raw(ptr) })
    }

    unsafe fn write(ptr: *mut Self, value: Self) {
        let ptr = ptr.cast::<T>();
        unsafe { write_x86_mmio_raw(ptr, value.0) }
    }
}

#[cfg(target_arch = "x86_64")]
unsafe fn read_x86_mmio_raw<T>(ptr: *const T) -> T {
    debug_assert!(ptr.is_aligned());
    let mut val: u64 = 0;

    // SAFETY: The caller guarantees `ptr` is valid for reads.
    unsafe {
        // EFFICIENCY: The match should be optimized out for release builds.
        //
        // This match is resolved at compile-time via monomorphization.
        // Since `size_of::<T>()` is a constant for each concrete instance of this
        // function, the compiler eliminates the branch and only emits the
        // `MOV` instruction for the matching size.
        match size_of::<T>() {
            1 => {
                core::arch::asm!("mov {0:l}, [{1}]", out(reg) val, in(reg) ptr, options(nostack, readonly, preserves_flags))
            }
            2 => {
                core::arch::asm!("mov {0:x}, [{1}]", out(reg) val, in(reg) ptr, options(nostack, readonly, preserves_flags))
            }
            4 => {
                core::arch::asm!("mov {0:e}, [{1}]", out(reg) val, in(reg) ptr, options(nostack, readonly, preserves_flags))
            }
            8 => {
                core::arch::asm!("mov {0}, [{1}]", out(reg) val, in(reg) ptr, options(nostack, readonly, preserves_flags))
            }
            _ => core::hint::unreachable_unchecked(),
        }
        // EFFICIENCY: This should compile to a no-op for release builds.
        // This is because both the source and destination locations fit in a register.
        // So it only _re-interprets_ bits and no copying is needed.
        core::ptr::read((&val as *const u64).cast::<T>())
    }
}

#[cfg(target_arch = "x86_64")]
unsafe fn write_x86_mmio_raw<T>(ptr: *mut T, val: T) {
    debug_assert!(ptr.is_aligned());
    let mut tmp: u64 = 0;

    // SAFETY: The caller guarantees `ptr` is valid for writes.
    unsafe {
        // EFFICIENCY: This should be a no-op for release build.
        // This is because both the source and destination locations fit in a register.
        // So it only _re-interprets_ bits and no copying is needed.
        core::ptr::write((&mut tmp as *mut u64).cast::<T>(), val);

        // EFFICIENCY: The match here has no overhead for release build.
        //
        // This match is resolved at compile-time via monomorphization.
        // Since `size_of::<T>()` is a constant for each concrete instance of this
        // function, the compiler eliminates the branch and only emits the
        // `MOV` instruction for the matching size.
        match size_of::<T>() {
            1 => {
                core::arch::asm!("mov [{0}], {1:l}", in(reg) ptr, in(reg) tmp, options(nostack, preserves_flags))
            }
            2 => {
                core::arch::asm!("mov [{0}], {1:x}", in(reg) ptr, in(reg) tmp, options(nostack, preserves_flags))
            }
            4 => {
                core::arch::asm!("mov [{0}], {1:e}", in(reg) ptr, in(reg) tmp, options(nostack, preserves_flags))
            }
            8 => {
                core::arch::asm!("mov [{0}], {1}", in(reg) ptr, in(reg) tmp, options(nostack, preserves_flags))
            }
            _ => core::hint::unreachable_unchecked(),
        }
    }
}

/// Volatile read with optional Rust allocation permission.
///
/// # Safety
/// Classify the pointer correctly and uphold [`core::ptr::read_volatile`]'s requirements.
#[verus_verify(external_body)]
#[verus_spec(ret =>
    with
        Ghost(is_rust_allocation): Ghost<bool>,
        Tracked(perm): Tracked<Option<&mut PointsTo<T>>>,
    requires
        ptr.addr() % align_of::<T>() == 0,
        is_rust_allocation ==> (perm matches Some(p) && {
            &&& p.ptr() == ptr
            &&& p.is_init()
        }),
        !is_rust_allocation ==> perm is None,
    ensures
        is_rust_allocation ==> (perm matches Some(p) && {
            &&& final(p).ptr() == ptr
            &&& final(p).is_uninit()
            &&& ret == p.value()
        }),
    opens_invariants none
    no_unwind when ptr.addr() % align_of::<T>() == 0
)]
pub unsafe fn read_volatile_wrapper<T>(ptr: *const T) -> T {
    // SAFETY: guaranteed by the caller.
    unsafe { T::read(ptr) }
}

/// Volatile write with optional Rust allocation permission.
///
/// # Safety
/// Classify the pointer correctly and uphold [`core::ptr::write_volatile`]'s requirements.
#[verus_verify(external_body)]
#[verus_spec(
    with
        Ghost(is_rust_allocation): Ghost<bool>,
        Tracked(perm): Tracked<Option<&mut PointsTo<T>>>,
    requires
        ptr.addr() % align_of::<T>() == 0,
        is_rust_allocation ==> (perm matches Some(p) && p.ptr() == ptr),
        !is_rust_allocation ==> perm is None,
    ensures
        is_rust_allocation ==> (perm matches Some(p) && {
            &&& final(p).ptr() == ptr
            &&& final(p).opt_value() == MemContents::Init(value)
        }),
    opens_invariants none
    no_unwind when ptr.addr() % align_of::<T>() == 0
)]
pub unsafe fn write_volatile_wrapper<T>(ptr: *mut T, value: T) {
    // SAFETY: guaranteed by the caller.
    unsafe { T::write(ptr, value) }
}

/// Reads an aligned x86 MMIO register with a single MOV.
///
/// # Safety
/// `T` must have size 1, 2, 4, or 8, and the address must designate a device
/// register on which this read is valid.
#[cfg(target_arch = "x86_64")]
#[verus_spec(requires
    ptr.addr() % align_of::<T>() == 0,
    size_of::<T>() == 1 || size_of::<T>() == 2 || size_of::<T>() == 4 || size_of::<T>() == 8,
)]
pub unsafe fn read_x86_mmio<T>(ptr: *const T) -> T {
    // SAFETY: the caller supplies an aligned, readable device register.
    if align_of::<X86Mmio<T>>() == align_of::<T>() {
        unsafe {
            #[verus_spec(with Ghost(false), Tracked(None))]
            read_volatile_wrapper(ptr.cast::<X86Mmio<T>>())
        }
        .0
    } else {
        unsafe {
            #[verus_spec(with Ghost(false), Tracked(None))]
            read_volatile_wrapper(ptr)
        }
    }
}

/// Writes an aligned x86 MMIO register with a single MOV.
///
/// # Safety
/// `T` must have size 1, 2, 4, or 8, and the address must designate a device
/// register on which this write is valid.
#[cfg(target_arch = "x86_64")]
#[verus_spec(requires
    ptr.addr() % align_of::<T>() == 0,
    size_of::<T>() == 1 || size_of::<T>() == 2 || size_of::<T>() == 4 || size_of::<T>() == 8,
)]
pub unsafe fn write_x86_mmio<T>(ptr: *mut T, value: T) {
    // SAFETY: the caller supplies an aligned, writable device register.
    if align_of::<X86Mmio<T>>() == align_of::<T>() {
        unsafe {
            #[verus_spec(with Ghost(false), Tracked(None))]
            write_volatile_wrapper(ptr.cast::<X86Mmio<T>>(), X86Mmio(value));
        }
    } else {
        unsafe {
            #[verus_spec(with Ghost(false), Tracked(None))]
            write_volatile_wrapper(ptr, value);
        }
    }
}

/// Temporary xAPIC workaround until vstd supports `wrapping_add`. Do not reuse elsewhere.
///
/// # Safety
/// Uphold `pointer::add`'s allocation and arithmetic requirements.
#[verus_verify(external_body)]
#[verus_spec(
    requires
        p.addr() + count * size_of::<T>() <= usize::MAX,
        count * size_of::<T>() <= isize::MAX,
    returns ptr_mut_add_spec(p, count),
    opens_invariants none
    no_unwind when p.addr() + count * size_of::<T>() <= usize::MAX
        && count * size_of::<T>() <= isize::MAX
)]
pub unsafe fn ptr_mut_add<T>(p: *mut T, count: usize) -> *mut T {
    // SAFETY: guaranteed by the caller.
    unsafe { p.add(count) }
}
