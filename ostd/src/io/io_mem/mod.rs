// SPDX-License-Identifier: MPL-2.0
//! I/O memory and its allocator that allocates memory I/O (MMIO) to device drivers.
//!
//! # Verification Design
//! Verification follows the intended exclusive ownership model: Multiple `IoMem` instances should not overlap, and
//! `Clone` and `IoMem::slice` are disabled for insensitive mappings; sensitive mappings allow only unsafe I/O.
use vstd::{arithmetic::power2::is_pow2, prelude::*};
#[cfg(target_arch = "x86_64")]
use vstd_extra::external::ptr::X86MmioValue;

use crate::specs::{
    arch::PAGE_SIZE,
    mm::{io::VmIoOwner, virt_mem::VirtPtr},
};
use crate::util::range_alloc::FreePermit;

mod allocator;

use core::{
    marker::PhantomData,
    ops::{Deref, Range},
};

use align_ext::AlignExt;

pub(crate) use self::allocator::IoMemAllocatorBuilder;
pub(super) use self::allocator::{init, io_mem_allocator_initialized};
use crate::{
    Error,
    mm::{
        FallibleVmRead, FallibleVmWrite, HasPaddr, HasSize, Infallible,
        /*PAGE_SIZE, Paddr, */ PodOnce, VmIo, VmIoOnce, VmReader, VmWriter,
        kspace::kvirt_area::KVirtArea,
        page_prop::{CachePolicy, PageFlags, PageProperty, PrivilegedPageFlags},
    },
    prelude::*,
};

/// A marker type used for [`IoMem`],
/// representing that the underlying MMIO is used for security-sensitive operations.
#[derive(Clone, Debug)]
#[verus_verify]
pub(crate) enum Sensitive {
    // Verus requires an inhabited datatype; the marker is empty after erasure.
    #[cfg(verus_keep_ghost_body)]
    VerusMarker,
}

/// A marker type used for [`IoMem`],
/// representing that the underlying MMIO is used for security-insensitive operations.
#[derive(Clone, Debug)]
#[verus_verify]
pub enum Insensitive {
    // Verus requires an inhabited datatype; the marker is empty after erasure.
    #[cfg(verus_keep_ghost_body)]
    VerusMarker,
}

/// I/O memory.
/* Only sensitive mappings implement Clone to preserve exclusive allocation permissions.
 * Origin Rust: #[derive(Clone, Debug)]
 */
#[derive(Debug)]
#[verus_verify]
pub struct IoMem<SecuritySensitivity = Insensitive> {
    kvirt_area: Arc<KVirtArea>,
    // The actually used range for MMIO is `kvirt_area.start + offset..kvirt_area.start + offset + limit`
    offset: usize,
    limit: usize,
    pa: Paddr,
    phantom: PhantomData<SecuritySensitivity>,
    #[cfg(verus_keep_ghost_body)]
    tracked_perm: Tracked<Option<FreePermit>>,
}

verus! {

#[verus_verify]
impl<SecuritySensitivity> IoMem<SecuritySensitivity> {
    /// Virtual address of the first byte exposed by this mapping.
    pub closed spec fn mapped_start_spec(&self) -> nat {
        self.kvirt_area.range.start as nat + self.offset as nat
    }

    /// Logical offset into the page-aligned mapping.
    pub closed spec fn offset_spec(&self) -> usize {
        self.offset
    }

    /// The allocator-issued permit for the original MMIO range, if present.
    pub closed spec fn allocation_perm(&self) -> Option<FreePermit> {
        self.tracked_perm@
    }
}

} // verus!
#[verus_verify]
impl<SecuritySensitivity> HasPaddr for IoMem<SecuritySensitivity> {
    #[verus_spec(returns IoMem::paddr(self))]
    fn paddr(&self) -> Paddr {
        self.pa
    }
}

#[verus_verify]
impl<SecuritySensitivity> HasSize for IoMem<SecuritySensitivity> {
    #[verus_spec(returns self.length())]
    fn size(&self) -> usize {
        self.limit
    }
}

#[verus_verify]
impl IoMem {
    /// Acquires an `IoMem` instance for the given range.
    #[verifier::external_body]
    #[verus_spec(result =>
        requires
            range.start < range.end <= usize::MAX - (PAGE_SIZE - 1),
            allocator::io_mem_range_registered(range),
            io_mem_allocator_initialized(),
        ensures
            result matches Ok(io_mem) ==> {
                &&& io_mem.paddr() == range.start
                &&& io_mem.length() == range.end - range.start
                &&& io_mem.allocation_perm() matches Some(permit)
                &&& permit.range() == range
            },
    )]
    pub fn acquire(range: Range<Paddr>) -> Result<IoMem> {
        allocator::IO_MEM_ALLOCATOR
            .get()
            .unwrap()
            .acquire(range)
            .ok_or(Error::AccessDenied)
    }
}

#[verus_verify]
impl<SecuritySensitivity> IoMem<SecuritySensitivity> {
    /// Returns the physical address of the I/O memory.
    #[verus_verify(dual_spec)]
    #[verus_spec(returns self.paddr())]
    pub fn paddr(&self) -> Paddr {
        self.pa
    }

    /// Returns the length of the I/O memory region.
    #[verus_verify(dual_spec)]
    #[verus_spec(returns self.length())]
    pub fn length(&self) -> usize {
        self.limit
    }

    /* Exclusive ownership does not allow `slice`
    /// Slices the `IoMem`, returning another `IoMem` representing the subslice.
    ///
    /// # Panics
    ///
    /// This method will panic if the range is empty or out of bounds.
    pub fn slice(&self, range: Range<usize>) -> Self {
        // This ensures `range.start < range.end` and `range.end <= limit`.
        assert!(!range.is_empty() && range.end <= self.limit);

        // We've checked the range is in bounds, so we can construct the new `IoMem` safely.
        Self {
            kvirt_area: self.kvirt_area.clone(),
            offset: self.offset + range.start,
            limit: range.len(),
            pa: self.pa + range.start,
        }
    }
    */

    /// Creates a new `IoMem`.
    ///
    /// # Safety
    ///
    /// - The given physical address range must be in the I/O memory region.
    /// - Reading from or writing to I/O memory regions may have side effects. Those side effects
    ///   must not cause soundness problems (e.g., they must not corrupt the kernel memory).
    #[verifier::external_body]
    #[verus_spec(result =>
        requires
            is_pow2(PAGE_SIZE as int),
            range.start <= range.end <= usize::MAX - (PAGE_SIZE - 1),
        ensures
            result.paddr() == range.start,
            result.length()
                == range.end - range.start,
            result.offset_spec() < PAGE_SIZE,
            result.allocation_perm() is None,
    )]
    pub(crate) unsafe fn new(range: Range<Paddr>, flags: PageFlags, cache: CachePolicy) -> Self {
        let first_page_start = range.start.align_down(PAGE_SIZE);
        let last_page_end = range.end.align_up(PAGE_SIZE);

        let frames_range = first_page_start..last_page_end;
        let area_size = frames_range.len();

        #[cfg(target_arch = "x86_64")]
        let priv_flags = crate::arch::if_tdx_enabled!({
            assert!(
                first_page_start == range.start && last_page_end == range.end,
                "I/O memory is not page aligned, which cannot be unprotected in TDX: {:#x?}..{:#x?}",
                range.start,
                range.end,
            );

            let num_pages = area_size / PAGE_SIZE;
            // SAFETY:
            //  - The range `first_page_start..last_page_end` is always page aligned.
            //  - FIXME: We currently do not limit the I/O memory allocator with the maximum GPA,
            //    so the address range may not fall in the GPA limit.
            //  - FIXME: The I/O memory can be at a high address, so it may not be contained in the
            //    linear mapping.
            //  - The caller guarantees that operations on the I/O memory do not have any side
            //    effects that may cause soundness problems, so the pages can safely be viewed as
            //    untyped memory.
            unsafe { crate::arch::tdx_guest::unprotect_gpa_range(first_page_start, num_pages).unwrap() };

            PrivilegedPageFlags::SHARED
        } else {
            PrivilegedPageFlags::empty()
        });
        #[cfg(not(target_arch = "x86_64"))]
        let priv_flags = PrivilegedPageFlags::empty();

        let prop = PageProperty {
            flags,
            cache,
            priv_flags,
        };

        // SAFETY: The caller of `IoMem::new()` ensures that the given
        // physical address range is I/O memory, so it is safe to map.
        let kva = unsafe { KVirtArea::map_untracked_frames(area_size, 0, frames_range, prop) };

        proof_with! { tracked_perm: Tracked(None) }
        Self {
            kvirt_area: Arc::new(kva),
            offset: range.start - first_page_start,
            limit: range.len(),
            pa: range.start,
            phantom: PhantomData,
        }
    }
}

// For now, we reuse `VmReader` and `VmWriter` to access I/O memory.
//
// Note that I/O memory is not normal typed or untyped memory. Strictly speaking, it is not
// "memory", but rather I/O ports that communicate directly with the hardware. However, this code
// is in OSTD, so we can rely on the implementation details of `VmReader` and `VmWriter`, which we
// know are also suitable for accessing I/O memory.

impl IoMem {
    fn reader(&self) -> VmReader<'_, Infallible> {
        // SAFETY: The constructor of the `IoMem` structure has already ensured the
        // safety of reading from the mapped physical address, and the mapping is valid.
        unsafe {
            VmReader::from_kernel_space(
                /* The verified VM I/O constructor takes a VirtPtr with range metadata.
                 * Origin Rust: (self.kvirt_area.deref().start() + self.offset) as *mut u8,
                 */
                VirtPtr::from_vaddr(self.kvirt_area.deref().start() + self.offset, self.limit),
                self.limit,
            )
        }
    }

    fn writer(&self) -> VmWriter<'_, Infallible> {
        // SAFETY: The constructor of the `IoMem` structure has already ensured the
        // safety of writing to the mapped physical address, and the mapping is valid.
        unsafe {
            VmWriter::from_kernel_space(
                /* The verified VM I/O constructor takes a VirtPtr with range metadata.
                 * Origin Rust: (self.kvirt_area.deref().start() + self.offset) as *mut u8,
                 */
                VirtPtr::from_vaddr(self.kvirt_area.deref().start() + self.offset, self.limit),
                self.limit,
            )
        }
    }
}

verus! {

/* Original Rust: impl VmIo for IoMem { */
impl VmIo<()> for IoMem {
    closed spec fn obeys_vmio_spec() -> bool {
        false
    }

    closed spec fn obeys_vmio_read_spec() -> bool {
        false
    }

    closed spec fn obeys_vmio_write_spec() -> bool {
        false
    }

    open spec fn read_spec(
        self,
        offset: usize,
        old_writer: VmWriter<'_>,
        new_writer: VmWriter<'_>,
        old_writer_own: VmIoOwner,
        new_writer_own: VmIoOwner,
        old_owner: (),
        new_owner: (),
        r: Result<()>,
    ) -> bool {
        false
    }

    open spec fn write_spec(
        self,
        offset: usize,
        old_reader: VmReader<'_>,
        new_reader: VmReader<'_>,
        old_reader_own: VmIoOwner,
        new_reader_own: VmIoOwner,
        old_owner: (),
        new_owner: (),
        r: Result<()>,
    ) -> bool {
        false
    }

    #[verifier::external_body]
    /* Original Rust: fn read(&self, offset: usize, writer: &mut VmWriter) -> Result<()> { */
    fn read(
        &self,
        offset: usize,
        writer: &mut VmWriter,
        Tracked(_writer_own): Tracked<&mut VmIoOwner>,
        Tracked(_owner): Tracked<&mut ()>,
    ) -> Result<()> {
        let offset = offset + self.offset;
        if self.limit.checked_sub(offset).is_none_or(|remain| remain < writer.avail()) {
            return Err(Error::InvalidArgs);
        }
        self.reader().skip(offset).read_fallible(writer).map_err(|(e, _)| e)?;
        debug_assert!(!writer.has_avail());

        Ok(())
    }

    #[verifier::external_body]
    /* Original Rust: fn write(&self, offset: usize, reader: &mut VmReader) -> Result<()> { */
    fn write(
        &self,
        offset: usize,
        reader: &mut VmReader,
        Tracked(_reader_own): Tracked<&mut VmIoOwner>,
        Tracked(_owner): Tracked<&mut ()>,
    ) -> Result<()> {
        let offset = offset + self.offset;
        if self.limit.checked_sub(offset).is_none_or(|remain| remain < reader.remain()) {
            return Err(Error::InvalidArgs);
        }
        self.writer().skip(offset).write_fallible(reader).map_err(|(e, _)| e)?;
        debug_assert!(!reader.has_remain());

        Ok(())
    }
}

impl VmIoOnce for IoMem {
    closed spec fn obeys_vmio_once_read_requires() -> bool {
        false
    }

    closed spec fn obeys_vmio_once_write_requires() -> bool {
        false
    }

    closed spec fn obeys_vmio_once_read_ensures() -> bool {
        false
    }

    closed spec fn obeys_vmio_once_write_ensures() -> bool {
        false
    }

    #[verifier::external_body]
    fn read_once<T: PodOnce>(&self, offset: usize) -> Result<T> {
        self.reader().skip(offset).read_once()
    }

    #[verifier::external_body]
    fn write_once<T: PodOnce>(&self, offset: usize, new_val: &T) -> Result<()> {
        self.writer().skip(offset).write_once(new_val)
    }
}

} // verus!
impl<SecuritySensitivity> Drop for IoMem<SecuritySensitivity> {
    fn drop(&mut self) {
        // TODO: Multiple `IoMem` instances should not overlap, we should refactor the driver code and
        // remove the `Clone` and `IoMem::slice`. After refactoring, the `Drop` can be implemented to recycle
        // the `IoMem`.
    }
}

/* The sensitive mapping shares its Arc, but allocator-issued FreePermit tokens
 * must not be duplicated by Clone.
 * Origin Rust: #[derive(Clone, Debug)]
 */
#[verus_verify]
impl Clone for IoMem<Sensitive> {
    #[verus_spec(ret => ensures
        ret.paddr() == self.paddr(),
        ret.length() == self.length(),
        ret.mapped_start_spec() == self.mapped_start_spec(),
        ret.allocation_perm() is None,
    )]
    fn clone(&self) -> Self {
        proof_with! { tracked_perm: Tracked(None) }
        Self {
            kvirt_area: self.kvirt_area.clone(),
            offset: self.offset,
            limit: self.limit,
            pa: self.pa,
            phantom: PhantomData,
        }
    }
}

#[cfg(target_arch = "x86_64")]
verus! {

#[cfg_attr(target_arch = "loongarch64", expect(unused))]
impl IoMem<Sensitive> {
    /// Reads a value of the `PodOnce` type at the specified offset using one
    /// non-tearing memory load.
    ///
    /// Except that the offset is specified explicitly, the semantics of this
    /// method is the same as [`VmReader::read_once`].
    ///
    /// # Safety
    ///
    /// The caller must ensure that the offset and the read operation is valid,
    /// e.g., follows the specification when used for implementing drivers, does
    /// not cause any out-of-bounds access, and does not cause unsound side
    /// effects (e.g., corrupting the kernel memory).
    /* The x86 MMIO helper requires a register type with a valid raw representation.
     * Origin Rust: pub(crate) unsafe fn read_once<T: PodOnce>(&self, offset: usize) -> T
     */
    pub(crate) unsafe fn read_once<T: PodOnce + X86MmioValue>(&self, offset: usize) -> T
        requires
            size_of::<T>() == 1 || size_of::<T>() == 2 || size_of::<T>() == 4 || size_of::<T>()
                == 8,
            offset + size_of::<T>() <= self.length(),
            self.mapped_start_spec() + offset + size_of::<T>() <= usize::MAX,
            (self.mapped_start_spec() + offset) % (align_of::<T>() as int) == 0,
    {
        debug_assert!(offset + size_of::<T>() <= self.limit);
        proof {
            broadcast use vstd::raw_ptr::axiom_ptr_mut_from_data;

        }
        /* Verus models integer-to-pointer casts through exposed provenance.
         * Origin Rust: let ptr = (self.kvirt_area.deref().start() + self.offset + offset) as *const T;
         */
        let ptr = vstd::raw_ptr::with_exposed_provenance(
            self.kvirt_area.deref().start() + self.offset + offset,
            Tracked(vstd::raw_ptr::IsExposed::null()),
        );
        // SAFETY: The safety of the read operation's semantics is upheld by the caller.
        /* The architecture MMIO routine uses inline assembly outside Verus support.
         * Reuse the existing x86 MMIO boundary for the same single MOV.
         * Origin Rust: unsafe { read_once(ptr) }
         */
        unsafe { vstd_extra::external::ptr::read_x86_mmio(ptr) }
    }

    /// Writes a value of the `PodOnce` type at the specified offset using one
    /// non-tearing memory store.
    ///
    /// Except that the offset is specified explicitly, the semantics of this
    /// method is the same as [`VmWriter::write_once`].
    ///
    /// # Safety
    ///
    /// The caller must ensure that the offset and the write operation is valid,
    /// e.g., follows the specification when used for implementing drivers, does
    /// not cause any out-of-bounds access, and does not cause unsound side
    /// effects (e.g., corrupting the kernel memory).
    /* The x86 MMIO helper requires a padding-free register type.
     * Origin Rust: pub(crate) unsafe fn write_once<T: PodOnce>(&self, offset: usize, value: &T)
     */
    pub(crate) unsafe fn write_once<T: PodOnce + X86MmioValue>(&self, offset: usize, value: &T)
        requires
            size_of::<T>() == 1 || size_of::<T>() == 2 || size_of::<T>() == 4 || size_of::<T>()
                == 8,
            offset + size_of::<T>() <= self.length(),
            self.mapped_start_spec() + offset + size_of::<T>() <= usize::MAX,
            (self.mapped_start_spec() + offset) % (align_of::<T>() as int) == 0,
    {
        debug_assert!(offset + size_of::<T>() <= self.limit);
        proof {
            broadcast use vstd::raw_ptr::axiom_ptr_mut_from_data;

        }
        /* Verus models integer-to-pointer casts through exposed provenance.
         * Origin Rust: let ptr = (self.kvirt_area.deref().start() + self.offset + offset) as *mut T;
         */
        let ptr = vstd::raw_ptr::with_exposed_provenance(
            self.kvirt_area.deref().start() + self.offset + offset,
            Tracked(vstd::raw_ptr::IsExposed::null()),
        );
        // SAFETY: The safety of the write operation's semantics is upheld by the caller.
        /* The architecture MMIO routine uses inline assembly outside Verus support.
         * Reuse the existing x86 MMIO boundary for the same single MOV.
         * Origin Rust: unsafe { write_once(ptr, *value) };
         */
        unsafe { vstd_extra::external::ptr::write_x86_mmio(ptr, *value) };
    }
}

} // verus!
