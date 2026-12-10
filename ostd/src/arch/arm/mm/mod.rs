// SPDX-License-Identifier: MPL-2.0
use vstd::{arithmetic::power2::*, prelude::*};
use vstd_extra::{external::ilog2::*, ownership::Inv};

use crate::{
    mm::MAX_NR_LEVELS,
    specs::arch::{ArchAddressSpaceModel, CurrentArch, valid_frame_paddr},
};

use core::{arch::asm, ops::Range};

pub(crate) use util::{
    __atomic_cmpxchg_fallible, __atomic_load_fallible, __memcpy_fallible, __memset_fallible,
};

use crate::{
    Pod,
    mm::{
        MAX_PADDR, Paddr, PagingConstsTrait, PagingLevel, PodOnce, Vaddr,
        page_prop::{CachePolicy, PageFlags, PageProperty, PrivilegedPageFlags as PrivFlags},
        page_table::PageTableEntryTrait,
    },
};

mod util;

verus! {

/// Size of a base page on AArch64.
pub const PAGE_SIZE: usize = 4096;

/// Size of an AArch64 page-table entry.
pub const PTE_SIZE: usize = 8;

/// Number of entries in an AArch64 page-table node.
pub const NR_ENTRIES: usize = 512;

/// Number of translation levels used by the AArch64 configuration.
pub const NR_LEVELS: usize = 4;

#[derive(Clone, Debug, Default)]
pub struct PagingConsts {}

impl PagingConstsTrait for PagingConsts {
    open const BASE_PAGE_SIZE: usize = 4096;

    open const NR_LEVELS: PagingLevel = 4;

    open const ADDRESS_WIDTH: usize = 48;

    open const VA_SIGN_EXT: bool = true;

    open const HIGHEST_TRANSLATION_LEVEL: PagingLevel = 4;

    /* Verus rejects the size_of call in a trait associated constant initializer.
     * Origin Rust: const PTE_SIZE: usize = core::mem::size_of::<PageTableEntry>();
     */
    open const PTE_SIZE: usize = PTE_SIZE;

    proof fn lemma_paging_consts_requirements() {
        assert(Self::BASE_PAGE_SIZE == 4096) by (compute_only);
        assert(Self::PTE_SIZE == 8) by (compute_only);
        assert(Self::NR_LEVELS <= MAX_NR_LEVELS) by (compute_only);
        lemma_pow2_is_pow2_to64();
        lemma2_to64();

        lemma_usize_pow2_ilog2(12);
        lemma_usize_pow2_ilog2(9);
    }
}

} // verus!
bitflags::bitflags! {
    /// Possible flags for a page table entry.
    #[derive(Clone, Copy, Debug)]
    pub(crate) struct PteFlags: usize {
        /// Specifies whether the mapped frame or page table is valid.
        const VALID           = 1 << 0;
        /// Specifies whether the mapping does not point to a huge frame; this bit must also be set
        /// for all the valid last-level entries.
        const NON_HUGE        = 1 << 1;
        /// Controls whether accesses from userspace (i.e. EL0) are permitted.
        const USER            = 1 << 6;
        /// Controls whether writes to the mapped frames are disallowed.
        const NO_WRITE        = 1 << 7;
        /// Whether the memory area represented by this entry is accessed.
        const ACCESSED        = 1 << 10;
        /// Indicates that the mapping isn't present in all address spaces, so it is flushed from
        /// the TLB on an address space switch.
        const NON_GLOBAL      = 1 << 11;

        /// Whether the memory area represented by this entry is modified.
        const DIRTY           = 1 << 51;
        /// Forbid execute codes on the page from kernel space (i.e. EL1).
        const NO_EXECUTE_KERN = 1 << 53;
        /// Forbid execute codes on the page from userspace (i.e. EL0).
        const NO_EXECUTE_USER = 1 << 54;

        /// Ignored by the hardware. Free to use.
        const HIGH_IGN1       = 1 << 55;
        /// Ignored by the hardware. Free to use.
        const HIGH_IGN2       = 1 << 56;

        // Be careful that the following fields contain multiple bits!
        //
        /// Bit 2-4: Device memory, nGnRnE.
        const ATTR_DEVICE     = 1 << 2;
        /// Bit 8-9: Inner shareability (effective only for Normal memory).
        const SH_INNER        = 3 << 8;
    }
}

const SHARED_ASID: usize = 0;

/// The bit offset of the ASID field in TTBR registers and TLBI operands.
const ASID_SHIFT: u32 = 48;

pub(crate) fn tlb_flush_addr(vaddr: Vaddr) {
    // SAFETY: This invalidates the TLB, which doesn't affect the memory safety.
    unsafe {
        asm!(
            "dsb nshst",
            "tlbi vaae1, {vpn}",
            "dsb nsh",
            "isb",
            vpn = in(reg) vaddr_to_vpn(vaddr),
        );
    }
}

pub(crate) fn tlb_flush_addr_range(range: &Range<Vaddr>) {
    // SAFETY: This invalidates the TLB, which doesn't affect the memory safety.
    unsafe {
        asm!("dsb nshst");
        for vaddr in range.clone().step_by(PAGE_SIZE) {
            asm!("tlbi vaae1, {vpn}", vpn = in(reg) vaddr_to_vpn(vaddr));
        }
        asm!("dsb nsh", "isb");
    }
}

fn vaddr_to_vpn(vaddr: Vaddr) -> usize {
    // Bits 43-0: Bits[55:12] of the virtual address to match.
    (vaddr >> 12) & ((1 << 44) - 1)
}

pub(crate) fn tlb_flush_all_excluding_global() {
    // We use `SHARED_ASID` all the time, so all non-global pages are associated with it.
    //
    // SAFETY: This invalidates the TLB, which doesn't affect the memory safety.
    unsafe {
        asm!("dsb nshst", "tlbi aside1, {asid}", "dsb nsh", "isb", asid = in(reg) SHARED_ASID << ASID_SHIFT)
    };
}

pub(crate) fn tlb_flush_all_including_global() {
    // SAFETY: This invalidates the TLB, which doesn't affect the memory safety.
    unsafe { asm!("dsb nshst", "tlbi vmalle1", "dsb nsh", "isb") };
}

pub(crate) fn can_sync_dma() -> bool {
    true
}

/// # Safety
///
/// The caller must ensure that
///  - the virtual address range and DMA direction correspond correctly to a
///    DMA region;
///  - `can_sync_dma()` is `true`.
pub(crate) unsafe fn sync_dma_range(mut range: Range<Vaddr>, is_from_device: bool) {
    use core::sync::atomic::{AtomicUsize, Ordering};

    static CACHE_LINE_SIZE: AtomicUsize = AtomicUsize::new(0);

    let mut cache_line_size = CACHE_LINE_SIZE.load(Ordering::Relaxed);
    if cache_line_size == 0 {
        let dmin_line = {
            let ctr: usize;
            // SAFETY: It is safe to read the Cache Type Register (CTR).
            unsafe { asm!("mrs {}, ctr_el0", out(reg) ctr) };
            // DminLine, bits [19:16]: Log2 of the number of words in the smallest cache line.
            (ctr >> 16) & 0xf
        };
        // A word contains 4 bytes.
        cache_line_size = 4 << dmin_line;
        assert!(cache_line_size <= PAGE_SIZE);
        CACHE_LINE_SIZE.store(cache_line_size, Ordering::Relaxed);
    }

    // Start at an aligned address, so the following loop can cover every byte in the range.
    range.start &= !(cache_line_size - 1);

    for vaddr in range.step_by(cache_line_size) {
        // Performing cache maintenance operations is required for correctness
        // on systems with non-coherent DMA.
        // SAFETY: The caller ensures that the virtual address range corresponds
        // to a DMA region. So the underlying memory is untyped and the operations
        // are safe to perform.
        unsafe {
            if is_from_device {
                asm!("dc ivac, {}", in(reg) vaddr, options(nostack, preserves_flags));
            } else {
                asm!("dc cvac, {}", in(reg) vaddr, options(nostack, preserves_flags));
            }
        }
    }
}

/// Activates the given root-level page table.
///
/// # Safety
///
/// Changing the root-level page table is unsafe, because it's possible to violate memory safety by
/// changing the page mapping.
pub(crate) unsafe fn activate_page_table(root_paddr: Paddr) {
    debug_assert_eq!(root_paddr >> ASID_SHIFT, 0);
    let ttbr = root_paddr | (SHARED_ASID << ASID_SHIFT);

    // SAFETY: The safety is upheld by the caller.
    unsafe {
        asm!(
            "msr ttbr0_el1, {ttbr}",
            "msr ttbr1_el1, {ttbr}",
            "isb",
            ttbr = in(reg) ttbr,
        );
    }

    // We reuse `SHARED_ASID`, so we need to flush the TLB entries.
    tlb_flush_all_excluding_global();
}

verus! {

pub uninterp spec fn current_page_table_paddr_spec() -> Paddr;

} // verus!
#[verus_verify]
// Verus cannot verify the TTBR0_EL1 read. Register transitions are outside the VM model.
#[verifier::external_body]
#[verifier::when_used_as_spec(current_page_table_paddr_spec)]
#[verus_spec(returns current_page_table_paddr_spec())]
pub fn current_page_table_paddr() -> Paddr {
    let ttbr: usize;
    // SAFETY: It is safe to read the register containing the root-level page table address.
    unsafe {
        asm!(
            "mrs {ttbr}, ttbr0_el1",
            ttbr = out(reg) ttbr,
        );
    }

    debug_assert_eq!(ttbr >> ASID_SHIFT, SHARED_ASID);
    ttbr - (SHARED_ASID << ASID_SHIFT)
}

#[verus_verify]
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, Pod)]
pub struct PageTableEntry(usize);

#[verus_verify]
impl PodOnce for PageTableEntry {}

mod pte;
