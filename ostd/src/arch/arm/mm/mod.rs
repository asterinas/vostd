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
     * Origin Rust: const PTE_SIZE: usize = size_of::<PageTableEntry>();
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

bitflags::bitflags! {
    /// Flags that can be stored on intermediate page table entries.
    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    pub(crate) struct PageTableFlags: u8 {
        /// The first bit available for software use.
        const AVAIL1 = 0b01000000;
        /// The second bit available for software use.
        const AVAIL2 = 0b10000000;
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

/// ARM page-table descriptor exposed as `UserPtConfig`'s `PageTableConfig::E`.
#[verus_verify]
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, Pod)]
pub struct PageTableEntry(usize);

macro_rules! parse_flags {
    ($val:expr, $from:expr, $to:expr) => {
        (($val as usize & $from.bits() as usize) >> ($from.bits() as usize).ilog2()
            << ($to.bits() as usize).ilog2())
    };
}

verus! {

global layout PageTableEntry is size == 8, align == 8;

impl PageTableEntry {
    const PHYS_ADDR_MASK: usize = 0x0000_FFFF_FFFF_F000;

    // AVAIL1 and AVAIL2 occupy bits 6–7 in PageTableFlags and 55–56 in a descriptor.
    const PT_FLAGS_SHIFT: usize = 55 - 6;

    pub(crate) closed spec fn pt_flags_spec(&self) -> PageTableFlags {
        PageTableFlags::from_bits_truncate((self.0 >> Self::PT_FLAGS_SHIFT) as u8)
    }

    #[verifier::when_used_as_spec(pt_flags_spec)]
    pub(crate) fn pt_flags(&self) -> (flags: PageTableFlags)
        returns
            self.pt_flags(),
    {
        PageTableFlags::from_bits_truncate((self.0 >> Self::PT_FLAGS_SHIFT) as u8)
    }

    pub(crate) fn new_pt_with_flags(pa: Paddr, flags: PageTableFlags) -> (entry: Self)
        requires
            pa < CurrentArch::ARCH_MAX_PADDR,
        ensures
            entry.pt_flags() == PageTableFlags::from_bits_truncate(flags.bits()),
            (entry.as_usize() & PteFlags::HIGH_IGN1.bits() != 0) == (flags.bits()
                & PageTableFlags::AVAIL1.bits() != 0),
            (entry.as_usize() & PteFlags::HIGH_IGN2.bits() != 0) == (flags.bits()
                & PageTableFlags::AVAIL2.bits() != 0),
            entry.as_usize() & !(PteFlags::HIGH_IGN1.bits() | PteFlags::HIGH_IGN2.bits())
                == Self::new_pt(pa).as_usize(),
            flags.bits() == 0 ==> entry == Self::new_pt(pa),
    {
        /* VOSTD accepts page offsets, so it checks the upper bound and masks the address
         * before combining it with the descriptor flags.
         * Origin Rust: debug_assert_eq!(paddr & !Self::PHYS_ADDR_MASK, 0,
         *     "page table physical address contains invalid bits");
         * Self(paddr | flags)
         */
        debug_assert!(pa < CurrentArch::ARCH_MAX_PADDR);
        let bits = flags.bits() & PageTableFlags::all().bits();
        let raw = (pa & Self::PHYS_ADDR_MASK) | PteFlags::VALID.bits() | PteFlags::NON_HUGE.bits()
            | ((bits as usize) << Self::PT_FLAGS_SHIFT);
        proof {
            assert(PteFlags::VALID.bits() == 1 && PteFlags::NON_HUGE.bits() == 2
                && PteFlags::HIGH_IGN1.bits() == 0x0080_0000_0000_0000usize
                && PteFlags::HIGH_IGN2.bits() == 0x0100_0000_0000_0000usize
                && PageTableFlags::AVAIL1.bits() == 0x40u8 && PageTableFlags::AVAIL2.bits()
                == 0x80u8 && PteFlags::HIGH_IGN1.bits() | PteFlags::HIGH_IGN2.bits()
                == 0x0180_0000_0000_0000usize && PageTableFlags::all().bits() == 0xc0u8)
                by (compute_only);
            let input = flags.bits();
            let base = Self::new_pt(pa).as_usize();
            assert(((raw >> Self::PT_FLAGS_SHIFT) as u8 & 0xc0u8) == bits && raw
                & !0x0180_0000_0000_0000usize == base && ((raw & 0x0080_0000_0000_0000usize != 0)
                == (input & 0x40u8 != 0)) && ((raw & 0x0100_0000_0000_0000usize != 0) == (input
                & 0x80u8 != 0)) && (input == 0 ==> raw == base)) by (bit_vector)
                requires
                    base == (pa & Self::PHYS_ADDR_MASK) | 1usize | 2usize,
                    raw == base | ((bits as usize) << Self::PT_FLAGS_SHIFT),
                    bits == input & 0xc0u8,
            ;
            PageTableFlags::lemma_eq_from_bits(
                Self(raw).pt_flags(),
                PageTableFlags::from_bits_truncate(input),
            );
        }
        Self(raw)
    }

    pub proof fn lemma_layout()
        ensures
            size_of::<Self>() == 8,
            align_of::<Self>() == 8,
            size_of::<Self>() % align_of::<Self>() == 0,
    {
        broadcast use VERUS_layout_of_PageTableEntry;

    }
}

} // verus!
// These helpers share the bit conversions from Asterinas's new_page and prop
// between the executable methods and their Verus specifications.
// VOSTD carries AVAIL1 in PageFlags. Upstream carries the same software bit
// in PrivilegedPageFlags. Both representations store it in HIGH_IGN1.
#[verus_verify(dual_spec)]
#[verus_spec(returns encode_page(paddr, level, f, p, device))]
fn encode_page(paddr: Paddr, level: PagingLevel, f: u8, p: u8, device: bool) -> usize {
    proof_decl! { lemma_flag_masks(); }
    let xn = if p & PrivFlags::USER.bits() != 0 {
        PteFlags::NO_EXECUTE_KERN.bits() | parse_flags!(!f, PageFlags::X, PteFlags::NO_EXECUTE_USER)
    } else {
        PteFlags::NO_EXECUTE_USER.bits() | parse_flags!(!f, PageFlags::X, PteFlags::NO_EXECUTE_KERN)
    };
    (paddr & PageTableEntry::PHYS_ADDR_MASK)
        | (if level == 1 {
            PteFlags::NON_HUGE.bits()
        } else {
            0
        })
        | (if device {
            PteFlags::ATTR_DEVICE.bits()
        } else {
            0
        })
        | PteFlags::ACCESSED.bits()
        | PteFlags::SH_INNER.bits()
        | xn
        | parse_flags!(f, PageFlags::R, PteFlags::VALID)
        | parse_flags!(!f, PageFlags::W, PteFlags::NO_WRITE)
        | parse_flags!(f, PageFlags::DIRTY, PteFlags::DIRTY)
        | parse_flags!(p, PrivFlags::USER, PteFlags::USER)
        | parse_flags!(!p, PrivFlags::GLOBAL, PteFlags::NON_GLOBAL)
        | parse_flags!(f, PageFlags::AVAIL1, PteFlags::HIGH_IGN1)
        | parse_flags!(f, PageFlags::AVAIL2, PteFlags::HIGH_IGN2)
}

#[verus_verify(dual_spec)]
#[verus_spec(returns decode_flags(raw))]
fn decode_flags(raw: usize) -> u8 {
    proof_decl! { lemma_flag_masks(); }
    let x = if raw & PteFlags::USER.bits() != 0 {
        parse_flags!(!raw, PteFlags::NO_EXECUTE_USER, PageFlags::X)
    } else {
        parse_flags!(!raw, PteFlags::NO_EXECUTE_KERN, PageFlags::X)
    };
    (parse_flags!(raw, PteFlags::VALID, PageFlags::R)
        | parse_flags!(!raw, PteFlags::NO_WRITE, PageFlags::W)
        | parse_flags!(raw, PteFlags::ACCESSED, PageFlags::ACCESSED)
        | parse_flags!(raw, PteFlags::DIRTY, PageFlags::DIRTY)
        | parse_flags!(raw, PteFlags::HIGH_IGN1, PageFlags::AVAIL1)
        | parse_flags!(raw, PteFlags::HIGH_IGN2, PageFlags::AVAIL2)
        | x) as u8
}

#[verus_verify(dual_spec)]
#[verus_spec(returns decode_priv_flags(raw))]
fn decode_priv_flags(raw: usize) -> u8 {
    proof_decl! { lemma_flag_masks(); }
    (parse_flags!(raw, PteFlags::USER, PrivFlags::USER)
        | parse_flags!(!raw, PteFlags::NON_GLOBAL, PrivFlags::GLOBAL)) as u8
}

verus! {

impl PodOnce for PageTableEntry {

}

// Asterinas converts to and from PteScalar through PteTrait::{from_repr, to_repr}.
// PageTableEntryTrait exposes construction, presence, leaf status and properties separately.
impl PageTableEntryTrait for PageTableEntry {
    closed spec fn new_absent_spec() -> Self {
        Self(0)
    }

    fn new_absent() -> Self {
        assert(Self(0).paddr() == 0 && !Self(0).is_present()) by (compute_only);
        Self(0)
    }

    closed spec fn is_present_spec(&self) -> bool {
        self.0 & PteFlags::VALID.bits() != 0 || self.0 & PteFlags::SH_INNER.bits() != 0
    }

    fn is_present(&self) -> bool {
        self.0 & PteFlags::VALID.bits() != 0 || self.0 & PteFlags::SH_INNER.bits() != 0
    }

    closed spec fn new_page_spec(pa: Paddr, level: PagingLevel, prop: PageProperty) -> Self {
        Self(
            encode_page(
                pa,
                level,
                prop.flags.bits(),
                prop.priv_flags.bits(),
                prop.cache is Uncacheable,
            ),
        )
    }

    // ARM sets ACCESSED to prevent an access flag fault. Callers must include it
    // so that new_page(..., prop).prop() returns the original prop.
    open spec fn new_page_req(_pa: Paddr, _level: PagingLevel, prop: PageProperty) -> bool {
        &&& prop.inv()
        &&& prop.flags.bits() & PageFlags::ACCESSED.bits() != 0
        &&& (prop.cache is Uncacheable || prop.cache is Writeback)
    }

    fn new_page(pa: Paddr, level: PagingLevel, prop: PageProperty) -> Self {
        /* VOSTD accepts page offsets, so it checks the upper bound and masks the address
         * before combining it with the descriptor flags.
         * Origin Rust: debug_assert_eq!(paddr & !Self::PHYS_ADDR_MASK, 0,
         *     "page physical address contains invalid bits");
         * Self(paddr | flags)
         */
        debug_assert!(pa < CurrentArch::ARCH_MAX_PADDR);
        proof {
            lemma_page(pa, level, prop);
            lemma_address(pa);
        }
        let device = match prop.cache {
            CachePolicy::Writeback => false,
            CachePolicy::Uncacheable => true,
            _ => panic!("unsupported cache policy"),
        };
        Self(encode_page(pa, level, prop.flags.bits(), prop.priv_flags.bits(), device))
    }

    closed spec fn new_pt_spec(pa: Paddr) -> Self {
        Self((pa & Self::PHYS_ADDR_MASK) | PteFlags::VALID.bits() | PteFlags::NON_HUGE.bits())
    }

    // A child table created through the legacy interface has no software flags.
    fn new_pt(pa: Paddr) -> Self {
        proof {
            lemma_pt(pa);
            lemma_address(pa);
        }
        Self::new_pt_with_flags(pa, PageTableFlags::empty())
    }

    closed spec fn paddr_spec(&self) -> Paddr {
        self.0 & Self::PHYS_ADDR_MASK
    }

    fn paddr(&self) -> Paddr {
        proof {
            lemma_address(self.0);
        }
        self.0 & Self::PHYS_ADDR_MASK
    }

    closed spec fn prop_spec(&self) -> PageProperty {
        PageProperty {
            flags: PageFlags::from_bits(decode_flags(self.0))->0,
            priv_flags: PrivFlags::from_bits(decode_priv_flags(self.0))->0,
            cache: if self.0 & PteFlags::ATTR_DEVICE.bits() != 0 {
                CachePolicy::Uncacheable
            } else {
                CachePolicy::Writeback
            },
        }
    }

    fn prop(&self) -> PageProperty {
        proof {
            lemma_decoded_valid(self.0);
        }
        PageProperty {
            flags: PageFlags::from_bits(decode_flags(self.0)).unwrap(),
            priv_flags: PrivFlags::from_bits(decode_priv_flags(self.0)).unwrap(),
            cache: if self.0 & PteFlags::ATTR_DEVICE.bits() != 0 {
                CachePolicy::Uncacheable
            } else {
                CachePolicy::Writeback
            },
        }
    }

    // set_prop rebuilds a present leaf at the same address. SH_INNER is set on
    // leaf mappings and clear on child-table descriptors. Absent entries are left alone.
    closed spec fn set_prop_req(self, prop: PageProperty) -> bool {
        Self::new_page_req(self.paddr(), 1, prop) && (!self.is_present() || self.0
            & PteFlags::SH_INNER.bits() != 0)
    }

    fn set_prop(&mut self, prop: PageProperty) {
        if self.is_present() {
            let level = if self.0 & PteFlags::NON_HUGE.bits() != 0 {
                1
            } else {
                2
            };
            let pa = self.paddr();
            proof {
                lemma_address(self.0);
                lemma_page(pa, level, prop);
            }
            *self = Self::new_page(pa, level, prop);
        }
    }

    // Above level 1, Asterinas's is_last returns true for a zero entry, but to_repr
    // checks presence first. VOSTD queries is_last directly and requires false for that entry.
    closed spec fn is_last_spec(&self, level: PagingLevel) -> bool {
        level == 1 || (self.is_present() && self.0 & PteFlags::NON_HUGE.bits() == 0)
    }

    fn is_last(&self, level: PagingLevel) -> bool {
        level == 1 || (self.is_present() && self.0 & PteFlags::NON_HUGE.bits() == 0)
    }

    closed spec fn as_usize_spec(self) -> usize {
        self.0
    }

    // Asterinas inherits the raw conversions from PteTrait. Here as_usize and
    // from_usize unwrap and wrap the usize directly, preserving every descriptor bit.
    fn as_usize(self) -> usize {
        self.0
    }

    fn from_usize(raw: usize) -> Self {
        Self(raw)
    }

    proof fn lemma_paddr_is_page_aligned(self) {
        lemma_address(self.0);
    }

    proof fn lemma_page_table_entry_properties() {
        Self::lemma_layout();
        assert(Self(0).paddr() == 0 && !Self(0).is_present()) by (compute_only);
        assert forall|pa: Paddr, level: PagingLevel, prop: PageProperty|
            Self::new_page_req(pa, level, prop) implies {
            let entry = #[trigger] Self::new_page(pa, level, prop);
            &&& entry.is_present()
            &&& entry.is_last(level)
            &&& entry.prop() == prop
            &&& pa < CurrentArch::ARCH_MAX_PADDR ==> entry.paddr() == pa & !((PAGE_SIZE
                - 1) as usize)
            &&& pa < CurrentArch::ARCH_MAX_PADDR && pa % PAGE_SIZE == 0 ==> entry.paddr() == pa
        } by {
            lemma_page(pa, level, prop);
            lemma_address(pa);
        }
        assert forall|pa: Paddr|
            {
                let entry = #[trigger] Self::new_pt(pa);
                &&& entry.is_present()
                &&& entry.paddr() == (pa & Self::PHYS_ADDR_MASK)
                &&& pa < MAX_PADDR ==> entry.paddr() == pa & !((PAGE_SIZE - 1) as usize)
                &&& pa < MAX_PADDR && pa % PAGE_SIZE == 0 ==> entry.paddr() == pa
                &&& forall|l: PagingLevel| l > 1 ==> !entry.is_last(l)
            } by {
            lemma_pt(pa);
            lemma_address(pa);
        }
    }
}

#[verifier::bit_vector]
proof fn lemma_address(raw: usize)
    ensures
        (raw & PageTableEntry::PHYS_ADDR_MASK) % PAGE_SIZE == 0,
        raw & PageTableEntry::PHYS_ADDR_MASK < CurrentArch::ARCH_MAX_PADDR,
        raw < MAX_PADDR ==> raw & PageTableEntry::PHYS_ADDR_MASK < MAX_PADDR,
        raw < CurrentArch::ARCH_MAX_PADDR ==> raw & PageTableEntry::PHYS_ADDR_MASK == raw & !((
        PAGE_SIZE - 1) as usize),
        raw % PAGE_SIZE == 0 ==> raw & !((PAGE_SIZE - 1) as usize) == raw,
{
}

proof fn lemma_pt(pa: usize)
    ensures
        PageTableEntry::new_pt(pa).is_present(),
        PageTableEntry::new_pt(pa).paddr() == (pa & PageTableEntry::PHYS_ADDR_MASK),
        forall|l: PagingLevel| l > 1 ==> !PageTableEntry::new_pt(pa).is_last(l),
{
    assert(PteFlags::VALID.bits() == 1 && PteFlags::NON_HUGE.bits() == 2) by (compute_only);
    let raw = PageTableEntry::new_pt(pa).0;
    assert(raw & 1usize != 0 && raw & 2usize != 0 && raw & PageTableEntry::PHYS_ADDR_MASK == pa
        & PageTableEntry::PHYS_ADDR_MASK) by (bit_vector)
        requires
            raw == (pa & PageTableEntry::PHYS_ADDR_MASK) | 1usize | 2usize,
    ;
}

proof fn lemma_flag_masks()
    ensures
        PteFlags::VALID.bits() == 1,
        (PteFlags::VALID.bits() as usize).ilog2() == 0,
        PteFlags::NON_HUGE.bits() == 2,
        (PteFlags::NON_HUGE.bits() as usize).ilog2() == 1,
        PteFlags::ATTR_DEVICE.bits() == 4,
        (PteFlags::ATTR_DEVICE.bits() as usize).ilog2() == 2,
        PteFlags::USER.bits() == 64,
        (PteFlags::USER.bits() as usize).ilog2() == 6,
        PteFlags::NO_WRITE.bits() == 128,
        (PteFlags::NO_WRITE.bits() as usize).ilog2() == 7,
        PteFlags::ACCESSED.bits() == 1024,
        (PteFlags::ACCESSED.bits() as usize).ilog2() == 10,
        PteFlags::NON_GLOBAL.bits() == 0x800,
        (PteFlags::NON_GLOBAL.bits() as usize).ilog2() == 11,
        PteFlags::DIRTY.bits() == 0x8_0000_0000_0000,
        (PteFlags::DIRTY.bits() as usize).ilog2() == 51,
        PteFlags::NO_EXECUTE_KERN.bits() == 0x20_0000_0000_0000,
        (PteFlags::NO_EXECUTE_KERN.bits() as usize).ilog2() == 53,
        PteFlags::NO_EXECUTE_USER.bits() == 0x40_0000_0000_0000,
        (PteFlags::NO_EXECUTE_USER.bits() as usize).ilog2() == 54,
        PteFlags::HIGH_IGN1.bits() == 0x80_0000_0000_0000,
        (PteFlags::HIGH_IGN1.bits() as usize).ilog2() == 55,
        PteFlags::HIGH_IGN2.bits() == 0x100_0000_0000_0000,
        (PteFlags::HIGH_IGN2.bits() as usize).ilog2() == 56,
        PageFlags::R.bits() == 1,
        (PageFlags::R.bits() as usize).ilog2() == 0,
        PageFlags::W.bits() == 2,
        (PageFlags::W.bits() as usize).ilog2() == 1,
        PageFlags::X.bits() == 4,
        (PageFlags::X.bits() as usize).ilog2() == 2,
        PageFlags::ACCESSED.bits() == 8,
        (PageFlags::ACCESSED.bits() as usize).ilog2() == 3,
        PageFlags::DIRTY.bits() == 16,
        (PageFlags::DIRTY.bits() as usize).ilog2() == 4,
        PageFlags::AVAIL1.bits() == 64,
        (PageFlags::AVAIL1.bits() as usize).ilog2() == 6,
        PageFlags::AVAIL2.bits() == 128,
        (PageFlags::AVAIL2.bits() as usize).ilog2() == 7,
        PrivFlags::USER.bits() == 1,
        (PrivFlags::USER.bits() as usize).ilog2() == 0,
        PrivFlags::GLOBAL.bits() == 2,
        (PrivFlags::GLOBAL.bits() as usize).ilog2() == 1,
        PteFlags::SH_INNER.bits() == 0x300,
        PageFlags::all().bits() == 0xdf,
        PrivFlags::all().bits() == 3,
{
    broadcast use PageFlags::lemma_consts, PrivFlags::lemma_consts, PteFlags::lemma_consts;

    assert(PteFlags::VALID.bits() == 1) by (compute_only);
    assert(PteFlags::NON_HUGE.bits() == 2) by (compute_only);
    assert(PteFlags::ATTR_DEVICE.bits() == 4) by (compute_only);
    assert(PteFlags::USER.bits() == 64) by (compute_only);
    assert(PteFlags::NO_WRITE.bits() == 128) by (compute_only);
    assert(PteFlags::ACCESSED.bits() == 1024) by (compute_only);
    assert(PteFlags::NON_GLOBAL.bits() == 0x800) by (compute_only);
    assert(PteFlags::DIRTY.bits() == 0x8_0000_0000_0000) by (compute_only);
    assert(PteFlags::NO_EXECUTE_KERN.bits() == 0x20_0000_0000_0000) by (compute_only);
    assert(PteFlags::NO_EXECUTE_USER.bits() == 0x40_0000_0000_0000) by (compute_only);
    assert(PteFlags::HIGH_IGN1.bits() == 0x80_0000_0000_0000) by (compute_only);
    assert(PteFlags::HIGH_IGN2.bits() == 0x100_0000_0000_0000) by (compute_only);
    assert(PteFlags::SH_INNER.bits() == 0x300) by (compute_only);
    lemma2_to64();
    lemma2_to64_rest();
    lemma_usize_pow2_ilog2(0);
    lemma_usize_pow2_ilog2(1);
    lemma_usize_pow2_ilog2(2);
    lemma_usize_pow2_ilog2(3);
    lemma_usize_pow2_ilog2(4);
    lemma_usize_pow2_ilog2(6);
    lemma_usize_pow2_ilog2(7);
    lemma_usize_pow2_ilog2(10);
    lemma_usize_pow2_ilog2(11);
    lemma_usize_pow2_ilog2(51);
    lemma_usize_pow2_ilog2(53);
    lemma_usize_pow2_ilog2(54);
    lemma_usize_pow2_ilog2(55);
    lemma_usize_pow2_ilog2(56);
    assert((0u8 | 0x1u8 | 0x2u8 | 0x4u8 | 0x3u8 | 0x5u8 | 0x7u8 | 0x8u8 | 0x10u8 | 0x40u8 | 0x80u8)
        == 0xdfu8) by (bit_vector);
    assert((0u8 | 0x1u8 | 0x2u8 | 0u8) == 0x3u8) by (bit_vector);
}

spec fn encode_page_bits(paddr: Paddr, level: PagingLevel, f: u8, p: u8, device: bool) -> usize {
    let xn = if p & 0x1u8 != 0 {
        0x20_0000_0000_0000usize | ((!f as usize & 0x4usize) >> 2 << 54)
    } else {
        0x40_0000_0000_0000usize | ((!f as usize & 0x4usize) >> 2 << 53)
    };
    (paddr & PageTableEntry::PHYS_ADDR_MASK) | (if level == 1 {
        0x2usize
    } else {
        0
    }) | (if device {
        0x4usize
    } else {
        0
    }) | 0x400usize | 0x300usize | xn | ((f as usize & 0x1usize) >> 0 << 0) | ((!f as usize
        & 0x2usize) >> 1 << 7) | ((f as usize & 0x10usize) >> 4 << 51) | ((p as usize & 0x1usize)
        >> 0 << 6) | ((!p as usize & 0x2usize) >> 1 << 11) | ((f as usize & 0x40usize) >> 6 << 55)
        | ((f as usize & 0x80usize) >> 7 << 56)
}

spec fn decode_flags_bits(raw: usize) -> u8 {
    let x = if raw & 0x40usize != 0 {
        ((!raw as usize & 0x40_0000_0000_0000usize) >> 54 << 2)
    } else {
        ((!raw as usize & 0x20_0000_0000_0000usize) >> 53 << 2)
    };
    (((raw as usize & 0x1usize) >> 0 << 0) | ((!raw as usize & 0x80usize) >> 7 << 1) | ((
    raw as usize & 0x400usize) >> 10 << 3) | ((raw as usize & 0x8_0000_0000_0000usize) >> 51 << 4)
        | ((raw as usize & 0x80_0000_0000_0000usize) >> 55 << 6) | ((raw as usize
        & 0x100_0000_0000_0000usize) >> 56 << 7) | x) as u8
}

spec fn decode_priv_flags_bits(raw: usize) -> u8 {
    (((raw as usize & 0x40usize) >> 6 << 0) | ((!raw as usize & 0x800usize) >> 11 << 1)) as u8
}

proof fn lemma_decoded_valid(raw: usize)
    ensures
        decode_flags(raw) & PageFlags::all().bits() == decode_flags(raw),
        decode_priv_flags(raw) & PrivFlags::all().bits() == decode_priv_flags(raw),
{
    lemma_flag_masks();
    assert(decode_flags_bits(raw) & 0xdfu8 == decode_flags_bits(raw)) by (bit_vector);
    assert(decode_priv_flags_bits(raw) & 3u8 == decode_priv_flags_bits(raw)) by (bit_vector);

}

proof fn lemma_page(pa: usize, level: PagingLevel, prop: PageProperty)
    requires
        PageTableEntry::new_page_req(pa, level, prop),
    ensures
        ({
            let entry = PageTableEntry::new_page(pa, level, prop);
            &&& entry.prop() == prop
            &&& entry.paddr() == (pa & PageTableEntry::PHYS_ADDR_MASK)
            &&& entry.is_present()
            &&& (entry.0 & PteFlags::NON_HUGE.bits() == 0) == (level != 1)
            &&& entry.is_last(level)
        }),
{
    let f = prop.flags.bits();
    let p = prop.priv_flags.bits();
    let device = prop.cache is Uncacheable;
    let raw = encode_page(pa, level, f, p, device);
    lemma_flag_masks();
    assert(decode_flags_bits(raw) == f && decode_priv_flags_bits(raw) == p && raw
        & PageTableEntry::PHYS_ADDR_MASK == pa & PageTableEntry::PHYS_ADDR_MASK && raw & 0x300usize
        != 0 && (raw & 2usize == 0) == (level != 1) && (raw & 4usize != 0) == device)
        by (bit_vector)
        requires
            raw == encode_page_bits(pa, level, f, p, device),
            f & 0xdfu8 == f,
            p & 3u8 == p,
            f & 8u8 != 0,
    ;
    PageFlags::lemma_from_bits_bits(f);
    PrivFlags::lemma_from_bits_bits(p);
    PageFlags::lemma_eq_from_bits(PageTableEntry(raw).prop().flags, prop.flags);
    PrivFlags::lemma_eq_from_bits(PageTableEntry(raw).prop().priv_flags, prop.priv_flags);
}

} // verus!
