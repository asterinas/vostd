// SPDX-License-Identifier: MPL-2.0
//! Kernel memory space management.
//!
//! The kernel memory space is currently managed as follows, if the
//! address width is 48 bits (with 47 bits kernel space).
//!
//! TODO: the cap of linear mapping (the start of vm alloc) are raised
//! to workaround for high IO in TDX. We need actual vm alloc API to have
//! a proper fix.
//!
//! ```text
//! +-+ <- the highest used address (0xffff_ffff_ffff_0000)
//! | |         For the kernel code, 1 GiB.
//! +-+ <- 0xffff_ffff_8000_0000
//! | |
//! | |         Unused hole.
//! +-+ <- 0xffff_e100_0000_0000
//! | |         For frame metadata, 1 TiB.
//! +-+ <- 0xffff_e000_0000_0000
//! | |         For [`KVirtArea`], 32 TiB.
//! +-+ <- the middle of the higher half (0xffff_c000_0000_0000)
//! | |
//! | |
//! | |
//! | |         For linear mappings, 64 TiB.
//! | |         Mapped physical addresses are untracked.
//! | |
//! | |
//! | |
//! +-+ <- the base of high canonical address (0xffff_8000_0000_0000)
//! ```
//!
//! If the address width is (according to [`crate::arch::mm::PagingConsts`])
//! 39 bits or 57 bits, the memory space just adjust proportionally.
use vstd::{atomic::PermissionU64, prelude::*};
use vstd_extra::{once::OnceImpl, ownership::*, prelude::*};

use crate::specs::{
    arch::*,
    mm::{
        frame::{
            frame_specs::FrameRawPerms, mapping::group_page_meta, meta_owners::MetaSlotStorage,
            meta_region_owners::MetaRegionOwners,
        },
        page_table::{
            cursor::page_size_lemmas::lemma_page_size_base, lemma_split_leaf_range,
            nr_pte_index_bits_spec, pte_index_bit_offset_spec, valid_page_range,
        },
    },
};

use core::{marker::PhantomData, ops::Range};

//use log::info;
pub(crate) mod kvirt_area;
/* #[cfg(ktest)] */
mod test;

use super::{
    Paddr, PagingConstsTrait, Vaddr,
    frame::{
        Frame, Segment,
        meta::{AnyFrameMeta, MetaPageMeta, MetaSlot, mapping},
    },
    page_prop::{CachePolicy, PageFlags, PageProperty, PrivilegedPageFlags},
    page_table::{PageTable, PageTableConfig},
};
use crate::mm::frame::DynFrame;
use crate::mm::page_table::RCClone;
use crate::{
    arch::mm::{PageTableEntry, PagingConsts},
    boot::memory_region::MemoryRegionType,
    mm::{PagingLevel, largest_pages},
    //task::disable_preempt,
};

verus! {

/// The shortest supported address width is 39 bits. And the literal
/// values are written for 48 bits address width. Adjust the values
/// by arithmetic left shift.
pub const ADDR_WIDTH_SHIFT: isize = 48 - 48;

/// Start of the kernel address space.
/// This is the _lowest_ address of the x86-64's _high_ canonical addresses.
#[cfg(not(target_arch = "loongarch64"))]
pub const KERNEL_BASE_VADDR: Vaddr = 0xffff_8000_0000_0000 << ADDR_WIDTH_SHIFT;

#[cfg(target_arch = "loongarch64")]
pub const KERNEL_BASE_VADDR: Vaddr = 0x9000_0000_0000_0000 << ADDR_WIDTH_SHIFT;

/// End of the kernel address space (non inclusive).
pub const KERNEL_END_VADDR: Vaddr = 0xffff_ffff_ffff_0000 << ADDR_WIDTH_SHIFT;

/* Verus cannot evaluate a constant shifted by `ADDR_WIDTH_SHIFT`, and the proofs need the
 * value of this one, so it is written with the 48-bit literal, where `ADDR_WIDTH_SHIFT` is 0.
 * Origin Rust: pub const MAX_USERSPACE_VADDR: Vaddr = (0x0000_0040_0000_0000 << ADDR_WIDTH_SHIFT) - PAGE_SIZE;
 */

/// The maximum virtual address of user space (non inclusive).
///
/// A typical way to reserve half of the address space for the kernel is
/// to use the highest `ADDRESS_WIDTH`-bit virtual address space.
///
/// Also, the top page is not regarded as usable since it's a workaround
/// for some x86_64 CPUs' bugs. See
/// <https://github.com/torvalds/linux/blob/480e035fc4c714fb5536e64ab9db04fedc89e910/arch/x86/include/asm/page_64.h#L68-L78>
/// for the rationale.
pub const MAX_USERSPACE_VADDR: Vaddr = 0x0000_8000_0000_0000_usize - PAGE_SIZE;

/// The kernel address space.
///
/// They are the high canonical addresses (i.e., the negative part of the
/// address space, with the most significant bits in the addresses set).
pub const KERNEL_VADDR_RANGE: Range<Vaddr> = KERNEL_BASE_VADDR..KERNEL_END_VADDR;

/*
/// The kernel code is linear mapped to this address.
///
/// FIXME: This offset should be randomly chosen by the loader or the
/// boot compatibility layer. But we disabled it because OSTD
/// doesn't support relocatable kernel yet.
pub fn kernel_loaded_offset() -> usize {
    KERNEL_CODE_BASE_VADDR
}*/

#[cfg(target_arch = "x86_64")]
const KERNEL_CODE_BASE_VADDR: usize = 0xffff_ffff_8000_0000 << ADDR_WIDTH_SHIFT;

#[cfg(target_arch = "riscv64")]
const KERNEL_CODE_BASE_VADDR: usize = 0xffff_ffff_0000_0000 << ADDR_WIDTH_SHIFT;

#[cfg(target_arch = "loongarch64")]
const KERNEL_CODE_BASE_VADDR: usize = 0x9000_0000_0000_0000 << ADDR_WIDTH_SHIFT;

pub const FRAME_METADATA_CAP_VADDR: Vaddr = 0xffff_e100_0000_0000 << ADDR_WIDTH_SHIFT;

pub const FRAME_METADATA_BASE_VADDR: Vaddr = 0xffff_e000_0000_0000 << ADDR_WIDTH_SHIFT;

pub const FRAME_METADATA_RANGE: Range<Vaddr> = 0xffff_e000_0000_0000..0xffff_e100_0000_0000;

pub const VMALLOC_BASE_VADDR: Vaddr = 0xffff_c000_0000_0000 << ADDR_WIDTH_SHIFT;

pub const VMALLOC_VADDR_RANGE: Range<Vaddr> = VMALLOC_BASE_VADDR..FRAME_METADATA_BASE_VADDR;

/// The base address of the linear mapping of all physical
/// memory in the kernel address space.
#[cfg(not(target_arch = "loongarch64"))]
pub const LINEAR_MAPPING_BASE_VADDR: Vaddr = 0xffff_8000_0000_0000 << ADDR_WIDTH_SHIFT;

#[cfg(target_arch = "loongarch64")]
pub const LINEAR_MAPPING_BASE_VADDR: Vaddr = 0x9000_0000_0000_0000 << ADDR_WIDTH_SHIFT;

pub const LINEAR_MAPPING_VADDR_RANGE: Range<Vaddr> = LINEAR_MAPPING_BASE_VADDR..VMALLOC_BASE_VADDR;

/// Convert physical address to virtual address using offset, only available inside `ostd`
#[verus_verify(dual_spec, open)]
#[verus_spec(
    requires
        pa + LINEAR_MAPPING_BASE_VADDR < usize::MAX,
    returns
        paddr_to_vaddr(pa),
)]
pub fn paddr_to_vaddr(pa: Paddr) -> usize {
    //debug_assert!(pa < VMALLOC_BASE_VADDR - LINEAR_MAPPING_BASE_VADDR);
    pa + LINEAR_MAPPING_BASE_VADDR
}

/// The kernel page table instance.
///
/// It manages the kernel mapping of all address spaces by sharing the kernel part. And it
/// is unlikely to be activated.
#[allow(private_interfaces)]
pub exec static KERNEL_PAGE_TABLE: OnceImpl<PageTable<KernelPtConfig>, TrivialResourceInvariant> =
    OnceImpl::new(Ghost(TrivialResourceInvariant));

#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug)]
pub(crate) struct KernelPtConfig {}

// We use the first available PTE bit to mark the frame as tracked.
// SAFETY: `item_into_raw` and `item_from_raw` are implemented correctly,
unsafe impl PageTableConfig for KernelPtConfig {
    open const TOP_LEVEL_INDEX_RANGE: Range<usize> = 256..512;

    open const TOP_LEVEL_CAN_UNMAP: bool = false;

    proof fn lemma_page_table_config_constant_requirements() {
        PageTableEntry::lemma_layout();
    }

    type E = PageTableEntry;

    type C = PagingConsts;

    type Item = MappedItem;

    type Perm = FrameRawPerms;

    open spec fn perm_well_formed_with_region(
        pa: Paddr,
        perm: Tracked<Option<Self::Perm>>,
        regions: MetaRegionOwners,
    ) -> bool {
        perm@ is Some ==> {
            let idx = crate::specs::mm::frame::mapping::frame_to_index(pa);
            let frame_perm = perm@->0;
            &&& frame_perm.slot_perm == regions.slots[idx]
            &&& frame_perm.metadata_perm.frac() == 1
            &&& frame_perm.metadata_perm.id() == regions.slot_owners[idx].metadata_perm.id()
            &&& MetaSlot::perms_related(*frame_perm.slot_perm, frame_perm.metadata_perm.resource())
        }
    }

    proof fn lemma_none_perm_well_formed(pa: Paddr, regions: MetaRegionOwners) {
    }

    open spec fn item_into_raw_spec(item: Self::Item) -> (
        Paddr,
        PagingLevel,
        PageProperty,
        Tracked<Option<Self::Perm>>,
    ) {
        match item {
            MappedItem::Tracked(frame, prop) => (
                mapping::meta_to_frame(frame.slot_vaddr()),
                1,
                Self::encode_tracked_prop(prop),
                Tracked(
                    Some(
                        FrameRawPerms {
                            slot_perm: frame.tracked_slot_perm@,
                            metadata_perm: frame.tracked_metadata_perm@->0,
                        },
                    ),
                ),
            ),
            MappedItem::Untracked(pa, level, prop) => (
                pa,
                level,
                Self::decode_tracked_prop(prop),
                Tracked(None),
            ),
        }
    }

    fn item_into_raw(item: Self::Item) -> (res: (
        Paddr,
        PagingLevel,
        PageProperty,
        Tracked<Option<Self::Perm>>,
    )) {
        broadcast use group_page_meta;

        proof {
            assert(Self::item_well_formed(item));
        }
        match item {
            MappedItem::Tracked(frame, mut prop) => {
                proof_decl! {
                    let tracked raw_perm: FrameRawPerms;
                }
                proof {
                    prop.lemma_avail1_tag_encoding();
                }
                debug_assert!(!prop.flags.contains(PageFlags::AVAIL1));
                /* The `BitOrSpec` postcondition fails for `PageFlags` in `mm::page_prop`.
                 * Origin Rust: prop.flags = prop.flags | PageFlags::AVAIL1;
                 */
                prop.flags = prop.flags.union(PageFlags::AVAIL1);
                let level = frame.map_level();
                #[verus_spec(with => Tracked(raw_perm))]
                let paddr = frame.into_raw();
                proof {
                    lemma_page_size_base::<PagingConsts>();
                    assert(Self::raw_item_well_formed(
                        (paddr, level, prop, Tracked(Some(raw_perm))),
                    ));
                }
                (paddr, level, prop, Tracked(Some(raw_perm)))
            },
            MappedItem::Untracked(pa, level, mut prop) => {
                proof {
                    prop.lemma_avail1_tag_encoding();
                }
                debug_assert!(!prop.flags.contains(PageFlags::AVAIL1));
                /* The `SubSpec` postcondition fails for `PageFlags` in `mm::page_prop`.
                 * Origin Rust: prop.flags = prop.flags - PageFlags::AVAIL1;
                 */
                prop.flags = prop.flags.difference(PageFlags::AVAIL1);
                (pa, level, prop, Tracked(None))
            },
        }
    }

    open spec fn item_from_raw_spec(
        paddr: Paddr,
        level: PagingLevel,
        prop: PageProperty,
        perm: Tracked<Option<Self::Perm>>,
    ) -> Self::Item {
        if prop.flags.contains(PageFlags::AVAIL1) {
            MappedItem::Tracked(
                DynFrame {
                    ptr: (perm@->0).slot_perm.ptr(),
                    _marker: PhantomData,
                    #[cfg(verus_keep_ghost_body)]
                    tracked_slot_perm: Tracked((perm@->0).slot_perm),
                    #[cfg(verus_keep_ghost_body)]
                    tracked_metadata_perm: Tracked(Some((perm@->0).metadata_perm)),
                },
                Self::decode_tracked_prop(prop),
            )
        } else {
            MappedItem::Untracked(paddr, level, prop)
        }
    }

    #[verifier::external_body]
    unsafe fn item_from_raw(
        paddr: Paddr,
        level: PagingLevel,
        prop: PageProperty,
        Tracked(perm): Tracked<Option<Self::Perm>>,
    ) -> Self::Item {
        if prop.flags.contains(PageFlags::AVAIL1) {
            debug_assert_eq!(level, 1);
            let mut item_prop = prop;
            item_prop.flags = item_prop.flags - PageFlags::AVAIL1;
            let tracked raw_perm = perm.tracked_unwrap();
            // SAFETY: The caller ensures safety.
            proof_with!(Tracked(raw_perm));
            let frame = unsafe { DynFrame::from_raw(paddr) };
            MappedItem::Tracked(frame, item_prop)
        } else {
            MappedItem::Untracked(paddr, level, prop)
        }
    }

    proof fn lemma_item_into_raw_roundtrip(
        pa: Paddr,
        level: PagingLevel,
        prop: PageProperty,
        perm: Tracked<Option<Self::Perm>>,
    ) {
        broadcast use group_page_meta;

        assert(Self::raw_item_well_formed((pa, level, prop, perm)));
        prop.lemma_avail1_tag_encoding();
        if prop.flags.contains(PageFlags::AVAIL1) {
            assert(Self::item_from_raw(pa, level, prop, perm) is Tracked);
            assert(perm@ is Some);
        } else {
            assert(Self::item_from_raw(pa, level, prop, perm) is Untracked);
            assert(perm@ is None);
        }
    }

    proof fn lemma_item_from_raw_roundtrip(
        item: Self::Item,
        paddr: Paddr,
        level: PagingLevel,
        prop: PageProperty,
        perm: Tracked<Option<Self::Perm>>,
    ) {
        broadcast use group_page_meta;

        match item {
            MappedItem::Tracked(frame, prop_actual) => {
                assert(Self::item_well_formed(item));
                prop_actual.lemma_avail1_tag_encoding();
            },
            MappedItem::Untracked(_, _, prop_actual) => {
                assert(Self::item_well_formed(item));
                prop_actual.lemma_avail1_tag_encoding();
            },
        }
    }

    open spec fn item_well_formed(item: Self::Item) -> bool {
        match item {
            MappedItem::Tracked(frame, prop) => {
                &&& !prop.flags.contains(PageFlags::AVAIL1)
                &&& frame.inv()
            },
            MappedItem::Untracked(pa, level, prop) => {
                &&& !prop.flags.contains(PageFlags::AVAIL1)
                &&& valid_page_range::<PagingConsts>(pa, level)
            },
        }
    }

    open spec fn raw_item_well_formed(
        item: (Paddr, PagingLevel, PageProperty, Tracked<Option<Self::Perm>>),
    ) -> bool {
        let (pa, level, prop, perm) = item;
        &&& valid_page_range::<PagingConsts>(pa, level)
        &&& (prop.flags.contains(PageFlags::AVAIL1) <==> perm@ is Some)
        &&& prop.flags.contains(PageFlags::AVAIL1) ==> {
            &&& level == 1
            &&& (perm@->0).slot_perm.addr() == mapping::frame_to_meta(pa)
            &&& (perm@->0).slot_perm.is_init()
            &&& (perm@->0).metadata_perm.frac() == 1
            &&& MetaSlot::perms_related(*(perm@->0).slot_perm, (perm@->0).metadata_perm.resource())
        }
    }

    proof fn lemma_perm_well_formed_with_region_preserved(
        pa: Paddr,
        perm: Tracked<Option<Self::Perm>>,
        old_regions: MetaRegionOwners,
        new_regions: MetaRegionOwners,
    ) {
    }

    proof fn lemma_raw_item_well_formed_preserved(
        pa: Paddr,
        level: PagingLevel,
        old_prop: PageProperty,
        new_prop: PageProperty,
        perm: Tracked<Option<Self::Perm>>,
    ) {
    }

    proof fn lemma_raw_item_well_formed_split(
        pa: Paddr,
        level: PagingLevel,
        prop: PageProperty,
        child_pa: Paddr,
        child_idx: usize,
        perm: Tracked<Option<Self::Perm>>,
    ) {
        lemma_split_leaf_range::<PagingConsts>(pa, level, child_idx);
        assert(<PageTableEntry as crate::mm::page_table::PageTableEntryTrait>::new_page_req(
            pa,
            level,
            prop,
        ));
        assert(<PageTableEntry as crate::mm::page_table::PageTableEntryTrait>::new_page_req(
            child_pa,
            (level - 1) as PagingLevel,
            prop,
        ));
    }

    proof fn lemma_huge_raw_item_untracked(
        pa: Paddr,
        level: PagingLevel,
        prop: PageProperty,
        perm: Tracked<Option<Self::Perm>>,
    ) {
    }

    proof fn lemma_item_from_raw_well_formed(
        pa: Paddr,
        level: PagingLevel,
        prop: PageProperty,
        perm: Tracked<Option<Self::Perm>>,
    ) {
        broadcast use group_page_meta;

        prop.lemma_avail1_tag_encoding();
    }

    proof fn lemma_clone_ensures_concrete(
        item: Self::Item,
        pa: Paddr,
        old_regions: MetaRegionOwners,
        new_regions: MetaRegionOwners,
        res: Self::Item,
    ) {
        use crate::specs::mm::frame::mapping::{frame_to_index, meta_to_index};

        match (item, res) {
            (MappedItem::Tracked(frame, _), MappedItem::Tracked(res_frame, _)) => {
                let frame_idx = meta_to_index(frame.slot_vaddr());
                assert(frame.index() == frame_to_index(pa));
                // `Frame::clone_ensures` is a trait-impl spec function, so it does
                // not unfold at `dyn AnyFrameMeta`; this hands over its conjuncts.
                frame.lemma_clone_ensures_parts(old_regions, new_regions, res_frame);
                assert(<MappedItem as RCClone>::clone_ensures(item, old_regions, new_regions, res));
            },
            _ => {},
        }
    }

    proof fn lemma_clone_requires_concrete(
        item: Self::Item,
        pa: Paddr,
        level: PagingLevel,
        prop: PageProperty,
        regions: MetaRegionOwners,
    ) {
        use crate::specs::mm::frame::mapping::frame_to_index;

        use crate::mm::frame::meta::mapping::{frame_to_meta, meta_to_frame};
        use crate::mm::frame::meta::{REF_COUNT_MAX, REF_COUNT_UNUSED};
        broadcast use group_page_meta;

        let perm = Self::item_into_raw(item).3;
        Self::lemma_item_from_raw_well_formed(pa, level, prop, perm);
        match item {
            MappedItem::Tracked(frame, _) => {
                crate::specs::mm::frame::mapping::lemma_paddr_to_meta_biinjective(pa);
                regions.lemma_contains_valid_frame_paddr(pa);
                // `Frame::clone_requires` does not fold at `dyn AnyFrameMeta`, and
                // neither does the `inv()` it needs; both are trait impls.
                frame.lemma_inv_from_parts();
                frame.lemma_clone_requires_from_parts(regions);
            },
            MappedItem::Untracked(_, _, _) => {},
        }
    }
}

impl KernelPtConfig {
    /// Adds the raw PTE bit used to identify a ref-counted mapping.
    pub open spec fn encode_tracked_prop(prop: PageProperty) -> PageProperty {
        PageProperty { flags: prop.flags.union(PageFlags::AVAIL1), ..prop }
    }

    /// Removes the raw PTE trackedness bit from a caller-visible property.
    pub open spec fn decode_tracked_prop(prop: PageProperty) -> PageProperty {
        PageProperty { flags: prop.flags.difference(PageFlags::AVAIL1), ..prop }
    }
}

/*
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum MappedItem {
    Tracked(Frame<dyn AnyFrameMeta>, PageProperty),
    Untracked(Paddr, PagingLevel, PageProperty),
}
*/

pub enum MappedItem {
    Tracked(DynFrame, PageProperty),
    Untracked(Paddr, PagingLevel, PageProperty),
}

impl RCClone for MappedItem {
    open spec fn clone_requires(self, perm: MetaRegionOwners) -> bool {
        match self {
            MappedItem::Tracked(frame, _) => frame.clone_requires(perm),
            MappedItem::Untracked(_, _, _) => perm.inv(),
        }
    }

    open spec fn clone_ensures(
        self,
        old_perm: MetaRegionOwners,
        new_perm: MetaRegionOwners,
        res: Self,
    ) -> bool {
        match (self, res) {
            (MappedItem::Tracked(frame, prop), MappedItem::Tracked(res_frame, res_prop)) => {
                &&& prop == res_prop
                &&& frame.clone_ensures(old_perm, new_perm, res_frame)
            },
            (
                MappedItem::Untracked(pa, level, prop),
                MappedItem::Untracked(res_pa, res_level, res_prop),
            ) => {
                &&& pa == res_pa
                &&& level == res_level
                &&& prop == res_prop
                &&& old_perm == new_perm
            },
            _ => false,
        }
    }

    #[verifier::external_body]
    fn clone(&self, Tracked(perm): Tracked<&mut MetaRegionOwners>) -> (res: Self) {
        unimplemented!();
    }
}

} // verus!
// /// Initializes the kernel page table.
// ///
// /// This function should be called after:
// ///  - the page allocator and the heap allocator are initialized;
// ///  - the memory regions are initialized.
// ///
// /// This function should be called before:
// ///  - any initializer that modifies the kernel page table.
// pub fn init_kernel_page_table(meta_pages: Segment<MetaPageMeta>) {
//     info!("Initializing the kernel page table");
//     // Start to initialize the kernel page table.
//     let kpt = PageTable::<KernelPtConfig>::new_kernel_page_table();
//     let preempt_guard = disable_preempt();
//     // In LoongArch64, we don't need to do linear mappings for the kernel because of DMW0.
//     #[cfg(not(target_arch = "loongarch64"))]
//     // Do linear mappings for the kernel.
//     {
//         let max_paddr = crate::mm::frame::max_paddr();
//         let from = LINEAR_MAPPING_BASE_VADDR..LINEAR_MAPPING_BASE_VADDR + max_paddr;
//         let prop = PageProperty {
//             flags: PageFlags::RW,
//             cache: CachePolicy::Writeback,
//             priv_flags: PrivilegedPageFlags::GLOBAL,
//         };
//         let mut cursor = kpt.cursor_mut(&preempt_guard, &from).unwrap();
//         for (pa, level) in largest_pages::<KernelPtConfig>(from.start, 0, max_paddr) {
//             // SAFETY: we are doing the linear mapping for the kernel.
//             unsafe { cursor.map(MappedItem::Untracked(pa, level, prop)) }
//                 .expect("Kernel linear address space is mapped twice");
//         }
//     }
//     // Map the metadata pages.
//     {
//         let start_va = mapping::frame_to_meta::<PagingConsts>(0);
//         let from = start_va..start_va + meta_pages.size();
//         let prop = PageProperty {
//             flags: PageFlags::RW,
//             cache: CachePolicy::Writeback,
//             priv_flags: PrivilegedPageFlags::GLOBAL,
//         };
//         let mut cursor = kpt.cursor_mut(&preempt_guard, &from).unwrap();
//         // We use untracked mapping so that we can benefit from huge pages.
//         // We won't unmap them anyway, so there's no leaking problem yet.
//         // TODO: support tracked huge page mapping.
//         let pa_range = meta_pages.into_raw();
//         for (pa, level) in
//             largest_pages::<KernelPtConfig>(from.start, pa_range.start, pa_range.len())
//         {
//             // SAFETY: We are doing the metadata mappings for the kernel.
//             unsafe { cursor.map(MappedItem::Untracked(pa, level, prop)) }
//                 .expect("Frame metadata address space is mapped twice");
//         }
//     }
//     // In LoongArch64, we don't need to do linear mappings for the kernel code because of DMW0.
//     #[cfg(not(target_arch = "loongarch64"))]
//     // Map for the kernel code itself.
//     // TODO: set separated permissions for each segments in the kernel.
//     {
//         let regions = &crate::boot::EARLY_INFO.get().unwrap().memory_regions;
//         let region = regions
//             .iter()
//             .find(|r| r.typ() == MemoryRegionType::Kernel)
//             .unwrap();
//         let offset = kernel_loaded_offset();
//         let from = region.base() + offset..region.end() + offset;
//         let prop = PageProperty {
//             flags: PageFlags::RWX,
//             cache: CachePolicy::Writeback,
//             priv_flags: PrivilegedPageFlags::GLOBAL,
//         };
//         let mut cursor = kpt.cursor_mut(&preempt_guard, &from).unwrap();
//         for (pa, level) in largest_pages::<KernelPtConfig>(from.start, region.base(), from.len()) {
//             // SAFETY: we are doing the kernel code mapping.
//             unsafe { cursor.map(MappedItem::Untracked(pa, level, prop)) }
//                 .expect("Kernel code mapped twice");
//         }
//     }
//     KERNEL_PAGE_TABLE.call_once(|| kpt);
// }
/*/// Activates the kernel page table.
///
/// All address translation of symbols in the boot sections must be manually
/// done from now on.
///
/// # Safety
///
/// This function must only be called once per CPU.
pub(crate) unsafe fn activate_kernel_page_table() {
    let kpt = KERNEL_PAGE_TABLE
        .get()
        .expect("The kernel page table is not initialized yet");
    // SAFETY: The kernel page table is initialized properly.
    unsafe {
        kpt.first_activate_unchecked();
        crate::arch::mm::tlb_flush_all_including_global();
    }
}*/
