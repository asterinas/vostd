// SPDX-License-Identifier: MPL-2.0
//! PCI bus access
use vstd::prelude::*;
use vstd_extra::{ownership::Inv, prelude::nat_align_up};

use core::alloc::Layout;

use align_ext::AlignExt;
/*use fdt::node::FdtNode;*/
use spin::Once;

/*use super::boot::DEVICE_TREE;*/
use crate::{
    Error, bus::pci::PciDeviceLocation, io::IoMem, mm::VmIoOnce,
    prelude::*, /*sync::SpinLock,*/
};

static PCI_IO_MEM: Once<IoMem> = Once::new();

verus! {

/// Whether the PCI MMIO region (`PCI_IO_MEM`) has been initialized.
///
/// Initialization is necessary for successful access; MMIO bounds checks can still fail afterward.
pub(crate) uninterp spec fn pci_io_mem_initialized() -> bool;

} // verus!
pub(crate) fn has_pci_bus() -> bool {
    PCI_IO_MEM.is_completed()
}

#[verus_verify(external_body)]
#[verus_spec(res =>
    ensures
        res is Ok ==> pci_io_mem_initialized(),
        !pci_io_mem_initialized() ==> res == Err(Error::IoError),
)]
pub(crate) fn write32(location: &PciDeviceLocation, offset: u32, value: u32) -> Result<()> {
    PCI_IO_MEM.get().ok_or(Error::IoError)?.write_once(
        (encode_as_address_offset(location) | (offset & 0xfc)) as usize,
        &value,
    )
}

#[verus_verify(external_body)]
#[verus_spec(res =>
    ensures
        res is Ok ==> pci_io_mem_initialized(),
        !pci_io_mem_initialized() ==> res == Err(Error::IoError),
)]
pub(crate) fn read32(location: &PciDeviceLocation, offset: u32) -> Result<u32> {
    PCI_IO_MEM
        .get()
        .ok_or(Error::IoError)?
        .read_once((encode_as_address_offset(location) | (offset & 0xfc)) as usize)
}

/// Encodes the bus, device, and function into an address offset in the PCI MMIO region.
#[verus_verify(dual_spec)]
#[verus_spec(returns encode_as_address_offset(location))]
fn encode_as_address_offset(location: &PciDeviceLocation) -> u32 {
    ((location.bus as u32) << 16)
        | ((location.device as u32) << 11)
        | ((location.function as u32) << 8)
}

/*
pub(crate) fn init() -> Result<()> {
    let pci = DEVICE_TREE
        .get()
        .unwrap()
        .find_node("/pcie")
        .ok_or(Error::IoError)?;

    if !pci
        .compatible()
        .ok_or(Error::IoError)?
        .all()
        .any(|c| c == "pci-host-ecam-generic")
    {
        return Err(Error::IoError);
    }

    let mut reg = pci.reg().ok_or(Error::IoError)?;

    let Some(region) = reg.next() else {
        log::warn!("PCI node should have exactly one `reg` property, but found zero `reg`s");
        return Err(Error::IoError);
    };
    if reg.next().is_some() {
        log::warn!(
            "PCI node should have exactly one `reg` property, but found {} `reg`s",
            reg.count() + 2
        );
        return Err(Error::IoError);
    }

    // Initialize the MMIO allocator
    init_mmio_allocator_from_fdt(&pci);

    PCI_IO_MEM.call_once(|| unsafe {
        IoMem::acquire(
            (region.starting_address as usize)
                ..(region.starting_address as usize + region.size.unwrap()),
        )
        .unwrap()
    });

    Ok(())
}

pub(crate) const MSIX_DEFAULT_MSG_ADDR: u32 = 0x2ff0_0000;

pub(crate) fn construct_remappable_msix_address(remapping_index: u32) -> u32 {
    unimplemented!()
}*/

/// A simple MMIO allocator managing a linear region.
///
/// In loongarch, the starting address of the memory bar of the PCI device
/// needs to be allocated within the specified range
#[expect(dead_code)]
#[verus_verify]
struct MmioAllocator {
    base: Paddr,
    size: Paddr,
    offset: Paddr,
}

verus! {

impl Inv for MmioAllocator {
    closed spec fn inv(self) -> bool {
        self.offset <= self.size && self.base + self.size <= usize::MAX
    }
}

} // verus!
#[expect(dead_code)]
#[verus_verify]
impl MmioAllocator {
    /// Creates a new MMIO allocator with a given base and size.
    #[verus_spec(ret =>
        requires base + size <= usize::MAX,
        ensures ret.inv(),
        returns (Self { base, size, offset: 0 }),
    )]
    const fn new(base: Paddr, size: Paddr) -> Self {
        MmioAllocator {
            base,
            size,
            offset: 0,
        }
    }

    /// Allocates a physical address range with the specified alignment and size.
    #[verus_spec(ret =>
        requires
            old(self).inv(),
            layout.align() >= 2,
            old(self).base + old(self).offset + (layout.align() - 1) <= usize::MAX,
            nat_align_up((old(self).base + old(self).offset) as nat, layout.align() as nat)
                - old(self).base + layout.size() <= usize::MAX,
        ensures
            final(self).inv(),
            match ret {
                Some(addr) => {
                    &&& *final(self) == MmioAllocator { offset: final(self).offset, ..*old(self) }
                    &&& addr % layout.align() == 0
                    &&& old(self).base + old(self).offset <= addr
                    &&& addr == nat_align_up(
                        (old(self).base + old(self).offset) as nat, layout.align() as nat,
                    )
                    &&& final(self).offset == addr - final(self).base + layout.size()
                },
                None => {
                    &&& *final(self) == *old(self)
                    &&& nat_align_up((old(self).base + old(self).offset) as nat,
                        layout.align() as nat) - old(self).base + layout.size() > old(self).size
                },
            },
    )]
    fn allocate(&mut self, layout: Layout) -> Option<Paddr> {
        let align = layout.align();
        let size = layout.size();

        let current = self.base + self.offset;
        let aligned = current.align_up(align);
        let aligned_offset = aligned - self.base;

        if aligned_offset + size > self.size {
            return None;
        }
        self.offset = aligned_offset + size;
        Some(aligned)
    }
}

/*static MMIO_ALLOCATOR: Once<SpinLock<MmioAllocator>> = Once::new();

/// Initializes the MMIO allocator from the PCIe node's "ranges" property.
fn init_mmio_allocator_from_fdt(node: &FdtNode) {
    let ranges = node
        .property("ranges")
        .expect("Missing 'ranges' property in PCIe node");
    let data = ranges.value;

    let entry_size = 7 * 4; // Each entry is 7 x u32 = 28 bytes
    let mut i = 0;

    while i + entry_size <= data.len() {
        let pci_space = u32::from_be_bytes(data[i..i + 4].try_into().unwrap());
        let pci_addr = u64::from_be_bytes(data[i + 4..i + 12].try_into().unwrap());
        let cpu_addr = u64::from_be_bytes(data[i + 12..i + 20].try_into().unwrap());
        let size = u64::from_be_bytes(data[i + 20..i + 28].try_into().unwrap());

        // Only initialize with memory-type region
        if (pci_space >> 24) == 0x2 {
            MMIO_ALLOCATOR
                .call_once(|| SpinLock::new(MmioAllocator::new(cpu_addr as usize, size as usize)));
            break;
        }

        i += entry_size;
    }
}

/// Allocates an MMIO address range using the global allocator.
pub(crate) fn alloc_mmio(layout: Layout) -> Option<Paddr> {
    MMIO_ALLOCATOR.get().unwrap().lock().allocate(layout)
}*/
