// SPDX-License-Identifier: MPL-2.0
// Set this module's log prefix for `ostd::log`.
macro_rules! __log_prefix {
    () => {
        "acpi: "
    };
}

pub(in crate::arch) mod dmar;
pub(in crate::arch) mod remapping;

use vstd::{layout::size_of, prelude::*};
use vstd_extra::external::acpi::{
    AcpiTablesSpec, PhysicalMappingSpec, acpi_tables_from_rsdp_spec, acpi_tables_from_rsdt_spec,
    obeys_acpi_handler_model, rsdp_search_on_bios_spec, valid_acpi_rsdp, valid_acpi_rsdt,
    valid_bios_rsdp_search,
};

use core::{/*num::NonZeroU8,*/ ptr::NonNull};

use acpi::{
    AcpiHandler, AcpiTables,
    /*address::AddressSpace,
    fadt::{Fadt, IaPcBootArchFlags},
    mcfg::Mcfg,*/
    rsdp::Rsdp,
};
use spin::Once;

use crate::{
    boot::{self, BootloaderAcpiArg},
    /*info,*/
    mm::{kspace::LINEAR_MAPPING_BASE_VADDR, paddr_to_vaddr},
    warn,
};

verus! {

/// Reviewed pure-handler instance: [`AcpiMemoryHandler`] is a zero-sized marker struct
/// with value-preserving `Clone`, no interior mutability, and deterministic linear-mapping
/// `map_physical_region` over the boot-time physical memory layout.
pub broadcast axiom fn axiom_acpi_memory_handler_obeys_model()
    ensures
        #[trigger] obeys_acpi_handler_model::<AcpiMemoryHandler>(),
;

/// Whether firmware ACPI tables satisfy the safety and lookup preconditions of [`parse_acpi_tables`].
pub(crate) open spec fn valid_bootloader_acpi_tables(arg: BootloaderAcpiArg) -> bool {
    match arg {
        BootloaderAcpiArg::Rsdp(addr) => {
            &&& valid_acpi_rsdp(AcpiMemoryHandler {  }, addr)
            &&& acpi_tables_from_rsdp_spec(AcpiMemoryHandler {  }, addr) is Ok
        },
        BootloaderAcpiArg::Rsdt(addr) => {
            &&& valid_acpi_rsdt(AcpiMemoryHandler {  }, 0, addr)
            &&& acpi_tables_from_rsdt_spec(AcpiMemoryHandler {  }, 0, addr) is Ok
        },
        BootloaderAcpiArg::Xsdt(addr) => {
            &&& valid_acpi_rsdt(AcpiMemoryHandler {  }, 1, addr)
            &&& acpi_tables_from_rsdt_spec(AcpiMemoryHandler {  }, 1, addr) is Ok
        },
        BootloaderAcpiArg::ScanBios => {
            &&& valid_bios_rsdp_search(AcpiMemoryHandler {  })
            &&& rsdp_search_on_bios_spec(AcpiMemoryHandler {  }) matches Ok(map) ==> {
                &&& valid_acpi_rsdp(AcpiMemoryHandler {  }, map.physical_start())
                &&& acpi_tables_from_rsdp_spec(AcpiMemoryHandler {  }, map.physical_start()) is Ok
            }
        },
        BootloaderAcpiArg::NotProvided => true,
    }
}

/// Modeled result of [`parse_acpi_tables`] for a given [`BootloaderAcpiArg`].
pub(crate) open spec fn expected_acpi_tables(arg: BootloaderAcpiArg) -> Option<
    AcpiTables<AcpiMemoryHandler>,
> {
    match arg {
        BootloaderAcpiArg::Rsdp(addr) => Some(
            acpi_tables_from_rsdp_spec(AcpiMemoryHandler {  }, addr)->Ok_0,
        ),
        BootloaderAcpiArg::Rsdt(addr) => Some(
            acpi_tables_from_rsdt_spec(AcpiMemoryHandler {  }, 0, addr)->Ok_0,
        ),
        BootloaderAcpiArg::Xsdt(addr) => Some(
            acpi_tables_from_rsdt_spec(AcpiMemoryHandler {  }, 1, addr)->Ok_0,
        ),
        BootloaderAcpiArg::ScanBios => match rsdp_search_on_bios_spec(AcpiMemoryHandler {  }) {
            Ok(map) => Some(
                acpi_tables_from_rsdp_spec(AcpiMemoryHandler {  }, map.physical_start())->Ok_0,
            ),
            Err(_) => None,
        },
        BootloaderAcpiArg::NotProvided => None,
    }
}

} // verus!
#[verus_verify]
#[derive(Clone, Debug)]
pub(crate) struct AcpiMemoryHandler {}

#[verus_verify]
impl AcpiHandler for AcpiMemoryHandler {
    // Trusted: see `ExAcpiHandler` for why this contract bypasses the trait spec.
    #[verifier::assume_compatibility_with_trait_spec]
    #[verus_spec(ret =>
        requires
            physical_address + LINEAR_MAPPING_BASE_VADDR < usize::MAX,
            size >= size_of::<T>(),
        ensures
            ret.physical_start() == physical_address,
            ret.virtual_start_spec().as_ptr().addr() == paddr_to_vaddr(physical_address),
            ret.region_length_spec() == size,
            ret.mapped_length_spec() == size,
            ret.handler_spec() == *self,
    )]
    unsafe fn map_physical_region<T>(
        &self,
        physical_address: usize,
        size: usize,
    ) -> acpi::PhysicalMapping<Self, T> {
        proof! {
            assert(LINEAR_MAPPING_BASE_VADDR > 0) by (compute_only);
        }
        /* Verus does not support casting `usize` directly to `*mut T`.
         * Origin Rust: let virtual_address = NonNull::new(paddr_to_vaddr(physical_address) as *mut T).unwrap();
         */
        let virtual_address = NonNull::new(core::ptr::with_exposed_provenance_mut::<T>(
            paddr_to_vaddr(physical_address),
        ))
        .unwrap();

        // SAFETY: The caller should guarantee that `physical_address..physical_address + size` is
        // part of the ACPI table. Then the memory region is mapped to `virtual_address` and is
        // valid for read and immutable dereferencing.
        // FIXME: The caller guarantee only holds if we trust the hardware to provide a valid ACPI
        // table. Otherwise, if the table is corrupted, it may reference arbitrary memory regions.
        unsafe {
            acpi::PhysicalMapping::new(physical_address, virtual_address, size, size, self.clone())
        }
    }

    fn unmap_physical_region<T>(_region: &acpi::PhysicalMapping<Self, T>) {}
}

#[verus_spec(ret =>
    requires
        valid_bootloader_acpi_tables(acpi_arg),
    ensures
        ret matches Some(tables) ==> {
            &&& tables.handler_spec() == (AcpiMemoryHandler {})
            &&& acpi_arg is Rsdt ==> tables.revision_spec() == 0
            &&& acpi_arg is Xsdt ==> tables.revision_spec() == 1
        },
    returns expected_acpi_tables(acpi_arg),
)]
fn parse_acpi_tables(acpi_arg: BootloaderAcpiArg) -> Option<AcpiTables<AcpiMemoryHandler>> {
    proof! {
        broadcast use axiom_acpi_memory_handler_obeys_model;
    }
    let acpi_tables = match acpi_arg {
        BootloaderAcpiArg::Rsdp(addr) => unsafe {
            AcpiTables::from_rsdp(AcpiMemoryHandler {}, addr).unwrap()
        },
        BootloaderAcpiArg::Rsdt(addr) => unsafe {
            AcpiTables::from_rsdt(AcpiMemoryHandler {}, 0, addr).unwrap()
        },
        BootloaderAcpiArg::Xsdt(addr) => unsafe {
            AcpiTables::from_rsdt(AcpiMemoryHandler {}, 1, addr).unwrap()
        },
        BootloaderAcpiArg::ScanBios => {
            // SAFETY: The selected boot path permits legacy BIOS RSDP scanning.
            let rsdp = unsafe { Rsdp::search_for_on_bios(AcpiMemoryHandler {}) };
            match rsdp {
                Ok(map) => unsafe {
                    AcpiTables::from_rsdp(AcpiMemoryHandler {}, map.physical_start()).unwrap()
                },
                Err(_) => return None,
            }
        }
        BootloaderAcpiArg::NotProvided => return None,
    };

    Some(acpi_tables)
}

struct SyncAcpiTables(Option<AcpiTables<AcpiMemoryHandler>>);

// SAFETY: This relies on the current implementation of `AcpiTables`,
// which provides thread-safe access to read-only ACPI table data,
// so `Sync` is sound for the wrapper.
// FIXME: It depends on implementation details of `AcpiTables`, which should be avoided.
unsafe impl Sync for SyncAcpiTables {}

static ACPI_TABLES: Once<SyncAcpiTables> = Once::new();

pub(crate) fn get_acpi_tables() -> Option<&'static AcpiTables<AcpiMemoryHandler>> {
    let acpi_tables = ACPI_TABLES.call_once(|| {
        /* Verify ACPI table resolution separately from logging and spin::Once caching.
         * Origin Rust:
         * let acpi_tables = match boot::EARLY_INFO.get().unwrap().acpi_arg {
         *     ...
         * };
         * SyncAcpiTables(Some(acpi_tables))
         */
        let Some(acpi_tables) = parse_acpi_tables(boot::EARLY_INFO.get().unwrap().acpi_arg) else {
            warn!("ACPI info not found!");
            return SyncAcpiTables(None);
        };

        SyncAcpiTables(Some(acpi_tables))
    });

    acpi_tables.0.as_ref()
}

/*
/// The platform information provided by the ACPI tables.
///
/// Currently, this structure contains only a limited set of fields, far fewer than those in all
/// ACPI tables. However, the goal is to expand it properly to keep the simplicity of the OSTD code
/// while enabling OSTD users to safely retrieve information from the ACPI tables.
#[derive(Debug)]
pub struct AcpiInfo {
    /// The RTC CMOS RAM index to the century of data value; the "CENTURY" field in the FADT.
    pub century_register: Option<NonZeroU8>,
    /// IA-PC Boot Architecture Flags; the "IAPC_BOOT_ARCH" field in the FADT.
    pub boot_flags: Option<IaPcBootArchFlags>,
    /// An I/O port to reset the machine by writing the specified value.
    pub reset_port_and_val: Option<(u16, u8)>,
    /// A memory region that is stolen for PCI configuration space.
    pub pci_ecam_region: Option<PciEcamRegion>,
}

/// A memory region that is stolen for PCI configuration space.
#[derive(Debug)]
pub struct PciEcamRegion {
    /// The base address of the memory region.
    pub base_address: u64,
    /// The start of the bus number.
    pub bus_start: u8,
    /// The end of the bus number.
    pub bus_end: u8,
}

/// The [`AcpiInfo`] singleton.
pub static ACPI_INFO: Once<AcpiInfo> = Once::new();

pub(in crate::arch) fn init() {
    let mut acpi_info = AcpiInfo {
        century_register: None,
        boot_flags: None,
        reset_port_and_val: None,
        pci_ecam_region: None,
    };

    let Some(acpi_tables) = get_acpi_tables() else {
        ACPI_INFO.call_once(|| acpi_info);
        return;
    };

    if let Ok(fadt) = acpi_tables.find_table::<Fadt>() {
        // A zero means that the century register does not exist.
        acpi_info.century_register = NonZeroU8::new(fadt.century);
        acpi_info.boot_flags = Some(fadt.iapc_boot_arch);
        if let Ok(reset_reg) = fadt.reset_register()
            && reset_reg.address_space == AddressSpace::SystemIo
            && let Ok(reset_port) = reset_reg.address.try_into()
        {
            acpi_info.reset_port_and_val = Some((reset_port, fadt.reset_value));
        }
    };

    if let Ok(mcfg) = acpi_tables.find_table::<Mcfg>()
        // TODO: Support multiple PCIe segment groups instead of assuming only one
        // PCIe segment group is in use.
        && let Some(mcfg_entry) = mcfg.entries().first()
    {
        acpi_info.pci_ecam_region = Some(PciEcamRegion {
            base_address: mcfg_entry.base_address,
            bus_start: mcfg_entry.bus_number_start,
            bus_end: mcfg_entry.bus_number_end,
        });
    }

    info!("Collected information {:?}", acpi_info);

    ACPI_INFO.call_once(|| acpi_info);
}
*/
