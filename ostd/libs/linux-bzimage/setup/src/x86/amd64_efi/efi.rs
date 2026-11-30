// SPDX-License-Identifier: MPL-2.0
use vstd::{
    prelude::*,
    std_specs::iter::{IteratorSpec, skip_postcondition},
};
#[cfg(verus_keep_ghost)]
use vstd_extra::external::uefi_raw::MemoryType;
use vstd_extra::external::{
    c_str::bytes_with_nul,
    iter::axiom_step_by_byte_pairs,
    uefi::{
        UefiBootServicesAuth, axiom_loaded_image_obeys_uefi_protocol_model,
        axiom_loaded_image_protocol_options, handle_loaded_image_options, loader_pages_available,
    },
};

#[cfg(verus_keep_ghost)]
use linux_boot_params::E820Type;

use core::{ffi::CStr, mem::MaybeUninit};

use boot::{AllocateType, open_protocol_exclusive};
use linux_boot_params::BootParams;
use uefi::{mem::memory_map::MemoryMap, prelude::*, proto::BootPolicy};
use uefi_raw::table::system::SystemTable;

use super::decoder::decode_payload;
use crate::x86::amd64_efi::alloc::alloc_pages;

#[verus_verify]
pub(super) const PAGE_SIZE: u64 = 4096;

// SAFETY: The name does not collide with other symbols.
#[unsafe(no_mangle)]
unsafe extern "sysv64" fn main_efi_common64(
    handle: Handle,
    system_table: *const SystemTable,
    boot_params_ptr: *mut BootParams,
) -> ! {
    // SAFETY: We get `handle` and `system_table` from the UEFI firmware, so by contract the
    // pointers are valid and correct.
    unsafe {
        boot::set_image_handle(handle);
        uefi::table::set_system_table(system_table);
    }

    uefi::helpers::init().unwrap();

    let boot_params = if boot_params_ptr.is_null() {
        allocate_boot_params()
    } else {
        // SAFETY: We get boot parameters from the boot loader, so by contract the pointer is valid and
        // the underlying memory is initialized. We are an exclusive owner of the memory region, so we
        // can create a mutable reference of the plain-old-data type.
        unsafe { &mut *boot_params_ptr }
    };

    efi_phase_boot(boot_params);

    // SAFETY: All previously opened boot service protocols have been closed. At this time, we have
    // no references to the code and data of the boot services.
    unsafe { efi_phase_runtime(boot_params) };
}

fn allocate_boot_params() -> &'static mut BootParams {
    let boot_params = {
        let bytes = alloc_pages(AllocateType::AnyPages, size_of::<BootParams>());
        bytes.write_filled(0);
        // SAFETY: Zero initialization gives a valid representation for `BootParams`.
        unsafe { &mut *bytes.as_mut_ptr().cast::<BootParams>() }
    };

    boot_params.hdr.header = linux_boot_params::LINUX_BOOT_HEADER_MAGIC;

    boot_params
}

fn efi_phase_boot(boot_params: &mut BootParams) {
    uefi::println!(
        "[EFI stub] Loaded with offset {:#x}",
        crate::x86::image_load_offset(),
    );

    // Load the command line if it is not loaded.
    if boot_params.hdr.cmd_line_ptr == 0
        && boot_params.ext_cmd_line_ptr == 0
        && let Some(cmdline) = load_cmdline()
    {
        boot_params.hdr.cmd_line_ptr = cmdline.as_ptr().addr().try_into().unwrap();
        boot_params.ext_cmd_line_ptr = 0;
        boot_params.hdr.cmdline_size = (cmdline.count_bytes() + 1).try_into().unwrap();
    }

    // Load the init ramdisk if it is not loaded.
    if boot_params.hdr.ramdisk_image == 0
        && boot_params.ext_ramdisk_image == 0
        && let Some(initrd) = load_initrd()
    {
        boot_params.hdr.ramdisk_image = initrd.as_ptr().addr().try_into().unwrap();
        boot_params.ext_ramdisk_image = 0;
        boot_params.hdr.ramdisk_size = initrd.len().try_into().unwrap();
        boot_params.ext_ramdisk_size = 0;
    }

    // Fill the boot params with the RSDP address if it is not provided.
    if boot_params.acpi_rsdp_addr == 0 {
        boot_params.acpi_rsdp_addr =
            find_rsdp_addr().expect("ACPI RSDP address is not available") as usize as u64;
    }

    // Fill the boot params with the screen info if it is not provided.
    if boot_params.screen_info.lfb_base == 0 && boot_params.screen_info.ext_lfb_base == 0 {
        fill_screen_info(&mut boot_params.screen_info);
    }

    // Decode the payload and load it as an ELF file.
    uefi::println!("[EFI stub] Decoding the kernel payload");
    let kernel = decode_payload(crate::x86::payload());
    uefi::println!("[EFI stub] Loading the payload as an ELF file");
    crate::loader::load_elf(&kernel);
}

verus! {

closed spec fn converted_cmdline(options: Seq<u8>) -> Seq<u8> {
    let pairs = options.len() / 2;
    Seq::new(
        (pairs + 1) as nat,
        |i: int|
            if i == pairs {
                0u8
            } else {
                options[2 * i]
            },
    )
}

closed spec fn has_nonzero_high_byte(options: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < options.len() / 2 && (#[trigger] options[2 * i + 1]) != 0u8
}

} // verus!
#[verus_spec(ret =>
    with Tracked(boot): Tracked<&mut UefiBootServicesAuth>,
    requires
        old(boot).boot_services_active(),
        old(boot).image_handle_initialized(),
        old(boot).can_open_protocol_exclusive::<uefi::proto::loaded_image::LoadedImage>(
            old(boot).image_handle_spec(),
        ),
        handle_loaded_image_options(old(boot).image_handle_spec()) matches Some(options)
            ==> (options.len() <= u32::MAX && options.len() % 2 == 0
                && !has_nonzero_high_byte(options)
                ==> loader_pages_available(
                    old(boot)@.firmware_state + 1,
                    AllocateType::MaxAddress(u32::MAX as u64),
                    (((options.len() / 2 + 1) + PAGE_SIZE - 1) / (PAGE_SIZE as int)) as usize,
                )),
    ensures
        match handle_loaded_image_options(old(boot).image_handle_spec()) {
            None => {
                &&& ret is None
                &&& final(boot)@ == old(boot)@.advance_firmware_state(1)
            },
            Some(options) => {
                &&& options.len() <= u32::MAX
                &&& if options.len() % 2 != 0 || has_nonzero_high_byte(options) {
                    &&& ret is None
                    &&& final(boot)@ == old(boot)@.advance_firmware_state(1)
                } else {
                    &&& final(boot)@ == old(boot)@.advance_firmware_state(2)
                    &&& ret matches Some(value) && {
                        let bytes = bytes_with_nul(value);
                        &&& 0 < bytes.len() <= converted_cmdline(options).len()
                        &&& bytes == converted_cmdline(options)[..bytes.len()]
                        &&& bytes.last() == 0u8
                        &&& !bytes.drop_last().contains(0u8)
                    }
                }
            },
        },
)]
fn load_cmdline() -> Option<&'static CStr> {
    proof! {
        broadcast use
            skip_postcondition,
            axiom_step_by_byte_pairs,
            axiom_loaded_image_obeys_uefi_protocol_model,
            axiom_loaded_image_protocol_options,
        ;
    }
    uefi::println!("[EFI stub] Loading the cmdline");

    /* Pass linear UEFI boot-services authority through the boundary wrappers.
     * Origin Rust:
     * let loaded_image =
     *     open_protocol_exclusive::<uefi::proto::loaded_image::LoadedImage>(boot::image_handle())
     *         .unwrap();
     */
    let handle = {
        proof_with! { Tracked(&*boot) }
        vstd_extra::external::uefi::image_handle()
    };
    let loaded_image =
        {
            proof_with! { Tracked(&mut *boot) }
            vstd_extra::external::uefi::open_protocol_exclusive::<
                uefi::proto::loaded_image::LoadedImage,
            >(handle)
        }
        .unwrap();

    let Some(load_options) = loaded_image.load_options_as_bytes() else {
        uefi::println!("[EFI stub] Warning: No cmdline is available!");
        return None;
    };

    /* Name the iterator so the proof can refer to its remaining elements before any.
     * Origin Rust:
     * if !load_options.len().is_multiple_of(2)
     *     || load_options.iter().skip(1).step_by(2).any(|c| *c != 0)
     * {
     */
    if !load_options.len().is_multiple_of(2) || {
        let mut high_bytes = load_options.iter().skip(1).step_by(2);
        proof_decl! { let ghost remaining = high_bytes.remaining(); }
        let has_nonzero = high_bytes.any(verus_exec_expr!(
            |c: &u8| -> (nonzero: bool)
                ensures nonzero == (*c != 0u8),
            { *c != 0 }
        ));
        proof! {
            assert forall|i: int| 0 <= i < remaining.len()
                implies (#[trigger] *remaining[i]) == load_options@[2 * i + 1] by {};
            if !has_nonzero {
                assert forall|i: int| 0 <= i < load_options@.len() / 2
                    implies (#[trigger] load_options@[2 * i + 1]) == 0u8 by {
                    assert(*remaining[i] == 0u8);
                };
            }
        }
        has_nonzero
    } {
        uefi::println!("[EFI stub] Warning: The cmdline contains non-ASCII characters!");
        return None;
    }

    // The load options are a `Char16` sequence. We should convert it to a `Char8` sequence.
    /* Use module-qualified path so `proof_with!` resolves `_VERUS_VERIFIED_alloc_pages`.
     * Origin Rust:
     * let cmdline_bytes = alloc_pages(
     *     AllocateType::MaxAddress(u32::MAX as u64),
     *     load_options.len() / 2 + 1,
     * );
     */
    proof_with! { Tracked(&mut *boot) }
    let cmdline_bytes = super::alloc::alloc_pages(
        AllocateType::MaxAddress(u32::MAX as u64),
        load_options.len() / 2 + 1,
    );
    #[verus_spec(
        invariant
            cmdline_bytes@.len() == load_options@.len() / 2 + 1,
            forall|k: int| 0 <= k < i
                ==> (#[trigger] cmdline_bytes@[k]).as_option() == Some(load_options@[2 * k]),
    )]
    for i in 0..load_options.len() / 2 {
        cmdline_bytes[i].write(load_options[i * 2]);
    }
    cmdline_bytes[load_options.len() / 2].write(0);

    /* Name the initialized slice to prove it contains a terminator before unwrap.
     * Origin Rust:
     * let cmdline_str =
     *     CStr::from_bytes_until_nul(unsafe { cmdline_bytes.assume_init_ref() }).unwrap();
     */
    // SAFETY: We've initialized all the bytes above.
    let initialized = unsafe { cmdline_bytes.assume_init_ref() };
    proof! {
        assert(initialized@[initialized@.len() - 1] == 0u8);
    }
    let cmdline_str = CStr::from_bytes_until_nul(initialized).unwrap();

    uefi::println!("[EFI stub] Loaded the cmdline: {:?}", cmdline_str);

    Some(cmdline_str)
}

// Linux loads the initrd either using a special protocol `LINUX_EFI_INITRD_MEDIA_GUID` or using
// the file path specified on the command line (e.g., `initrd=/initrd.img`). We now only support
// the former approach, as it is more "modern" and easier to implement. Note that this approach
// requires the boot loader (e.g., GRUB, systemd-boot) to implement the protocol, while the latter
// approach does not.
fn load_initrd() -> Option<&'static [u8]> {
    uefi::println!("[EFI stub] Loading the initrd");

    // Note that we should switch to `uefi::proto::media::load_file::LoadFile2` once it provides a
    // more ergonomic API. Its current API requires `alloc` and cannot load files on pages (i.e.,
    // ensure that the initrd is aligned to the page size).
    #[repr(transparent)]
    // SAFETY: The protocol GUID matches the protocol itself.
    #[uefi::proto::unsafe_protocol(uefi_raw::protocol::media::LoadFile2Protocol::GUID)]
    struct LoadFile2(uefi_raw::protocol::media::LoadFile2Protocol);

    let mut device_path_buf = [MaybeUninit::uninit(); 20 /* vendor */ + 4 /* end */];
    let mut device_path = {
        use uefi::proto::device_path::build;
        build::DevicePathBuilder::with_buf(&mut device_path_buf)
            .push(&build::media::Vendor {
                // LINUX_EFI_INITRD_MEDIA_GUID
                vendor_guid: uefi::guid!("5568e427-68fc-4f3d-ac74-ca555231cc68"),
                vendor_defined_data: &[],
            })
            .unwrap()
            .finalize()
            .unwrap()
    };

    let Ok(handle) = boot::locate_device_path::<LoadFile2>(&mut device_path) else {
        uefi::println!("[EFI stub] Warning: Failed to locate the initrd device!");
        return None;
    };

    let Ok(mut load_file2) = open_protocol_exclusive::<LoadFile2>(handle) else {
        uefi::println!("[EFI stub] Warning: Failed to open the initrd protocol!");
        return None;
    };

    let mut size = 0;
    // SAFETY: The arguments are correctly specified according to the UEFI specification.
    let status = unsafe {
        (load_file2.0.load_file)(
            &mut load_file2.0,
            device_path.as_ffi_ptr().cast(),
            BootPolicy::ExactMatch.into(),
            &mut size,
            core::ptr::null_mut(),
        )
    };
    if status != Status::BUFFER_TOO_SMALL {
        uefi::println!("[EFI stub] Warning: Failed to get the initrd size!");
        return None;
    }

    let initrd = alloc_pages(AllocateType::MaxAddress(u32::MAX as u64), size);
    // SAFETY: The arguments are correctly specified according to the UEFI specification.
    let status = unsafe {
        (load_file2.0.load_file)(
            &mut load_file2.0,
            device_path.as_ffi_ptr().cast(),
            BootPolicy::ExactMatch.into(),
            &mut size,
            initrd.as_mut_ptr().cast(),
        )
    };
    if status.is_error() {
        uefi::println!("[EFI stub] Warning: Failed to load the initrd!");
        return None;
    }
    assert_eq!(
        size,
        initrd.len(),
        "the initrd size has changed between two EFI calls"
    );

    uefi::println!(
        "[EFI stub] Loaded the initrd: addr={:#x}, size={:#x}",
        initrd.as_ptr().addr(),
        initrd.len()
    );

    // SAFETY: We've initialized all the bytes in `load_file`.
    Some(unsafe { initrd.assume_init_ref() })
}

fn find_rsdp_addr() -> Option<*const ()> {
    use uefi::table::cfg::ConfigTableEntry;

    // Prefer ACPI2 over ACPI.
    for acpi_guid in [ConfigTableEntry::ACPI2_GUID, ConfigTableEntry::ACPI_GUID] {
        if let Some(rsdp_addr) = system::with_config_table(|table| {
            table
                .iter()
                .find(|entry| entry.guid == acpi_guid)
                .map(|entry| entry.address.cast::<()>())
        }) {
            uefi::println!("[EFI stub] Found the ACPI RSDP at {:p}", rsdp_addr);
            return Some(rsdp_addr);
        }
    }

    uefi::println!("[EFI stub] Warning: Failed to find the ACPI RSDP address!");

    None
}

fn fill_screen_info(screen_info: &mut linux_boot_params::ScreenInfo) {
    use uefi::{
        boot::{OpenProtocolAttributes, OpenProtocolParams, open_protocol},
        proto::console::gop::{GraphicsOutput, PixelFormat},
    };

    let Ok(handle) = boot::get_handle_for_protocol::<GraphicsOutput>() else {
        uefi::println!("[EFI stub] Warning: Failed to locate the graphics handle!");
        return;
    };

    // We don't use `open_protocol_exclusive` here for `GraphicsOutput` because it may disconnect
    // the console.
    //
    // UEFI Specification, 7.3.9 EFI_BOOT_SERVICES.OpenProtocol():
    //   EXCLUSIVE [..] If any drivers have the protocol interface opened with an attribute of
    //   BY_DRIVER, then an attempt will be made to remove them by calling the driver's Stop()
    //   function.
    //
    // SAFETY: No one will change the graphics mode at this point. It is safe to query it through
    // shared access.
    let Ok(mut protocol) = (unsafe {
        open_protocol::<GraphicsOutput>(
            OpenProtocolParams {
                handle,
                agent: boot::image_handle(),
                controller: None,
            },
            OpenProtocolAttributes::GetProtocol,
        )
    }) else {
        uefi::println!("[EFI stub] Warning: Failed to open the graphics protocol!");
        return;
    };

    if !matches!(
        protocol.current_mode_info().pixel_format(),
        PixelFormat::Rgb | PixelFormat::Bgr
    ) {
        uefi::println!(
            "[EFI stub] Warning: Ignored the framebuffer as the pixel format is not supported!"
        );
        return;
    }

    let addr = protocol.frame_buffer().as_mut_ptr().addr();
    let (width, height) = protocol.current_mode_info().resolution();

    // TODO: We are only filling in fields that will be accessed later in the kernel. We should
    // fill in other important information such as the pixel format.
    screen_info.lfb_base = addr as u32;
    screen_info.ext_lfb_base = (addr >> 32) as u32;
    screen_info.lfb_width = width.try_into().unwrap();
    screen_info.lfb_height = height.try_into().unwrap();
    screen_info.lfb_depth = 32; // We've checked the pixel format above.

    uefi::println!(
        "[EFI stub] Found the framebuffer at {:#x} with {}x{} pixels",
        addr,
        width,
        height
    );
}

unsafe fn efi_phase_runtime(boot_params: &mut BootParams) -> ! {
    #[cfg(feature = "cvm_guest")]
    let unaccepted_memory_builder =
        super::unaccepted_memory::prepare_unaccepted_memory(boot_params);

    uefi::println!("[EFI stub] Exiting EFI boot services");
    // SAFETY: The safety is upheld by the caller.
    let memory_map = unsafe { boot::exit_boot_services(Some(boot::MemoryType::LOADER_DATA)) };

    crate::println!(
        "[EFI stub] Processing {} memory map entries",
        memory_map.entries().len()
    );

    // SAFETY: `memory_map` accurately describes the regions of unaccepted memory.
    #[cfg(feature = "cvm_guest")]
    unsafe {
        super::unaccepted_memory::finish_unaccepted_memory(
            boot_params,
            unaccepted_memory_builder,
            &memory_map,
        );
    }

    // Write the memory map to the E820 table in `boot_params`.
    populate_e820_from_memory_map(boot_params, &memory_map);

    crate::println!(
        "[EFI stub] Entering the Asterinas entry point at {:p}",
        super::ASTER_ENTRY_POINT,
    );
    // SAFETY:
    // 1. The entry point address is correct and matches the kernel ELF file.
    // 2. The boot parameter pointer is valid and points to the correct boot parameters.
    unsafe { super::call_aster_entrypoint(super::ASTER_ENTRY_POINT, boot_params) }
}

fn populate_e820_from_memory_map<M: MemoryMap>(boot_params: &mut BootParams, memory_map: &M) {
    let e820_table = &mut boot_params.e820_table;
    let mut num_entries = 0usize;

    for entry in memory_map.entries() {
        #[cfg(feature = "debug_print")]
        crate::println!(
            "    [{:#x}] {:#x} (size={:#x}) {{flags={:#x}}}",
            entry.ty.0,
            entry.phys_start,
            entry.page_count,
            entry.att.bits()
        );

        let typ = parse_memory_type(entry.ty);

        if num_entries != 0 {
            let last_entry = &mut e820_table[num_entries - 1];
            let last_typ = last_entry.typ;
            if last_typ == typ && last_entry.addr + last_entry.size == entry.phys_start {
                last_entry.size += entry.page_count * PAGE_SIZE;
                continue;
            }
        }

        if num_entries >= e820_table.len() {
            crate::println!("[EFI stub] Warning: The number of E820 entries exceeded 128!");
            break;
        }

        e820_table[num_entries] = linux_boot_params::BootE820Entry {
            addr: entry.phys_start,
            size: entry.page_count * PAGE_SIZE,
            typ,
        };
        num_entries += 1;
    }
    boot_params.e820_entries = num_entries as u8;
}

#[verus_spec(
    returns
        match mem_type {
            ty if ty == MemoryType::LOADER_CODE
                || ty == MemoryType::LOADER_DATA
                || ty == MemoryType::BOOT_SERVICES_CODE
                || ty == MemoryType::BOOT_SERVICES_DATA
                || ty == MemoryType::CONVENTIONAL => E820Type::RAM,
            ty if ty == MemoryType::PERSISTENT_MEMORY => E820Type::PMEM,
            ty if ty == MemoryType::ACPI_RECLAIM => E820Type::ACPI,
            ty if ty == MemoryType::ACPI_NON_VOLATILE => E820Type::NVS,
            ty if ty == MemoryType::UNUSABLE => E820Type::UNUSABLE,
            #[cfg(feature = "cvm_guest")]
            ty if ty == MemoryType::UNACCEPTED => if tdx_guest::is_tdx_guest_early() {
                E820Type::RAM
            } else {
                E820Type::RESERVED
            },
            _ => E820Type::RESERVED,
        },
)]
fn parse_memory_type(mem_type: boot::MemoryType) -> linux_boot_params::E820Type {
    use linux_boot_params::E820Type;
    use uefi::boot::MemoryType;

    /* Verus rejects associated-constant patterns on external struct `MemoryType`.
     * Origin Rust:
     * match mem_type {
     *     MemoryType::LOADER_CODE
     *     | MemoryType::LOADER_DATA
     *     | MemoryType::BOOT_SERVICES_CODE
     *     | MemoryType::BOOT_SERVICES_DATA
     *     | MemoryType::CONVENTIONAL => E820Type::RAM,
     *     MemoryType::PERSISTENT_MEMORY => E820Type::PMEM,
     *     MemoryType::ACPI_RECLAIM => E820Type::ACPI,
     *     MemoryType::ACPI_NON_VOLATILE => E820Type::NVS,
     *     MemoryType::UNUSABLE => E820Type::UNUSABLE,
     *     MemoryType::UNACCEPTED => {
     *         #[cfg(feature = "cvm_guest")]
     *         if tdx_guest::is_tdx_guest_early() {
     *             return E820Type::RAM;
     *         }
     *
     *         crate::println!(
     *             "[EFI stub] Warning: UNACCEPTED memory is unsupported outside a confidential VM!"
     *         );
     *         E820Type::RESERVED
     *     }
     *     MemoryType::RESERVED
     *     | MemoryType::RUNTIME_SERVICES_CODE
     *     | MemoryType::RUNTIME_SERVICES_DATA
     *     | MemoryType::MMIO
     *     | MemoryType::MMIO_PORT_SPACE => E820Type::RESERVED,
     *     _ => E820Type::RESERVED,
     * }
     */
    const LOADER_CODE: u32 = MemoryType::LOADER_CODE.0;
    const LOADER_DATA: u32 = MemoryType::LOADER_DATA.0;
    const BOOT_SERVICES_CODE: u32 = MemoryType::BOOT_SERVICES_CODE.0;
    const BOOT_SERVICES_DATA: u32 = MemoryType::BOOT_SERVICES_DATA.0;
    const CONVENTIONAL: u32 = MemoryType::CONVENTIONAL.0;
    const PERSISTENT_MEMORY: u32 = MemoryType::PERSISTENT_MEMORY.0;
    const ACPI_RECLAIM: u32 = MemoryType::ACPI_RECLAIM.0;
    const ACPI_NON_VOLATILE: u32 = MemoryType::ACPI_NON_VOLATILE.0;
    const UNUSABLE: u32 = MemoryType::UNUSABLE.0;
    const UNACCEPTED: u32 = MemoryType::UNACCEPTED.0;
    const RESERVED: u32 = MemoryType::RESERVED.0;
    const RUNTIME_SERVICES_CODE: u32 = MemoryType::RUNTIME_SERVICES_CODE.0;
    const RUNTIME_SERVICES_DATA: u32 = MemoryType::RUNTIME_SERVICES_DATA.0;
    const MMIO: u32 = MemoryType::MMIO.0;
    const MMIO_PORT_SPACE: u32 = MemoryType::MMIO_PORT_SPACE.0;

    match mem_type.0 {
        // UEFI Specification, 7.2 Memory Allocation Services:
        //   Following the ExitBootServices() call, the image implicitly owns all unused memory in
        //   the map. This includes memory types EfiLoaderCode, EfiLoaderData, EfiBootServicesCode,
        //   EfiBootServicesData, and EfiConventionalMemory
        //
        // Note that this includes the loaded kernel! The kernel itself should take care of this.
        //
        // TODO: Linux takes memory attributes into account. See
        // <https://github.com/torvalds/linux/blob/b7f94fcf55469ad3ef8a74c35b488dbfa314d1bb/arch/x86/platform/efi/efi.c#L133-L139>.
        LOADER_CODE | LOADER_DATA | BOOT_SERVICES_CODE | BOOT_SERVICES_DATA | CONVENTIONAL => {
            E820Type::RAM
        }

        // Some memory types have special meanings.
        PERSISTENT_MEMORY => E820Type::PMEM,
        ACPI_RECLAIM => E820Type::ACPI,
        ACPI_NON_VOLATILE => E820Type::NVS,
        UNUSABLE => E820Type::UNUSABLE,
        UNACCEPTED => {
            #[cfg(feature = "cvm_guest")]
            if tdx_guest::is_tdx_guest_early() {
                return E820Type::RAM;
            }

            crate::println!(
                "[EFI stub] Warning: UNACCEPTED memory is unsupported outside a confidential VM!"
            );
            E820Type::RESERVED
        }

        // Other memory types are treated as reserved.
        RESERVED | RUNTIME_SERVICES_CODE | RUNTIME_SERVICES_DATA | MMIO | MMIO_PORT_SPACE => {
            E820Type::RESERVED
        }
        _ => E820Type::RESERVED,
    }
}
