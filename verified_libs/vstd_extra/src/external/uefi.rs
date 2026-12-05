// SPDX-License-Identifier: MPL-2.0
//! External specifications and linear authority wrappers for `uefi` 0.37.0 boot services (x86_64).
//!
//! Boot-service wrappers require a caller-supplied [`UefiBootServicesAuth`] authority carrying
//! lifecycle readiness (`boot_services_active`, `image_handle`) and a monotonic firmware-state
//! generation. Authority construction, startup binding, and `ScopedProtocol::drop` /
//! `exit_boot_services` lifecycle tracking remain deferred to the EFI entry/exit boundary.
//!
//! On success, `AllocatePages` grants exclusive access to its `LoaderData` page range
//! (UEFI 2.10, sections 7.2.1 and 7.2.2), tracked by [`LoaderPages`].
use vstd::{prelude::*, raw_ptr::PointsToRaw};

use core::{
    fmt::{Arguments, Debug},
    ops::Deref,
    ptr::NonNull,
};

use ::uefi::{
    Error, Handle, Identify, Result as UefiResult,
    boot::{self, AllocateType, MemoryType, ScopedProtocol},
    helpers,
    proto::{Protocol, ProtocolPointer, loaded_image::LoadedImage},
};

verus! {

#[verifier::external_type_specification]
pub struct ExAllocateType(AllocateType);

/// See <https://docs.rs/uefi/0.37.0/uefi/struct.Error.html>.
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(D)]
pub struct ExUefiError<D: Debug>(Error<D>);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExHandle(Handle);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExLoadedImage(LoadedImage);

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(P)]
pub struct ExScopedProtocol<P: Protocol + ?Sized>(ScopedProtocol<P>);

#[verifier::external_trait_specification]
pub trait ExIdentify {
    type ExternalTraitSpecificationFor: Identify;
}

#[verifier::external_trait_specification]
pub trait ExProtocol: Identify {
    type ExternalTraitSpecificationFor: Protocol;
}

#[verifier::external_trait_specification]
pub trait ExProtocolPointer: Protocol {
    type ExternalTraitSpecificationFor: ProtocolPointer;
}

/// Abstract snapshot of UEFI boot-services lifecycle readiness and firmware state.
pub ghost struct UefiBootSnapshot {
    /// Whether UEFI boot services are active (system table set and
    /// `exit_boot_services` not yet called).
    pub boot_services_active: bool,
    /// The image handle recorded by `boot::set_image_handle`, if initialized.
    pub image_handle: Option<Handle>,
    /// Monotonic generation incremented by boot-service calls that may mutate
    /// firmware protocol-open or page-allocator state.
    pub firmware_state: nat,
}

impl UefiBootSnapshot {
    pub open spec fn advance_firmware_state(self, steps: nat) -> Self {
        UefiBootSnapshot { firmware_state: self.firmware_state + steps, ..self }
    }
}

/// Exclusive linear authority for UEFI boot-services lifecycle and firmware calls.
pub tracked struct UefiBootServicesAuth {
    ghost snapshot: UefiBootSnapshot,
}

impl View for UefiBootServicesAuth {
    type V = UefiBootSnapshot;

    closed spec fn view(&self) -> UefiBootSnapshot {
        self.snapshot
    }
}

/// Model-validity predicate for UEFI protocols whose `ProtocolPointer::mut_ptr_from_ffi`
/// conversion is reviewed and whose opened interface is guaranteed non-null.
pub uninterp spec fn obeys_uefi_protocol_model<P: ProtocolPointer + ?Sized>() -> bool;

/// Trusted: `LoadedImage` is a `Sized` UEFI 2.10 §9.1 protocol with a non-null interface.
pub broadcast axiom fn axiom_loaded_image_obeys_uefi_protocol_model()
    ensures
        #[trigger] obeys_uefi_protocol_model::<LoadedImage>(),
;

/// Whether firmware can satisfy `boot::open_protocol_exclusive::<P>(handle)` in `firmware_state`.
pub uninterp spec fn protocol_exclusively_available<P: ProtocolPointer + ?Sized>(
    firmware_state: nat,
    handle: Handle,
) -> bool;

/// Whether firmware can satisfy `boot::allocate_pages(ty, LoaderData, count)` in `firmware_state`.
pub uninterp spec fn loader_pages_available(
    firmware_state: nat,
    ty: AllocateType,
    count: usize,
) -> bool;

/// Abstract load-options byte sequence installed on `image` (modeled as immutable;
/// `set_load_options` / `DerefMut` are not modeled).
pub uninterp spec fn loaded_image_options(image: &LoadedImage) -> Option<Seq<u8>>;

/// Abstract load-options byte sequence associated with `handle`'s `LoadedImage` protocol
/// (modeled as immutable for the handle's lifetime).
pub uninterp spec fn handle_loaded_image_options(handle: Handle) -> Option<Seq<u8>>;

/// Links a `ScopedProtocol<P>` returned by `open_protocol_exclusive` to the `handle`
/// from which it was opened.
pub uninterp spec fn scoped_protocol_from_handle<P: Protocol + ?Sized>(
    handle: Handle,
    scope: &ScopedProtocol<P>,
) -> bool;

/// Links a `ScopedProtocol<P>` to the protocol reference returned by `Deref::deref`.
pub uninterp spec fn scoped_protocol_target<P: Protocol + ?Sized>(
    scope: &ScopedProtocol<P>,
    target: &P,
) -> bool;

impl UefiBootServicesAuth {
    pub open spec fn boot_services_active(&self) -> bool {
        self@.boot_services_active
    }

    pub open spec fn image_handle_initialized(&self) -> bool {
        self@.image_handle is Some
    }

    pub open spec fn image_handle_spec(&self) -> Handle
        recommends
            self.image_handle_initialized(),
    {
        self@.image_handle->0
    }

    pub open spec fn can_open_protocol_exclusive<P: ProtocolPointer + ?Sized>(
        &self,
        handle: Handle,
    ) -> bool {
        protocol_exclusively_available::<P>(self@.firmware_state, handle)
    }

    pub open spec fn can_allocate_loader_pages(&self, ty: AllocateType, count: usize) -> bool {
        loader_pages_available(self@.firmware_state, ty, count)
    }
}

/// Trusted: dereferencing a `ScopedProtocol<LoadedImage>` opened from `handle`
/// exposes that handle's `LoadedImage` load options.
pub broadcast axiom fn axiom_loaded_image_protocol_options(
    handle: Handle,
    scope: &ScopedProtocol<LoadedImage>,
    image: &LoadedImage,
)
    requires
        #[trigger] scoped_protocol_from_handle(handle, scope),
        #[trigger] scoped_protocol_target(scope, image),
    ensures
        loaded_image_options(image) == handle_loaded_image_options(handle),
;

/// See <https://docs.rs/uefi/0.37.0/uefi/boot/struct.ScopedProtocol.html#impl-Deref-for-ScopedProtocol%3CP%3E>.
///
/// Note: `Deref::deref` cannot carry an extra `requires` in Verus, so nullable
/// protocols (such as `DevicePath`) are excluded by `obeys_uefi_protocol_model`
/// on `open_protocol_exclusive` and `no_unwind` is omitted here.
pub assume_specification<'a, P: Protocol + ?Sized>[ <ScopedProtocol<P> as Deref>::deref ](
    scope: &'a ScopedProtocol<P>,
) -> (ret: &'a <ScopedProtocol<P> as Deref>::Target)
    ensures
        scoped_protocol_target(scope, ret),
;

/// See <https://docs.rs/uefi/0.37.0/uefi/proto/loaded_image/struct.LoadedImage.html#method.load_options_as_bytes>.
/// On x86_64 (`u32::MAX <= isize::MAX`), `load_options_size` fits in both `u32` and `isize`
/// (stated explicitly because `usize` bit-width is abstract in Verus without a `global` layout).
pub assume_specification<'a>[ LoadedImage::load_options_as_bytes ](image: &'a LoadedImage) -> (ret:
    Option<&'a [u8]>)
    ensures
        ret matches Some(bytes) ==> {
            &&& loaded_image_options(image) == Some(bytes@)
            &&& bytes@.len() <= u32::MAX
            &&& bytes@.len() <= isize::MAX
        },
        ret is None ==> loaded_image_options(image) is None,
    opens_invariants none
    no_unwind
;

/// See the print helper in <https://docs.rs/uefi/0.37.0/src/uefi/helpers/println.rs.html#8>.
/// Invoked through `uefi::println!`; console stdout panics and firmware output effects
/// are deferred to the logging boundary (`no_unwind` and `opens_invariants none` omitted).
pub assume_specification[ helpers::_print ](args: Arguments<'_>)
;

/// See <https://docs.rs/uefi/0.37.0/uefi/boot/constant.PAGE_SIZE.html>.
pub assume_specification[ boot::PAGE_SIZE ] -> usize
    returns
        4096usize,
;

pub tracked struct LoaderPages {
    points_to: PointsToRaw,
}

impl LoaderPages {
    pub closed spec fn permission(self) -> PointsToRaw {
        self.points_to
    }
}

} // verus!
/* Trusted: wrappers carry linear `UefiBootServicesAuth` authority and tracked
 * `LoaderPages` permissions (`assume_specification` cannot add ghost/tracked parameters).
 * Origin Rust: <none; new executable wrappers>
 */
/// Returns the handle of the currently-executing UEFI image.
/// See <https://docs.rs/uefi/0.37.0/uefi/boot/fn.image_handle.html>.
#[verifier::external_body]
#[verus_spec(
    with Tracked(boot): Tracked<&UefiBootServicesAuth>,
    requires
        boot.image_handle_initialized(),
    returns
        boot.image_handle_spec(),
    opens_invariants none
    no_unwind when boot.image_handle_initialized()
)]
pub fn image_handle() -> Handle {
    boot::image_handle()
}

/// Opens a protocol interface on `handle` in exclusive mode.
/// See <https://docs.rs/uefi/0.37.0/uefi/boot/fn.open_protocol_exclusive.html>.
#[verifier::external_body]
#[verus_spec(ret =>
    with Tracked(boot): Tracked<&mut UefiBootServicesAuth>,
    requires
        old(boot).boot_services_active(),
        old(boot).image_handle_initialized(),
        obeys_uefi_protocol_model::<P>(),
    ensures
        final(boot)@ == old(boot)@.advance_firmware_state(1),
        old(boot).can_open_protocol_exclusive::<P>(handle) ==> ret is Ok,
        ret matches Ok(scope) ==> scoped_protocol_from_handle(handle, &scope),
)]
pub fn open_protocol_exclusive<P: ProtocolPointer + ?Sized>(
    handle: Handle,
) -> UefiResult<ScopedProtocol<P>> {
    boot::open_protocol_exclusive::<P>(handle)
}

/// Allocates pages of UEFI LoaderData memory.
/// See <https://docs.rs/uefi/0.37.0/uefi/boot/fn.allocate_pages.html>.
#[verifier::external_body]
#[verus_spec(ret =>
    with Tracked(boot): Tracked<&mut UefiBootServicesAuth> -> pages: Tracked<Option<LoaderPages>>,
    requires
        old(boot).boot_services_active(),
    ensures
        final(boot)@ == old(boot)@.advance_firmware_state(1),
        old(boot).can_allocate_loader_pages(ty, count) ==> ret is Ok,
        (ret is Ok) <==> (pages@ is Some),
        ret matches Ok(ptr) ==> {
            let addr = ptr.as_ptr().addr();
            let len = count * boot::PAGE_SIZE;
            let pages = pages@->0;
            &&& addr != 0
            &&& addr + len <= usize::MAX
            &&& pages.permission().is_range(addr as int, len)
            &&& pages.permission().provenance() == ptr.as_ptr()@.provenance
            &&& (ty matches AllocateType::MaxAddress(max) ==> count == 0 || addr + len - 1 <= max)
            &&& (ty matches AllocateType::Address(requested) ==> count == 0 || addr == requested)
        },
)]
pub fn allocate_loader_pages(ty: AllocateType, count: usize) -> UefiResult<NonNull<u8>> {
    proof_with!(|= Tracked::assume_new());
    boot::allocate_pages(ty, MemoryType::LOADER_DATA, count)
}
