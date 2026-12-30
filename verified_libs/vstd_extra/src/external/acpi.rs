// SPDX-License-Identifier: MPL-2.0
//! External specifications for the `acpi` crate (`acpi = 5.2.0`).
use vstd::{layout::size_of, prelude::*};

use core::ptr::NonNull;

use ::acpi::{AcpiHandler, PhysicalMapping, sdt::SdtHeader};

verus! {

/// Verus proxy for the ACPI System Description Table header.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSdtHeader(SdtHeader);

/// External trait specification for `acpi::AcpiHandler` (`acpi 5.2.0`, `src/handler.rs`).
///
/// `map_physical_region` is intentionally omitted here because declaring it with return type
/// `PhysicalMapping<Self, T>` triggers a Verus `recursive_types.rs` trait-impl SCC cycle
/// through `PhysicalMapping::<Self, T>::new`.
#[verifier::external_trait_specification]
pub trait ExAcpiHandler: Clone {
    type ExternalTraitSpecificationFor: AcpiHandler;

    fn unmap_physical_region<T>(region: &PhysicalMapping<Self, T>) where Self: AcpiHandler;
}

/// Verus proxy for `acpi::PhysicalMapping<H, T>`.
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(H)]
#[verifier::reject_recursive_types(T)]
pub struct ExPhysicalMapping<H: AcpiHandler, T>(PhysicalMapping<H, T>);

/// Spec-level field projections for `acpi::PhysicalMapping<H, T>`.
pub trait PhysicalMappingSpec<H: AcpiHandler, T> {
    spec fn physical_start_spec(&self) -> usize;

    spec fn virtual_start_spec(&self) -> NonNull<T>;

    spec fn region_length_spec(&self) -> usize;

    spec fn mapped_length_spec(&self) -> usize;

    spec fn handler_spec(&self) -> H;
}

impl<H: AcpiHandler, T> PhysicalMappingSpec<H, T> for PhysicalMapping<H, T> {
    uninterp spec fn physical_start_spec(&self) -> usize;

    uninterp spec fn virtual_start_spec(&self) -> NonNull<T>;

    uninterp spec fn region_length_spec(&self) -> usize;

    uninterp spec fn mapped_length_spec(&self) -> usize;

    uninterp spec fn handler_spec(&self) -> H;
}

/// Caller obligation: the physical range is safely mapped at `virtual_address` for reads of `T`.
pub uninterp spec fn acpi_mapping_is_valid<T>(
    physical_start: usize,
    virtual_address: usize,
    mapped_length: usize,
) -> bool;

/// Audited against `acpi 5.2.0`, `src/handler.rs:38-62`:
/// stores all five arguments verbatim and cannot panic.
pub assume_specification<H: AcpiHandler, T>[ PhysicalMapping::<H, T>::new ](
    physical_start: usize,
    virtual_start: NonNull<T>,
    region_length: usize,
    mapped_length: usize,
    handler: H,
) -> (ret: PhysicalMapping<H, T>)
    requires
        size_of::<T>() <= region_length <= mapped_length,
        acpi_mapping_is_valid::<T>(physical_start, virtual_start.as_ptr().addr(), mapped_length),
    ensures
        ret.physical_start_spec() == physical_start,
        ret.virtual_start_spec() == virtual_start,
        ret.region_length_spec() == region_length,
        ret.mapped_length_spec() == mapped_length,
        ret.handler_spec() == handler,
    opens_invariants none
    no_unwind
;

/// Spec wrapper used by `#[verifier::when_used_as_spec]` for `PhysicalMapping::physical_start`.
#[verifier::inline]
pub open spec fn physical_start_spec_wrapper<H: AcpiHandler, T>(
    mapping: &PhysicalMapping<H, T>,
) -> usize {
    mapping.physical_start_spec()
}

/// Audited against `acpi 5.2.0`, `src/handler.rs:64-66`:
/// returns `self.physical_start` and cannot panic.
#[verifier::when_used_as_spec(physical_start_spec_wrapper)]
pub assume_specification<H: AcpiHandler, T>[ PhysicalMapping::<H, T>::physical_start ](
    mapping: &PhysicalMapping<H, T>,
) -> usize
    returns
        mapping.physical_start_spec(),
    opens_invariants none
    no_unwind
;

} // verus!
