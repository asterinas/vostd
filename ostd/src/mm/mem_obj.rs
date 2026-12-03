// SPDX-License-Identifier: MPL-2.0
//! Traits for memory objects.
use vstd::prelude::*;

use super::Paddr;

verus! {

/// Memory objects that have a start physical address.
pub trait HasPaddr {
    /// Returns the start physical address of the memory object.
    fn paddr(&self) -> Paddr;
}

/// Memory objects that have a length in bytes.
pub trait HasSize {
    /// Returns the size of the memory object in bytes.
    fn size(&self) -> usize;
}

} // verus!
