// SPDX-License-Identifier: MPL-2.0
#[macro_use]
extern crate ostd_pod;

use vstd::prelude::*;
use vstd_extra::{
    external::zerocopy::{FromBytesSpecImpl, IntoBytesSpec, IntoBytesSpecImpl, pod_bytes},
    trusted_zerocopy_pod,
};

use ostd_pod::obeys_pod_model;

use ostd_pod::{FromZeros, IntoBytes, Pod};

verus! {

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Pod)]
struct S1 {
    a: u64,
    b: [u8; 8],
}

} // verus!
trusted_zerocopy_pod!(S1);

/* #[ktest] */
#[verus_spec]
fn pod_derive_simple() {
    let s = S1 {
        a: 42,
        b: [1, 2, 3, 4, 5, 6, 7, 8],
    };
    let bytes = s.as_bytes();
    assert_eq!(bytes.len(), core::mem::size_of::<S1>());

    let s2 = S1::from_bytes(bytes);
    proof! { assert(pod_bytes(s2) == bytes@); }
    assert_eq!(s, s2);
}

verus! {

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Pod)]
struct Item<T: Pod> {
    value: T,
}

} // verus!
verus! {

#[verifier::assume_external_impl]
impl<T: Pod> IntoBytesSpecImpl for Item<T> {
    uninterp spec fn object_bytes(&self) -> Seq<u8>;

    open spec fn obeys_into_bytes_spec() -> bool {
        obeys_pod_model::<T>()
    }
}

#[verifier::assume_external_impl]
impl<T: Pod> FromBytesSpecImpl for Item<T> {
    uninterp spec fn decode_bytes(bytes: Seq<u8>) -> Self;

    open spec fn read_result(bytes: Seq<u8>, value: Self) -> bool {
        IntoBytesSpec::object_bytes(&value) == bytes
    }

    open spec fn obeys_from_bytes_spec() -> bool {
        obeys_pod_model::<T>()
    }
}

} // verus!
/* #[ktest] */
#[verus_spec]
fn pod_derive_generic() {
    let item = Item { value: 5u64 };
    let bytes = item.as_bytes();
    assert_eq!(bytes.len(), core::mem::size_of::<Item<u64>>());

    let item2 = Item::from_bytes(bytes);
    proof! { assert(pod_bytes(item2) == bytes@); }
    assert_eq!(item, item2);
}

verus! {

#[repr(C)]
#[derive(Clone, Copy, Pod)]
struct Data {
    x: u64,
    y: u64,
}

} // verus!
trusted_zerocopy_pod!(Data);

/* #[ktest] */
#[verus_spec]
fn pod_derive_from_first_bytes() {
    let bytes = [1u8, 0, 0, 0, 0, 0, 0, 0, 0xff];
    let first = u64::from_first_bytes(&bytes);
    proof! { assert(pod_bytes(first) == bytes@[..size_of::<u64>()]); }
}

/* #[ktest] */
#[verus_spec]
fn pod_derive_zeroed() {
    let zeroed = Data::new_zeroed();
    assert_eq!(zeroed.x, 0);
    assert_eq!(zeroed.y, 0);
}
