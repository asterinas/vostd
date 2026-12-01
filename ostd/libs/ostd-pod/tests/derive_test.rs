// SPDX-License-Identifier: MPL-2.0
#[macro_use]
extern crate ostd_pod;
use ostd_pod::{FromZeros, IntoBytes, Pod};

#[test]
fn pod_derive_simple() {
    #[repr(C)]
    #[derive(Clone, Copy, Debug, PartialEq, Pod)]
    struct S1 {
        a: u64,
        b: [u8; 8],
    }

    let s = S1 {
        a: 42,
        b: [1, 2, 3, 4, 5, 6, 7, 8],
    };
    let bytes = s.as_bytes();
    assert_eq!(bytes.len(), size_of::<S1>());

    let s2 = S1::from_bytes(bytes);
    assert_eq!(s, s2);
}

#[test]
fn pod_derive_generic() {
    #[repr(C)]
    #[derive(Clone, Copy, Debug, PartialEq, Pod)]
    struct Item<T: Pod> {
        value: T,
    }

    let item = Item { value: 5u64 };
    let bytes = item.as_bytes();
    assert_eq!(bytes.len(), size_of::<Item<u64>>());

    let item2 = Item::from_bytes(bytes);
    assert_eq!(item, item2);
}

#[test]
fn pod_derive_zeroed() {
    #[repr(C)]
    #[derive(Clone, Copy, Pod)]
    struct Data {
        x: u64,
        y: u64,
    }

    let zeroed = Data::new_zeroed();
    assert_eq!(zeroed.x, 0);
    assert_eq!(zeroed.y, 0);
}

#[test]
fn explicit_padding() {
    #[derive(Clone, Copy, Debug, PartialEq, Pod)]
    #[repr(C)]
    struct Explicit {
        a: u32,
        padding: [u8; 4],
        b: u64,
    }

    assert_eq!(core::mem::size_of::<Explicit>(), 16);
    assert_eq!(core::mem::offset_of!(Explicit, b), 8);
    let x = Explicit {
        a: 1,
        padding: [0; 4],
        b: 2,
    };
    let mut y = x;
    y.as_mut_bytes()[4] = 0xff;
    assert_eq!((x.a, x.b), (y.a, y.b));
    assert_ne!(x, y);
    assert_eq!(y.padding, [0xff, 0, 0, 0]);
    assert_ne!(x.as_bytes(), y.as_bytes());
}

#[test]
fn derive_const_generic() {
    #[derive(Debug, Clone, Copy, Pod, PartialEq, Eq)]
    #[repr(C)]
    pub struct Str<const N: usize>([u8; N]);

    let str = Str([0x42, 0x75, 0x66, 0x66, 0x65]);
    let bytes = str.as_bytes();
    assert_eq!(bytes, &[0x42, 0x75, 0x66, 0x66, 0x65]);

    let str2 = Str::from_bytes(bytes);
    assert_eq!(str, str2);
}

#[test]
fn prefix_read_ignores_trailing_bytes() {
    let bytes = [1, 2, 3, 4, 5, 6];
    assert_eq!(<[u8; 4]>::from_first_bytes(&bytes), [1, 2, 3, 4]);
}

#[test]
#[should_panic]
fn exact_read_rejects_trailing_bytes() {
    <[u8; 4]>::from_bytes(&[1, 2, 3, 4, 5]);
}

#[test]
#[should_panic]
fn prefix_read_rejects_short_input() {
    <[u8; 4]>::from_first_bytes(&[1, 2, 3]);
}
