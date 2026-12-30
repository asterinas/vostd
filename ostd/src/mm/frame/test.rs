// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

use crate::mm::UniqueFrame;
use crate::specs::mm::{
    embedding::list_store::tracked_empty_list_owner,
    frame::{
        linked_list::linked_list_owners::{CursorOwner, LinkOwner, LinkedListOwner},
        meta_owners::{typed_meta_value, typed_meta_wf},
        meta_region_owners::MetaRegionOwners,
        unique::UniqueFrameOwner,
    },
};

use super::{allocator::FrameAllocOptions, *};
use crate::{/* impl_frame_meta_for, impl_untyped_frame_meta_for, */ prelude::*};

verus! {

/// Typed mock metadata struct for testing
#[derive(Debug, Default)]
pub struct MockFrameMeta {
    value: u32,
}

/* impl_frame_meta_for!(MockFrameMeta); */

/// Untyped mock metadata struct for testing
#[derive(Debug, Default)]
#[repr(C, packed)]
pub struct MockUFrameMeta {
    value: u32,
}

/* impl_untyped_frame_meta_for!(MockUFrameMeta); */
} // verus!
// These tests assume sufficient memory for each marked frame allocation.
macro_rules! assume_frame_alloc_succeeds {
    ($regions:expr, $alloc:expr) => {{
        let result = #[verus_spec(with Tracked($regions))]
        $alloc;
        proof! { assume(result is Ok); }
        result
    }};
}

// Frame allocation and management tests
mod frame {
    use super::*;

    /* #[ktest] */
    #[verus_spec(
        with Tracked(regions): Tracked<&mut MetaRegionOwners>,
        requires old(regions).inv(),
        ensures final(regions).inv(),
    )]
    fn frame_allocation() {
        let meta = MockFrameMeta { value: 42 };
        let frame =
            assume_frame_alloc_succeeds!(regions, FrameAllocOptions::new().alloc_frame_with(meta))
                .expect("Failed to allocate single frame");
        assert_eq!(
            (#[verus_spec(with Tracked(None))]
            frame.meta())
            .value,
            42
        );
        assert_eq!(
            #[verus_spec(with Tracked(regions.slot_owners.tracked_borrow(frame.index())))]
            frame.reference_count(),
            1
        );
        assert_eq!(frame.size(), PAGE_SIZE);
        assert_eq!(frame.map_level(), 1);
    }

    /* #[ktest] */
    #[verus_spec(
        with Tracked(regions): Tracked<&mut MetaRegionOwners>,
        requires old(regions).inv(),
        ensures final(regions).inv(),
    )]
    fn frame_clone() {
        let meta = MockFrameMeta { value: 42 };
        let frame1 =
            assume_frame_alloc_succeeds!(regions, FrameAllocOptions::new().alloc_frame_with(meta))
                .expect("Failed to allocate single frame");
        let frame2 = verus_exec_expr! { frame1.clone(Tracked(regions)) };
        proof! {
            frame1.tracked_metadata_perm.borrow().tracked_borrow().agree(
                frame2.tracked_metadata_perm.borrow().tracked_borrow(),
            );
        }
        assert_eq!(frame1.start_paddr(), frame2.start_paddr());
        assert_eq!(
            (#[verus_spec(with Tracked(None))]
            frame1.meta())
            .value,
            (#[verus_spec(with Tracked(None))]
            frame2.meta())
            .value
        );
        assert_eq!(
            #[verus_spec(with Tracked(regions.slot_owners.tracked_borrow(frame1.index())))]
            frame1.reference_count(),
            2
        );
        assert_eq!(
            #[verus_spec(with Tracked(regions.slot_owners.tracked_borrow(frame2.index())))]
            frame2.reference_count(),
            2
        );
    }

    /* #[ktest] */
    #[verus_spec(
        with Tracked(regions): Tracked<&mut MetaRegionOwners>,
        requires old(regions).inv(),
        ensures final(regions).inv(),
    )]
    fn frame_drop() {
        let metadata = MockFrameMeta { value: 42 };
        let frame = assume_frame_alloc_succeeds!(
            regions,
            FrameAllocOptions::new().alloc_frame_with(metadata)
        )
        .expect("Failed to allocate single frame");
        let ref_count_before = #[verus_spec(with Tracked(regions.slot_owners.tracked_borrow(frame.index())))]
        frame.reference_count();
        let paddr_before = frame.start_paddr();
        assert_eq!(ref_count_before, 1);
        verus_exec_expr! { frame.drop(Tracked(regions)) }; /* drop(frame); */
        proof! {
            assert(regions.ref_count(frame_to_index(paddr_before)) == REF_COUNT_UNUSED);
        }
        let new_frame = assume_frame_alloc_succeeds!(
            regions,
            FrameAllocOptions::new().alloc_frame_with(MockFrameMeta { value: 42 })
        )
        .expect("Failed to allocate single frame");
        /* assert_eq!(new_frame.start_paddr(), paddr_before); */
        // No reuse guarantee.
        assert_eq!(
            #[verus_spec(with Tracked(regions.slot_owners.tracked_borrow(new_frame.index())))]
            new_frame.reference_count(),
            1
        );
        assert_eq!(
            (#[verus_spec(with Tracked(None))]
            new_frame.meta())
            .value,
            42
        );
    }

    /* #[ktest] */
    #[verus_spec(
        with Tracked(regions): Tracked<&mut MetaRegionOwners>,
        requires old(regions).inv(),
        ensures final(regions).inv(),
    )]
    fn frame_to_uframe() {
        let frame = assume_frame_alloc_succeeds!(
            regions,
            FrameAllocOptions::new().alloc_frame_with(MockUFrameMeta { value: 42 })
        )
        .unwrap();
        let uframe: UFrame = frame.into();
        assert_eq!(uframe.size(), PAGE_SIZE);
    }

    /*
    #[ktest]
    fn frame_conversions() {
        let frame = FrameAllocOptions::new()
            .alloc_frame_with(MockFrameMeta { value: 42 })
            .unwrap();
        let dyn_frame: Frame<dyn AnyFrameMeta> = frame.into();
        assert!(!dyn_frame.dyn_meta().is_untyped());
        let result: core::result::Result<Frame<MockFrameMeta>, _> = Frame::try_from(dyn_frame);
        assert!(result.is_ok());
        assert_eq!(result.unwrap().meta().value, 42);
    }*/
}

// Frame linked list tests
mod linked_list {
    use super::*;
    use crate::mm::frame::linked_list::{Link, LinkedList};

    /* #[ktest] */
    #[verus_spec(
        with Tracked(regions): Tracked<&mut MetaRegionOwners>,
        requires old(regions).inv(),
        ensures final(regions).inv(),
    )]
    fn linked_list_push_pop() {
        let alloc_options = FrameAllocOptions::new();
        let frame1 = assume_frame_alloc_succeeds!(
            regions,
            alloc_options.alloc_frame_with(Link::new(MockUFrameMeta { value: 1 }))
        )
        .unwrap();
        let frame2 = assume_frame_alloc_succeeds!(
            regions,
            alloc_options.alloc_frame_with(Link::new(MockUFrameMeta { value: 2 }))
        )
        .unwrap();
        let frame3 = assume_frame_alloc_succeeds!(
            regions,
            alloc_options.alloc_frame_with(Link::new(MockUFrameMeta { value: 3 }))
        )
        .unwrap();

        let mut list = LinkedList::new();
        proof_decl! {
            let tracked mut list_own = tracked_empty_list_owner::<MockUFrameMeta>();
        }
        proof! { reveal(LinkedListOwner::relate_region); }
        assert!(
            #[verus_spec(with Tracked(&list_own))]
            list.is_empty()
        );
        /* `try_from_shared` takes `Tracked(regions)` for verification.
         * Origin Rust: list.push_front(frame1.try_into().unwrap());
         */
        proof_decl! {
            let tracked mut owner1 = UniqueFrameOwner {
                meta_own: LinkOwner { slot_vaddr: frame1.slot_vaddr(), in_list: 0 },
                slot_index: frame1.index(),
            };
        }
        #[verus_spec(with Tracked(regions), Tracked(&mut list_own), Tracked(&mut owner1))]
        list.push_front(
            (#[verus_spec(with Tracked(regions))]
            UniqueFrame::try_from_shared(frame1))
            .unwrap(),
        );
        // 1
        /* Origin Rust: list.push_front(frame2.try_into().unwrap()); */
        proof_decl! {
            let ghost before_unique2 = *regions;
            let tracked mut owner2 = UniqueFrameOwner {
                meta_own: LinkOwner { slot_vaddr: frame2.slot_vaddr(), in_list: 0 },
                slot_index: frame2.index(),
            };
        }
        #[verus_spec(with Tracked({
            list_own.lemma_relate_region_preserved_external_change(before_unique2, *regions);
            &mut *regions
        }), Tracked(&mut list_own), Tracked(&mut owner2))]
        list.push_front(
            (#[verus_spec(with Tracked(regions))]
            UniqueFrame::try_from_shared(frame2))
            .unwrap(),
        );
        // 2 1
        /* Origin Rust: list.push_back(frame3.try_into().unwrap()); */
        proof_decl! {
            let ghost before_unique3 = *regions;
            let tracked mut owner3 = UniqueFrameOwner {
                meta_own: LinkOwner { slot_vaddr: frame3.slot_vaddr(), in_list: 0 },
                slot_index: frame3.index(),
            };
        }
        #[verus_spec(with Tracked({
            list_own.lemma_relate_region_preserved_external_change(before_unique3, *regions);
            &mut *regions
        }), Tracked(&mut list_own), Tracked(&mut owner3))]
        list.push_back(
            (#[verus_spec(with Tracked(regions))]
            UniqueFrame::try_from_shared(frame3))
            .unwrap(),
        );
        // 2 1 3
        assert_eq!(
            #[verus_spec(with Tracked(&list_own))]
            list.size(),
            3
        );

        proof_decl! { let tracked mut cursor_own = CursorOwner::tracked_front_owner(list_own); }
        let mut cursor = list.cursor_front_mut();
        // *2 1 3 ()
        assert_eq!(
            {
                (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
                cursor.current_meta())
                .unwrap()
                .value
            },
            2
        );
        #[verus_spec(with Tracked(&cursor_own), Tracked(&*regions))]
        cursor.move_next();
        proof! { cursor_own.index = cursor_own.move_next_owner_spec().index; }
        // 2 *1 3 ()
        assert_eq!(
            {
                (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
                cursor.current_meta())
                .unwrap()
                .value
            },
            1
        );
        #[verus_spec(with Tracked(&cursor_own), Tracked(&*regions))]
        cursor.move_next();
        proof! { cursor_own.index = cursor_own.move_next_owner_spec().index; }
        // 2 1 *3 ()
        assert_eq!(
            {
                (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
                cursor.current_meta())
                .unwrap()
                .value
            },
            3
        );
        #[verus_spec(with Tracked(&cursor_own), Tracked(&*regions))]
        cursor.move_next();
        proof! { cursor_own.index = cursor_own.move_next_owner_spec().index; }
        // 2 1 3 *()
        assert!(
            (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
            cursor.current_meta())
            .is_none()
        );

        assert_eq!(
            #[verus_spec(with Tracked(&cursor_own.list_own))]
            cursor.as_list().size(),
            3
        );

        proof_decl! {
            let tracked mut list_own = cursor_own.list_own;
            let tracked mut popped: Option<UniqueFrameOwner<Link<MockUFrameMeta>>>;
        }
        assert_eq!(
            {
                (#[verus_spec(with Tracked(popped.tracked_borrow()))]
                (#[verus_spec(with Tracked(regions), Tracked(&mut list_own) => Tracked(popped))]
                list.pop_front())
                .unwrap()
                .meta())
                .value
            },
            2
        );
        assert_eq!(
            #[verus_spec(with Tracked(&list_own))]
            list.size(),
            2
        );
        // 1 3
        assert_eq!(
            {
                (#[verus_spec(with Tracked(popped.tracked_borrow()))]
                (#[verus_spec(with Tracked(regions), Tracked(&mut list_own) => Tracked(popped))]
                list.pop_back())
                .unwrap()
                .meta())
                .value
            },
            3
        );
        assert_eq!(
            #[verus_spec(with Tracked(&list_own))]
            list.size(),
            1
        );
        // 1
        assert_eq!(
            {
                (#[verus_spec(with Tracked(popped.tracked_borrow()))]
                (#[verus_spec(with Tracked(regions), Tracked(&mut list_own) => Tracked(popped))]
                list.pop_front())
                .unwrap()
                .meta())
                .value
            },
            1
        );
        assert_eq!(
            #[verus_spec(with Tracked(&list_own))]
            list.size(),
            0
        );
    }

    /* #[ktest] */
    #[verus_spec(
        with Tracked(regions): Tracked<&mut MetaRegionOwners>,
        requires old(regions).inv(),
        ensures final(regions).inv(),
    )]
    fn linked_list_cursor_at() {
        let alloc_options = FrameAllocOptions::new();
        let frame1 = assume_frame_alloc_succeeds!(
            regions,
            alloc_options.alloc_frame_with(Link::new(MockUFrameMeta { value: 1 }))
        )
        .unwrap();
        let frame1_addr = frame1.start_paddr();
        let frame2 = assume_frame_alloc_succeeds!(
            regions,
            alloc_options.alloc_frame_with(Link::new(MockUFrameMeta { value: 2 }))
        )
        .unwrap();
        let frame2_addr = frame2.start_paddr();
        let frame3 = assume_frame_alloc_succeeds!(
            regions,
            alloc_options.alloc_frame_with(Link::new(MockUFrameMeta { value: 3 }))
        )
        .unwrap();
        let frame3_addr = frame3.start_paddr();

        let frame_outside = assume_frame_alloc_succeeds!(
            regions,
            alloc_options.alloc_frame_with(Link::new(MockUFrameMeta { value: 4 }))
        )
        .unwrap();

        let mut list = LinkedList::new();
        proof_decl! { let tracked mut list_own = tracked_empty_list_owner::<MockUFrameMeta>(); }
        proof! { reveal(LinkedListOwner::relate_region); }
        proof_decl! {
            let ghost before = *regions;
            let tracked mut frame_own = UniqueFrameOwner {
                meta_own: LinkOwner { slot_vaddr: frame1.slot_vaddr(), in_list: 0 },
                slot_index: frame1.index(),
            };
        }
        // Origin Rust: list.push_front(frame1.try_into().unwrap());
        #[verus_spec(with Tracked({
            list_own.lemma_relate_region_preserved_external_change(before, *regions);
            &mut *regions
        }), Tracked(&mut list_own), Tracked(&mut frame_own))]
        list.push_front(
            (#[verus_spec(with Tracked(regions))]
            UniqueFrame::try_from_shared(frame1))
            .unwrap(),
        );
        proof_decl! {
            let ghost before = *regions;
            let tracked mut frame_own = UniqueFrameOwner {
                meta_own: LinkOwner { slot_vaddr: frame2.slot_vaddr(), in_list: 0 },
                slot_index: frame2.index(),
            };
        }
        // Origin Rust: list.push_front(frame2.try_into().unwrap());
        #[verus_spec(with Tracked({
            list_own.lemma_relate_region_preserved_external_change(before, *regions);
            &mut *regions
        }), Tracked(&mut list_own), Tracked(&mut frame_own))]
        list.push_front(
            (#[verus_spec(with Tracked(regions))]
            UniqueFrame::try_from_shared(frame2))
            .unwrap(),
        );
        proof_decl! {
            let ghost before = *regions;
            let tracked mut frame_own = UniqueFrameOwner {
                meta_own: LinkOwner { slot_vaddr: frame3.slot_vaddr(), in_list: 0 },
                slot_index: frame3.index(),
            };
        }
        // Origin Rust: list.push_front(frame3.try_into().unwrap());
        #[verus_spec(with Tracked({
            list_own.lemma_relate_region_preserved_external_change(before, *regions);
            &mut *regions
        }), Tracked(&mut list_own), Tracked(&mut frame_own))]
        list.push_front(
            (#[verus_spec(with Tracked(regions))]
            UniqueFrame::try_from_shared(frame3))
            .unwrap(),
        );

        proof! {
            broadcast use group_page_meta;
            assert(meta_to_index(list_own.list[0].slot_vaddr) == frame_to_index(frame3_addr));
            assert(meta_to_index(list_own.list[1].slot_vaddr) == frame_to_index(frame2_addr));
            assert(meta_to_index(list_own.list[2].slot_vaddr) == frame_to_index(frame1_addr));
        }
        assert!(
            !(#[verus_spec(with Tracked(&*regions), Tracked(&list_own))]
            list.contains(frame_outside.start_paddr()))
        );
        proof_decl! { let tracked mut co: Option<CursorOwner<MockUFrameMeta>>; }
        assert!(
            (#[verus_spec(with Tracked(&*regions), Tracked(&mut list_own) => Tracked(co))]
            list.cursor_mut_at(frame_outside.start_paddr()))
            .is_none()
        );

        assert!(
            (#[verus_spec(with Tracked(&*regions), Tracked(&list_own))]
            list.contains(frame1_addr))
        );
        assert!(
            (#[verus_spec(with Tracked(&*regions), Tracked(&list_own))]
            list.contains(frame2_addr))
        );
        assert!(
            (#[verus_spec(with Tracked(&*regions), Tracked(&list_own))]
            list.contains(frame3_addr))
        );

        let mut cursor =
            (#[verus_spec(with Tracked(&*regions), Tracked(&mut list_own) => Tracked(co))]
            list.cursor_mut_at(frame1_addr))
            .unwrap();
        proof_decl! { let tracked mut cursor_own = co.tracked_unwrap(); }
        assert_eq!(
            {
                (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
                cursor.current_meta())
                .unwrap()
                .value
            },
            1
        );
        proof! { list_own = cursor_own.list_own; }
        let mut cursor =
            (#[verus_spec(with Tracked(&*regions), Tracked(&mut list_own) => Tracked(co))]
            list.cursor_mut_at(frame2_addr))
            .unwrap();
        proof_decl! { let tracked mut cursor_own = co.tracked_unwrap(); }
        assert_eq!(
            {
                (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
                cursor.current_meta())
                .unwrap()
                .value
            },
            2
        );
        proof! { list_own = cursor_own.list_own; }
        let mut cursor =
            (#[verus_spec(with Tracked(&*regions), Tracked(&mut list_own) => Tracked(co))]
            list.cursor_mut_at(frame3_addr))
            .unwrap();
        proof_decl! { let tracked mut cursor_own = co.tracked_unwrap(); }
        assert_eq!(
            {
                (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
                cursor.current_meta())
                .unwrap()
                .value
            },
            3
        );
    }

    /* #[ktest] */
    #[verus_verify(spinoff_prover)]
    #[verus_spec(
        with Tracked(regions): Tracked<&mut MetaRegionOwners>,
        requires old(regions).inv(),
        ensures final(regions).inv(),
    )]
    fn linked_list_cursor_ops() {
        let alloc_options = FrameAllocOptions::new();
        let frame1 = assume_frame_alloc_succeeds!(
            regions,
            alloc_options.alloc_frame_with(Link::new(MockUFrameMeta { value: 1 }))
        )
        .unwrap();
        let frame2 = assume_frame_alloc_succeeds!(
            regions,
            alloc_options.alloc_frame_with(Link::new(MockUFrameMeta { value: 2 }))
        )
        .unwrap();
        let frame3 = assume_frame_alloc_succeeds!(
            regions,
            alloc_options.alloc_frame_with(Link::new(MockUFrameMeta { value: 3 }))
        )
        .unwrap();
        let frame4 = assume_frame_alloc_succeeds!(
            regions,
            alloc_options.alloc_frame_with(Link::new(MockUFrameMeta { value: 4 }))
        )
        .unwrap();
        let frame5 = assume_frame_alloc_succeeds!(
            regions,
            alloc_options.alloc_frame_with(Link::new(MockUFrameMeta { value: 5 }))
        )
        .unwrap();

        let mut list = LinkedList::new();
        proof_decl! { let tracked mut list_own = tracked_empty_list_owner::<MockUFrameMeta>(); }
        proof! {
            assert(list_own.relate_region(*regions)) by { reveal(LinkedListOwner::relate_region); }
        }
        assert!(
            (#[verus_spec(with Tracked(&list_own))]
            list.is_empty())
        );
        proof_decl! {
            let ghost before = *regions;
            let tracked mut frame_own = UniqueFrameOwner {
                meta_own: LinkOwner { slot_vaddr: frame1.slot_vaddr(), in_list: 0 },
                slot_index: frame1.index(),
            };
        }
        // Origin Rust: list.push_front(frame1.try_into().unwrap());
        #[verus_spec(with Tracked({
            list_own.lemma_relate_region_preserved_external_change(before, *regions);
            &mut *regions
        }), Tracked(&mut list_own), Tracked(&mut frame_own))]
        list.push_front(
            (#[verus_spec(with Tracked(regions))]
            UniqueFrame::try_from_shared(frame1))
            .unwrap(),
        );
        // 1 *()
        proof_decl! {
            let ghost before = *regions;
            let tracked mut frame_own = UniqueFrameOwner {
                meta_own: LinkOwner { slot_vaddr: frame2.slot_vaddr(), in_list: 0 },
                slot_index: frame2.index(),
            };
        }
        // Origin Rust: list.push_front(frame2.try_into().unwrap());
        #[verus_spec(with Tracked({
            list_own.lemma_relate_region_preserved_external_change(before, *regions);
            &mut *regions
        }), Tracked(&mut list_own), Tracked(&mut frame_own))]
        list.push_front(
            (#[verus_spec(with Tracked(regions))]
            UniqueFrame::try_from_shared(frame2))
            .unwrap(),
        );
        // 2 *1 ()
        assert_eq!(
            (#[verus_spec(with Tracked(&list_own))]
            list.size()),
            2
        );

        proof_decl! { let tracked mut cursor_own = CursorOwner::tracked_front_owner(list_own); }
        let mut cursor = list.cursor_front_mut();
        // *2 1 ()
        assert_eq!(
            {
                (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
                cursor.current_meta())
                .unwrap()
                .value
            },
            2
        );
        #[verus_spec(with Tracked(&cursor_own), Tracked(&*regions))]
        cursor.move_next();
        proof! { cursor_own.index = cursor_own.move_next_owner_spec().index; }
        // 2 *1 ()
        assert_eq!(
            {
                (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
                cursor.current_meta())
                .unwrap()
                .value
            },
            1
        );
        proof_decl! {
            let ghost before = *regions;
            let tracked mut frame_own = UniqueFrameOwner {
                meta_own: LinkOwner { slot_vaddr: frame3.slot_vaddr(), in_list: 0 },
                slot_index: frame3.index(),
            };
        }
        // Origin Rust: cursor.insert_before(frame3.try_into().unwrap());
        #[verus_spec(with Tracked({
            cursor_own.list_own.lemma_relate_region_preserved_external_change(before, *regions);
            &mut *regions
        }), Tracked(&mut cursor_own), Tracked(&mut frame_own))]
        cursor.insert_before(
            (#[verus_spec(with Tracked(regions))]
            UniqueFrame::try_from_shared(frame3))
            .unwrap(),
        );
        // 2 3 *1 ()
        assert_eq!(
            {
                (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
                cursor.current_meta())
                .unwrap()
                .value
            },
            1
        );
        proof_decl! {
            let ghost before = *regions;
            let tracked mut frame_own = UniqueFrameOwner {
                meta_own: LinkOwner { slot_vaddr: frame4.slot_vaddr(), in_list: 0 },
                slot_index: frame4.index(),
            };
        }
        // Origin Rust: cursor.insert_before(frame4.try_into().unwrap());
        #[verus_spec(with Tracked({
            cursor_own.list_own.lemma_relate_region_preserved_external_change(before, *regions);
            &mut *regions
        }), Tracked(&mut cursor_own), Tracked(&mut frame_own))]
        cursor.insert_before(
            (#[verus_spec(with Tracked(regions))]
            UniqueFrame::try_from_shared(frame4))
            .unwrap(),
        );
        // 2 3 4 *1 ()
        assert_eq!(
            {
                (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
                cursor.current_meta())
                .unwrap()
                .value
            },
            1
        );
        #[verus_spec(with Tracked(&cursor_own), Tracked(&*regions))]
        cursor.move_next();
        proof! { cursor_own.index = cursor_own.move_next_owner_spec().index; }
        // 2 3 4 1 *()
        assert!(
            (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
            cursor.current_meta())
            .is_none()
        );
        proof_decl! {
            let ghost before = *regions;
            let tracked mut frame_own = UniqueFrameOwner {
                meta_own: LinkOwner { slot_vaddr: frame5.slot_vaddr(), in_list: 0 },
                slot_index: frame5.index(),
            };
        }
        // Origin Rust: cursor.insert_before(frame5.try_into().unwrap());
        #[verus_spec(with Tracked({
            cursor_own.list_own.lemma_relate_region_preserved_external_change(before, *regions);
            &mut *regions
        }), Tracked(&mut cursor_own), Tracked(&mut frame_own))]
        cursor.insert_before(
            (#[verus_spec(with Tracked(regions))]
            UniqueFrame::try_from_shared(frame5))
            .unwrap(),
        );
        proof! {
            assert(cursor_own.list_own.values() == seq![
                MockUFrameMeta { value: 2 }, MockUFrameMeta { value: 3 },
                MockUFrameMeta { value: 4 }, MockUFrameMeta { value: 1 },
                MockUFrameMeta { value: 5 },
            ]);
        }
        // 2 3 4 1 5 *()
        assert!(
            (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
            cursor.current_meta())
            .is_none()
        );

        assert_eq!(
            (#[verus_spec(with Tracked(&cursor_own.list_own))]
            cursor.as_list().size()),
            5
        );

        proof_decl! { let tracked list_own = cursor_own.list_own; }
        proof_decl! { let tracked mut cursor_own = CursorOwner::tracked_front_owner(list_own); }
        let mut cursor = list.cursor_front_mut();
        assert_eq!(
            {
                (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
                cursor.current_meta())
                .unwrap()
                .value
            },
            2
        );
        #[verus_spec(with Tracked(&cursor_own), Tracked(&*regions))]
        cursor.move_next();
        proof! { cursor_own.index = cursor_own.move_next_owner_spec().index; }
        assert_eq!(
            {
                (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
                cursor.current_meta())
                .unwrap()
                .value
            },
            3
        );
        #[verus_spec(with Tracked(&cursor_own), Tracked(&*regions))]
        cursor.move_next();
        proof! { cursor_own.index = cursor_own.move_next_owner_spec().index; }
        assert_eq!(
            {
                (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
                cursor.current_meta())
                .unwrap()
                .value
            },
            4
        );
        #[verus_spec(with Tracked(&cursor_own), Tracked(&*regions))]
        cursor.move_next();
        proof! { cursor_own.index = cursor_own.move_next_owner_spec().index; }
        assert_eq!(
            {
                (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
                cursor.current_meta())
                .unwrap()
                .value
            },
            1
        );
        #[verus_spec(with Tracked(&cursor_own), Tracked(&*regions))]
        cursor.move_next();
        proof! { cursor_own.index = cursor_own.move_next_owner_spec().index; }
        assert_eq!(
            {
                (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
                cursor.current_meta())
                .unwrap()
                .value
            },
            5
        );
        #[verus_spec(with Tracked(&cursor_own), Tracked(&*regions))]
        cursor.move_next();
        proof! { cursor_own.index = cursor_own.move_next_owner_spec().index; }
        assert!(
            (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
            cursor.current_meta())
            .is_none()
        );
        // 2 3 4 1 5 *()

        #[verus_spec(with Tracked(&cursor_own), Tracked(&*regions))]
        cursor.move_prev();
        proof! { cursor_own.index = cursor_own.move_prev_owner_spec().index; }
        // 2 3 4 1 *5 ()
        assert_eq!(
            {
                (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
                cursor.current_meta())
                .unwrap()
                .value
            },
            5
        );
        #[verus_spec(with Tracked(&cursor_own), Tracked(&*regions))]
        cursor.move_prev();
        proof! { cursor_own.index = cursor_own.move_prev_owner_spec().index; }
        // 2 3 4 *1 5 ()
        assert_eq!(
            {
                (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
                cursor.current_meta())
                .unwrap()
                .value
            },
            1
        );

        proof_decl! { let tracked popped: Option<UniqueFrameOwner<Link<MockUFrameMeta>>>; }
        let frame1 =
            (#[verus_spec(with Tracked(regions), Tracked(&mut cursor_own) => Tracked(popped))]
            cursor.take_current())
            .unwrap();
        // 2 3 4 *5 ()
        assert_eq!(
            {
                (#[verus_spec(with Tracked(popped.tracked_borrow()))]
                frame1.meta())
                .value
            },
            1
        );
        assert_eq!(
            {
                (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
                cursor.current_meta())
                .unwrap()
                .value
            },
            5
        );
        #[verus_spec(with Tracked(&cursor_own), Tracked(&*regions))]
        cursor.move_next();
        proof! { cursor_own.index = cursor_own.move_next_owner_spec().index; }
        // 2 3 4 5 *()
        assert!(
            (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
            cursor.current_meta())
            .is_none()
        );
        #[verus_spec(with Tracked(&cursor_own), Tracked(&*regions))]
        cursor.move_prev();
        proof! { cursor_own.index = cursor_own.move_prev_owner_spec().index; }
        // 2 3 4 *5 ()
        assert_eq!(
            {
                (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
                cursor.current_meta())
                .unwrap()
                .value
            },
            5
        );
        #[verus_spec(with Tracked(&cursor_own), Tracked(&*regions))]
        cursor.move_prev();
        proof! { cursor_own.index = cursor_own.move_prev_owner_spec().index; }
        // 2 3 *4 5 ()
        assert_eq!(
            {
                (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
                cursor.current_meta())
                .unwrap()
                .value
            },
            4
        );
        #[verus_spec(with Tracked(&cursor_own), Tracked(&*regions))]
        cursor.move_prev();
        proof! { cursor_own.index = cursor_own.move_prev_owner_spec().index; }
        // 2 *3 4 5 ()
        assert_eq!(
            {
                (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
                cursor.current_meta())
                .unwrap()
                .value
            },
            3
        );
        #[verus_spec(with Tracked(&cursor_own), Tracked(&*regions))]
        cursor.move_prev();
        proof! { cursor_own.index = cursor_own.move_prev_owner_spec().index; }
        // *2 3 4 5 ()
        assert_eq!(
            {
                (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
                cursor.current_meta())
                .unwrap()
                .value
            },
            2
        );

        proof_decl! { let tracked popped: Option<UniqueFrameOwner<Link<MockUFrameMeta>>>; }
        let frame2 =
            (#[verus_spec(with Tracked(regions), Tracked(&mut cursor_own) => Tracked(popped))]
            cursor.take_current())
            .unwrap();
        // *3 4 5 ()
        assert_eq!(
            {
                (#[verus_spec(with Tracked(popped.tracked_borrow()))]
                frame2.meta())
                .value
            },
            2
        );
        assert_eq!(
            {
                (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
                cursor.current_meta())
                .unwrap()
                .value
            },
            3
        );
        #[verus_spec(with Tracked(&cursor_own), Tracked(&*regions))]
        cursor.move_next();
        proof! { cursor_own.index = cursor_own.move_next_owner_spec().index; }
        // 3 *4 5 ()
        assert_eq!(
            {
                (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
                cursor.current_meta())
                .unwrap()
                .value
            },
            4
        );
        #[verus_spec(with Tracked(&cursor_own), Tracked(&*regions))]
        cursor.move_next();
        proof! { cursor_own.index = cursor_own.move_next_owner_spec().index; }
        // 3 4 *5 ()
        assert_eq!(
            {
                (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
                cursor.current_meta())
                .unwrap()
                .value
            },
            5
        );
        // 3 4 *()
        proof_decl! { let tracked popped: Option<UniqueFrameOwner<Link<MockUFrameMeta>>>; }
        let frame5 =
            (#[verus_spec(with Tracked(regions), Tracked(&mut cursor_own) => Tracked(popped))]
            cursor.take_current())
            .unwrap();
        assert_eq!(
            {
                (#[verus_spec(with Tracked(popped.tracked_borrow()))]
                frame5.meta())
                .value
            },
            5
        );
        assert!(
            (#[verus_spec(with Tracked(&mut cursor_own), Tracked(&*regions))]
            cursor.current_meta())
            .is_none()
        );

        proof! {
            assert(cursor_own.list_own.values()[0].value == 3);
            assert(cursor_own.list_own.values()[1].value == 4);
        }
        assert_eq!(
            (#[verus_spec(with Tracked(&cursor_own.list_own))]
            cursor.as_list().size()),
            2
        );
    }
}

// Segment tests
mod segment {
    use super::*;
    use crate::{Error, mm::USegment};

    /*
    #[ktest]
    fn segment_creation() {
        let range = 512 * PAGE_SIZE..1024 * PAGE_SIZE;
        let segment = FrameAllocOptions::new()
            .alloc_segment(range.len() / PAGE_SIZE)
            .expect("Failed to allocate segment");
        assert_eq!(segment.size(), range.len());
        assert_eq!(segment.end_paddr() - segment.start_paddr(), range.len());
    }

    #[ktest]
    #[should_panic]
    fn max_segment_creation() {
        // Upstream FrameAllocator panics when attempting to allocate a segment with usize::MAX frames
        let max_frames = usize::MAX;
        let _ = FrameAllocOptions::new().alloc_segment(max_frames);
    }

    #[ktest]
    fn empty_segment_creation() {
        let result = FrameAllocOptions::new().alloc_segment(0);
        assert!(
            matches!(result, Err(Error::InvalidArgs)),
            "Expected `InvalidArgs` error when allocating a zero-sized segment"
        );
    }

    #[ktest]
    fn zeroed_segment_creation() {
        let segment = FrameAllocOptions::new()
            .zeroed(true)
            .alloc_segment(1)
            .expect("Failed to allocate segment");
        let mut reader = segment.reader();
        let mut buffer = [0; PAGE_SIZE];
        reader.read(&mut buffer.as_mut_slice().into());
        assert!(buffer.iter().all(|&x| x == 0));
    }

    #[ktest]
    fn segment_split() {
        let total_frames = 2;
        let segment = FrameAllocOptions::new()
            .alloc_segment(total_frames)
            .expect("Failed to allocate segment");
        let (first, second) = segment.split(PAGE_SIZE);
        assert_eq!(first.size(), PAGE_SIZE);
        assert_eq!(second.size(), PAGE_SIZE);
    }

    #[ktest]
    fn segment_slice() {
        let total_frames = 3;
        let segment = FrameAllocOptions::new()
            .alloc_segment(total_frames)
            .expect("Failed to allocate segment");
        let slice = segment.slice(&(PAGE_SIZE..PAGE_SIZE * 2));
        assert_eq!(slice.size(), PAGE_SIZE);
        assert_eq!(slice.start_paddr(), segment.start_paddr() + PAGE_SIZE);
    }

    #[ktest]
    fn segment_iteration() {
        let total_frames = 2;
        let segment = FrameAllocOptions::new()
            .alloc_segment_with(total_frames, |_| MockFrameMeta { value: 42 })
            .expect("Failed to allocate segment");
        let mut count = 0;
        for frame in segment {
            assert_eq!(frame.meta().value, 42);
            count += 1;
        }
        assert_eq!(count, total_frames);
    }

    #[ktest]
    #[should_panic]
    fn invalid_segment_split() {
        let total_frames = 2;
        let segment = FrameAllocOptions::new()
            .alloc_segment(total_frames)
            .expect("Failed to allocate segment");
        // Attempts to split at zero, which should panic
        segment.split(0);
    }

    #[ktest]
    fn segment_to_usegment() {
        let options = FrameAllocOptions::new();
        let segment = options.alloc_segment(1).unwrap();
        let dyn_segment: Segment<dyn AnyFrameMeta> = segment.clone().into();
        let result: core::result::Result<USegment, Segment<_>> = USegment::try_from(dyn_segment);
        assert!(result.is_ok());
        let usegment = result.unwrap();
        assert_eq!(usegment.size(), PAGE_SIZE);
        assert_eq!(usegment.start_paddr(), segment.start_paddr());
    }

    #[ktest]
    fn segment_to_segment() {
        let options = FrameAllocOptions::new();
        let segment = options
            .alloc_segment_with(1, |_| MockFrameMeta { value: 42 })
            .unwrap();
        let dyn_segment: Segment<dyn AnyFrameMeta> = segment.into();
        let result: core::result::Result<Segment<MockFrameMeta>, Segment<_>> =
            Segment::try_from(dyn_segment);
        assert!(result.is_ok());
        let segment = result.unwrap();
        assert_eq!(segment.size(), PAGE_SIZE);
        for frame in segment {
            assert_eq!(frame.meta().value, 42);
        }
    }

    */
    /* #[ktest] */
    #[verus_spec(
        with Tracked(regions): Tracked<&mut MetaRegionOwners>,
        requires old(regions).inv(),
        ensures final(regions).inv(),
    )]
    fn frame_to_segment() {
        let frame = assume_frame_alloc_succeeds!(
            regions,
            FrameAllocOptions::new().alloc_frame_with(MockFrameMeta { value: 42 })
        )
        .unwrap();
        let paddr = frame.start_paddr();
        proof_decl! { let ghost allocated_frame = frame; }
        proof! { Segment::<MockFrameMeta>::lemma_from_frame(frame); }
        let segment: Segment<MockFrameMeta> = frame.into();
        assert_eq!(segment.size(), PAGE_SIZE);
        assert_eq!(segment.start_paddr(), paddr);
        #[verus_spec(it =>
            invariant
                regions.inv(),
                it.seq() == seq![allocated_frame],
                allocated_frame.inv(),
                typed_meta_wf::<MockFrameMeta>(allocated_frame.slot_perm(), allocated_frame.metadata_perm()),
                typed_meta_value::<MockFrameMeta>(allocated_frame.metadata_perm()).value == 42,
        )]
        for frame in segment {
            assert_eq!(
                (#[verus_spec(with Tracked(None))]
                frame.meta())
                .value,
                42
            );
        }
    }

    /*
    #[ktest]
    fn segment_drop() {
        let options = FrameAllocOptions::new();
        let segment = options.alloc_segment(1).unwrap();
        let paddr_before = segment.start_paddr();
        drop(segment);
        let new_segment = options.alloc_segment(1).unwrap();
        assert_eq!(new_segment.start_paddr(), paddr_before);
    }
    */
}

/*
// Untyped frame/segment tests
mod untyped {
    use super::*;

    #[ktest]
    fn untyped_frame_reader_writer() {
        let frame = FrameAllocOptions::new()
            .alloc_frame_with(())
            .expect("Failed to allocate frame");

        // Tests the frame reader
        let mut reader = frame.reader();
        assert_eq!(reader.remain(), PAGE_SIZE);

        // Tests the frame writer
        let mut writer = frame.writer();
        assert_eq!(writer.avail(), PAGE_SIZE);

        // Writes data to the frame
        let data = [0xAA; 128];
        writer.write(&mut data.as_slice().into());

        // Reads data back
        let mut buffer = [0; 128];
        reader.read(&mut buffer.as_mut_slice().into());
        assert_eq!(buffer, data);
    }

    #[ktest]
    fn untyped_segment_reader_writer() {
        let segment = FrameAllocOptions::new()
            .alloc_segment(2)
            .expect("Failed to allocate segment");

        // Tests the segment reader
        let mut reader = segment.reader();
        assert_eq!(reader.remain(), 2 * PAGE_SIZE);

        // Tests the segment writer
        let mut writer = segment.writer();
        assert_eq!(writer.avail(), 2 * PAGE_SIZE);

        // Writes data to the segment
        let data = [0xBB; 256];
        writer.write(&mut data.as_slice().into());

        // Reads data back
        let mut buffer = [0; 256];
        reader.read(&mut buffer.as_mut_slice().into());
        assert_eq!(buffer, data);
    }
}
*/

mod frame_ref {
    use super::*;
    use crate::sync::non_null::NonNullPtr;

    /* #[ktest] */
    #[verus_spec(
        with Tracked(regions): Tracked<&mut MetaRegionOwners>,
        requires old(regions).inv(),
        ensures final(regions).inv(),
    )]
    fn frame_ref_preserves_refcnt() {
        let init_val = 42;
        let frame = assume_frame_alloc_succeeds!(
            regions,
            FrameAllocOptions::new().alloc_frame_with(MockUFrameMeta { value: init_val })
        )
        .expect("Failed to allocate frame");

        assert_eq!(
            #[verus_spec(with Tracked(regions.slot_owners.tracked_borrow(frame.index())))]
            frame.reference_count(),
            1
        );

        {
            let frame_ref = frame.borrow();
            assert_eq!(
                {
                    (#[verus_spec(with Tracked(Some(frame.tracked_metadata_perm.borrow().tracked_borrow().tracked_borrow())))]
                frame_ref.meta()).value
                },
                init_val
            );
            assert_eq!(
                #[verus_spec(with Tracked(regions.slot_owners.tracked_borrow(frame.index())))]
                frame_ref.reference_count(),
                1
            );
            assert_eq!(
                #[verus_spec(with Tracked(regions.slot_owners.tracked_borrow(frame.index())))]
                frame.reference_count(),
                1
            );
        }

        assert_eq!(
            #[verus_spec(with Tracked(regions.slot_owners.tracked_borrow(frame.index())))]
            frame.reference_count(),
            1
        );
    }

    /* #[ktest] */
    #[verus_spec(
        with Tracked(regions): Tracked<&mut MetaRegionOwners>,
        requires old(regions).inv(),
        ensures final(regions).inv(),
    )]
    fn frame_impls_non_null_ptr() {
        let init_val = 42;
        let frame = assume_frame_alloc_succeeds!(
            regions,
            FrameAllocOptions::new().alloc_frame_with(MockUFrameMeta { value: init_val })
        )
        .expect("Failed to allocate frame");
        let ptr = frame.start_paddr();
        let uframe: /* UFrame */ Frame<MockUFrameMeta> = frame.into();

        // Converts and retrieves the frame from raw pointer
        let (raw_ptr, permission) = NonNullPtr::into_raw(uframe);
        let frame_from_raw: Frame<MockUFrameMeta> = unsafe {
            verus_exec_expr! { NonNullPtr::from_raw(raw_ptr.cast(), permission) }
        };
        assert_eq!(frame_from_raw.start_paddr(), ptr);
        assert_eq!(
            {
                (#[verus_spec(with Tracked(None))]
                frame_from_raw.meta())
                .value
            },
            init_val
        );

        // References the frame from raw pointer
        let (raw_ptr, ref_permission) = verus_exec_expr! {
            Frame::ref_as_raw(frame_from_raw.borrow())
        };
        let frame_ref: FrameRef<MockUFrameMeta> = unsafe {
            verus_exec_expr! { Frame::raw_as_ref(raw_ptr.cast(), ref_permission) }
        };
        assert_eq!(frame_ref.start_paddr(), ptr);
    }
}
