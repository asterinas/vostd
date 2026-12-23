use vstd::prelude::*;
use vstd_extra::{ghost_tree::*, ownership::*};

use crate::specs::mm::page_table::*;

use crate::mm::page_table::*;

verus! {

impl<'a, 'rcu, C: PageTableConfig> Entry<'a, 'rcu, C> {
    /// Claiming one unused slot preserves entries that refer to other slots.
    pub proof fn lemma_allocated_node_preserves_disjoint_entries(
        old_child: EntryOwner<C>,
        new_child: EntryOwner<C>,
        r0: MetaRegionOwners,
        r1: MetaRegionOwners,
    )
        requires
            old_child.is_absent(),
            new_child.is_node(),
            new_child.inv(),
            r0.inv(),
            r1.inv(),
            r0.slots == r1.slots,
            // The only edge that moves is the one minted for the new child.
            r1.parentage_auth() == r0.parentage_auth(),
            forall|p: Paddr|
                p != new_child.meta_slot_paddr()->0 ==> (r0.parentage@.contains_key(p)
                    == #[trigger] r1.parentage@.contains_key(p)),
            forall|i: int|
                #![trigger r1.slot_owners[i]]
                i != frame_to_index(new_child.meta_slot_paddr()->0) ==> {
                    &&& r1.slot_owners[i].same_permissions(r0.slot_owners[i])
                    &&& r1.slot_owners[i].usage == r0.slot_owners[i].usage
                    &&& r1.slot_owners[i].slot_vaddr == r0.slot_owners[i].slot_vaddr
                    &&& r0.slot_owners[i].paths_in_pt.subset_of(r1.slot_owners[i].paths_in_pt)
                    &&& r0.slot_owners[i].usage is PageTable ==> r1.slot_owners[i].paths_in_pt
                        == r0.slot_owners[i].paths_in_pt
                },
            r1.contains(frame_to_index(new_child.meta_slot_paddr()->0)),
            0 < r1.ref_count(frame_to_index(new_child.meta_slot_paddr()->0)) <= REF_COUNT_MAX,
        ensures
            Self::metaregion_sound_neq_preserved(old_child, new_child, r0, r1),
    {
        broadcast use crate::specs::mm::frame::mapping::lemma_frame_to_index_injective;

        let idx = frame_to_index(new_child.meta_slot_paddr()->0);
        assert forall|entry: EntryOwner<C>|
            entry.inv() && entry.meta_slot_paddr_neq(new_child) && entry.metaregion_sound(
                r0,
            ) implies #[trigger] entry.metaregion_sound(r1) by {
            // Carry the minted edge into the intermediate region too, so the
            // slot change and the parentage change are each isolated to one
            // step.
            let intermediate = MetaRegionOwners {
                parentage: r1.parentage,
                ..r0.insert_slot_owner(new_child.meta_slot_paddr()->0, r1.slot_owners[idx])
            };
            assert(intermediate.inv());
            entry.lemma_metaregion_sound_one_slot_changed(r0, intermediate, idx);
            entry.lemma_metaregion_sound_frame_paths_changed(intermediate, r1);
        };
    }

    pub open spec fn invariants(self, owner: EntryOwner<C>, regions: MetaRegionOwners) -> bool {
        &&& owner.inv()
        &&& regions.inv()
        &&& self.wf(owner)
        &&& owner.is_node() ==> owner.node_permission is Some
        &&& owner.metaregion_sound(regions)
    }

    pub open spec fn node_matching(
        self,
        owner: EntryOwner<C>,
        parent_owner: NodeOwner<C>,
        guard: PageTableGuard<'rcu, C>,
    ) -> bool {
        &&& owner.is_node() ==> owner.node_permission is Some
        &&& parent_owner.level() == owner.parent_level
        &&& parent_owner.inv()
        &&& parent_owner.relate_guard(guard)
        &&& owner.match_pte(parent_owner.ptes()[self.idx as int], owner.parent_level)
        &&& owner.slot_snapshot() == parent_owner.slot_view@[self.idx as int]
    }

    pub open spec fn metaregion_sound_preserved(
        regions0: MetaRegionOwners,
        regions1: MetaRegionOwners,
    ) -> bool {
        OwnerSubtree::implies(
            |entry: EntryOwner<C>, path: TreePath<NR_ENTRIES>| entry.metaregion_sound(regions0),
            |entry: EntryOwner<C>, path: TreePath<NR_ENTRIES>| entry.metaregion_sound(regions1),
        )
    }

    pub open spec fn replace_nonpanic_condition(
        parent_owner: NodeOwner<C>,
        new_owner: EntryOwner<C>,
    ) -> bool {
        if new_owner.is_node() {
            parent_owner.level() - 1 == new_owner.node().level()
        } else if new_owner.is_frame() {
            parent_owner.level() == new_owner.parent_level
        } else {
            true
        }
    }

    /// How replacing a child moves the region's parentage: the old child's
    /// edge is retired, the new child's is minted, and no other node's
    /// changes hands.
    pub open spec fn parentage_replaced(
        old_entry_owner: EntryOwner<C>,
        new_entry_owner: EntryOwner<C>,
        regions0: MetaRegionOwners,
        regions1: MetaRegionOwners,
    ) -> bool {
        &&& regions1.parentage_auth() == regions0.parentage_auth()
        &&& forall|p: Paddr|
            #![trigger regions1.parentage@.contains_key(p)]
            !(old_entry_owner.is_node() && p == old_entry_owner.meta_slot_paddr()->0) && !(
            new_entry_owner.is_node() && p == new_entry_owner.meta_slot_paddr()->0)
                ==> regions1.parentage@.contains_key(p) == regions0.parentage@.contains_key(p)
    }

    pub open spec fn metaregion_sound_neq_preserved(
        old_entry_owner: EntryOwner<C>,
        new_entry_owner: EntryOwner<C>,
        regions0: MetaRegionOwners,
        regions1: MetaRegionOwners,
    ) -> bool {
        OwnerSubtree::implies(
            |entry: EntryOwner<C>, path: TreePath<NR_ENTRIES>|
                entry.meta_slot_paddr_neq(old_entry_owner) && entry.meta_slot_paddr_neq(
                    new_entry_owner,
                ) && entry.metaregion_sound(regions0),
            |entry: EntryOwner<C>, path: TreePath<NR_ENTRIES>| entry.metaregion_sound(regions1),
        )
    }

    /// Preservation for entries whose counted slot is disjoint from the old entry.
    /// Untracked physical aliases impose no counted-metadata exclusion.
    pub open spec fn metaregion_sound_neq_old_preserved(
        old_entry_owner: EntryOwner<C>,
        regions0: MetaRegionOwners,
        regions1: MetaRegionOwners,
    ) -> bool {
        OwnerSubtree::implies(
            |entry: EntryOwner<C>, path: TreePath<NR_ENTRIES>|
                entry.meta_slot_paddr_neq(old_entry_owner) && entry.metaregion_sound(regions0),
            |entry: EntryOwner<C>, path: TreePath<NR_ENTRIES>| entry.metaregion_sound(regions1),
        )
    }

    /// When `alloc_if_none` allocates a new node from an absent slot, all existing entries'
    /// `metaregion_sound` is preserved in the new regions.
    pub proof fn alloc_if_none_metaregion_sound_preserved(
        old_child: EntryOwner<C>,
        new_child: EntryOwner<C>,
        regions0: MetaRegionOwners,
        regions1: MetaRegionOwners,
    )
        requires
            old_child.is_absent(),
            old_child.inv(),
            new_child.is_node(),
            regions0.inv(),
            regions0.contains(frame_to_index(new_child.meta_slot_paddr()->0)),
            regions0.slot_owner(new_child.meta_slot_paddr()->0).ref_count() == REF_COUNT_UNUSED,
            Self::metaregion_sound_neq_preserved(old_child, new_child, regions0, regions1),
        ensures
            Self::metaregion_sound_preserved(regions0, regions1),
    {
        let new_idx = frame_to_index(new_child.meta_slot_paddr().unwrap());
        let f = PageTableOwner::<C>::metaregion_sound_pred(regions0);
        let g = PageTableOwner::<C>::metaregion_sound_pred(regions1);

        assert(old_child.meta_slot_paddr() is None);

        assert forall|entry: EntryOwner<C>, path: TreePath<NR_ENTRIES>|
            entry.inv() && f(entry, path) implies #[trigger] g(entry, path) by {
            if entry.meta_slot_paddr() is Some && entry.is_node() {
                EntryOwner::<C>::lemma_active_entry_not_in_free_pool(entry, regions0, new_idx);
            }
        };
    }

    pub open spec fn path_tracked_pred_preserved(
        regions0: MetaRegionOwners,
        regions1: MetaRegionOwners,
    ) -> bool {
        OwnerSubtree::implies(
            PageTableOwner::<C>::path_tracked_pred(regions0),
            PageTableOwner::<C>::path_tracked_pred(regions1),
        )
    }

    pub open spec fn new_owner_compatible(
        self,
        new_child: Child<C>,
        old_owner: EntryOwner<C>,
        new_owner: EntryOwner<C>,
        regions: MetaRegionOwners,
    ) -> bool {
        &&& old_owner.path == new_owner.path
        &&& old_owner.parent_level == new_owner.parent_level
        &&& new_owner.is_node() ==> {
            &&& regions.contains(frame_to_index(new_owner.meta_slot_paddr()->0))
            &&& regions.slot_owner(new_owner.meta_slot_paddr()->0).ref_count() != REF_COUNT_UNUSED
        }
    }

    pub open spec fn parent_perms_preserved(
        self,
        parent_owner0: NodeOwner<C>,
        parent_owner1: NodeOwner<C>,
    ) -> bool {
        &&& forall|i: int|
            0 <= i < NR_ENTRIES ==> i != self.idx ==> parent_owner0.ptes()[i]
                == parent_owner1.ptes()[i] && parent_owner0.slot_view@[i]
                == parent_owner1.slot_view@[i]
        &&& parent_owner1.slot_index == parent_owner0.slot_index
        &&& parent_owner1.level() == parent_owner0.level()
        &&& parent_owner1.tree_level == parent_owner0.tree_level
        &&& (parent_owner1.metadata == parent_owner0.metadata && parent_owner1.metadata_id
            == parent_owner0.metadata_id)
    }
}

} // verus!
