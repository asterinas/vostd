use vstd::{atomic::*, modes::tracked_swap, prelude::*, seq_lib::*, set_lib::*, simple_pptr::*};
use vstd::std_specs::convert::{IntoSpecImpl, TryFromSpecImpl};
use vstd_extra::{
    ownership::*,
    typing::tagged::MaxSize,
};

use crate::specs::{
    arch::MAX_NR_PAGES,
    mm::frame::{
        mapping::meta_to_index, meta_owners::*, meta_region_owners::MetaRegionOwners,
        unique::UniqueFrameOwner,
    },
};

use super::*;
use crate::mm::{
    Vaddr,
    frame::{
        linked_list::{CursorMut, Link, LinkedList},
        meta::{AnyFrameMeta, META_SLOT_SIZE, MetaSlot, REF_COUNT_UNIQUE},
        unique::UniqueFrame,
    },
    kspace::FRAME_METADATA_RANGE,
};
use core::marker::PhantomData;

verus! {

/// Bytes available to a link's inner metadata.
///
/// The slot is [`META_STORAGE_SIZE`]; a link spends two words on its neighbours
/// and the rest is the metadata it wraps. This is upstream's budget exactly --
/// upstream's `Link` is two niche-optimised pointers beside an `M`.
/// `Option<Paddr>` is 16 bytes, not 8: `Option<usize>` has no niche. Two of those
/// and the slot's 40 bytes leave this much for the metadata a link wraps.
///
/// It is less than upstream gets, and the reason is worth recording. Upstream's
/// `Link` holds `Option<NonNull<_>>`, which niche-optimises to 8 bytes a side
/// because `NonNull` excludes zero *by construction*, leaving 24. Substituting a
/// sentinel address here recovers those 16 bytes but breaks [`MaxSize`]'s
/// round-trip law, which is unconditional: a link whose neighbour sat at the
/// sentinel would
/// encode to "absent" and not decode back to itself. `Option` is what buys the
/// unconditional law, and 16 bytes a side is its price. Reaching 24 needs a type
/// that excludes a value rather than a constant that is merely unusual --
/// `NonZeroUsize`, whose `vstd` specification is behind the `nonzero_internals`
/// feature and not enabled here.
pub const LINK_INNER_SIZE: usize = META_STORAGE_SIZE - 2 * 16;

/// Representation of a link as stored in the metadata slot.
///
/// Two neighbour addresses plus [`LINK_INNER_SIZE`] bytes of inner metadata, which
/// fills the slot exactly.
/// Storable in a slot. The inner `M` rides along inside the stored value
/// rather than being decoded out of a nested byte range, so `LINK_INNER_SIZE`
/// survives only as the size budget `M` must fit.
impl<M: AnyFrameMeta + MaxSize<LINK_INNER_SIZE>> MaxSize<{ META_STORAGE_SIZE }> for Link<M> {
    /// Axiomatized: a layout fact.
    #[verifier::external_body]
    proof fn size_correct() {
    }
}

pub ghost struct LinkModel {
    pub slot_vaddr: Vaddr,
}

impl Inv for LinkModel {
    open spec fn inv(self) -> bool {
        true
    }
}

pub tracked struct LinkOwner {
    pub ghost slot_vaddr: Vaddr,
    pub ghost in_list: u64,
}

impl Inv for LinkOwner {
    open spec fn inv(self) -> bool {
        true
    }
}

impl View for LinkOwner {
    type V = LinkModel;

    open spec fn view(&self) -> Self::V {
        LinkModel { slot_vaddr: self.slot_vaddr }
    }
}

impl InvView for LinkOwner {
    proof fn view_preserves_inv(self) {
    }
}

impl<M: AnyFrameMeta + MaxSize<LINK_INNER_SIZE>> OwnerOf for Link<M> {
    type Owner = LinkOwner;

    open spec fn wf(self, owner: Self::Owner) -> bool {
        true
        //        &&& owner.self_perm@.mem_contents().value() == self
        //        &&& owner.next == self.next
        //        &&& owner.prev == self.prev

    }
}

pub ghost struct LinkedListModel {
    pub list: Seq<LinkModel>,
}

impl LinkedListModel {
    pub open spec fn front(self) -> Option<LinkModel> {
        if self.list.len() > 0 {
            Some(self.list[0])
        } else {
            None
        }
    }

    pub open spec fn back(self) -> Option<LinkModel> {
        if self.list.len() > 0 {
            Some(self.list[self.list.len() - 1])
        } else {
            None
        }
    }
}

impl Inv for LinkedListModel {
    open spec fn inv(self) -> bool {
        true
    }
}

pub tracked struct LinkedListOwner<M: AnyFrameMeta + MaxSize<LINK_INNER_SIZE>> {
    pub list: Seq<LinkOwner>,
    pub metadata_perms: Seq<MetadataPerm>,
    pub ghost list_id: u64,
    pub ghost _marker: core::marker::PhantomData<M>,
}

impl<M: AnyFrameMeta + MaxSize<LINK_INNER_SIZE>> Inv for LinkedListOwner<M> {
    open spec fn inv(self) -> bool {
        // Weakened (our change): an EMPTY list may carry `list_id == 0` (the
        // lazily-minted-id convention used by the list-store embedding); the
        // id is only constrained non-zero once the list is non-empty.
        &&& self.list.len() > 0 ==> self.list_id != 0
        &&& self.metadata_perms.len() == self.list.len()
        &&& forall|i: int| 0 <= i < self.list.len() ==> self.inv_at(i)
    }
}

impl<M: AnyFrameMeta + MaxSize<LINK_INNER_SIZE>> LinkedListOwner<M> {
    pub open spec fn values(self) -> Seq<M> {
        Seq::new(self.list.len(), |i: int| typed_meta_value::<Link<M>>(self.metadata_perms[i]).meta)
    }

    pub open spec fn meta_addr_at(self, regions: MetaRegionOwners, i: int) -> usize {
        regions.slots[meta_to_index(self.list[i].slot_vaddr)].addr()
    }

    pub open spec fn meta_ptr_at(self, regions: MetaRegionOwners, i: int) -> *const MetaSlot {
        regions.slots[meta_to_index(self.list[i].slot_vaddr)].ptr()
    }

    /// The canonical metadata pointer for the slot at `idx`: the slot's own
    /// pointer, re-typed. Address and provenance are the slot's, because the
    /// cast preserves both.
    pub open spec fn link_ptr_at(regions: MetaRegionOwners, idx: int) -> *mut Link<M> {
        regions.slots[idx].ptr() as *mut Link<M>
    }

    /// Every link this node stores is canonical for the address it names.
    pub open spec fn links_canonical_at(self, regions: MetaRegionOwners, i: int) -> bool {
        let value = self.meta_value_at(regions, i);
        &&& value.prev is Some ==> value.prev->0 == Self::link_ptr_at(
            regions,
            meta_to_index(value.prev->0.addr()),
        )
        &&& value.next is Some ==> value.next->0 == Self::link_ptr_at(
            regions,
            meta_to_index(value.next->0.addr()),
        )
    }

    /// Per-link structural invariant: the link's own `inv()` holds and its
    /// `in_list` tag matches the list's `list_id`. The per-link metadata facts
    /// (perm wf/is_init/pointer wiring) are tracked via `relate_region_at`
    /// against the global `MetaRegionOwners`, NOT through this predicate.
    pub open spec fn inv_at(self, i: int) -> bool {
        &&& self.list[i].inv()
        &&& self.list[i].in_list == self.list_id
    }

    pub open spec fn meta_wf_at(self, regions: MetaRegionOwners, i: int) -> bool {
        let idx = meta_to_index(self.list[i].slot_vaddr);
        typed_meta_wf::<Link<M>>(*regions.slots[idx], self.metadata_perms[i])
    }

    pub open spec fn meta_value_at(self, regions: MetaRegionOwners, i: int) -> Link<M> {
        let idx = meta_to_index(self.list[i].slot_vaddr);
        typed_meta_value::<Link<M>>(self.metadata_perms[i])
    }

    /// The per-link invariant expressed directly over the region-owned slot and
    /// storage permissions plus the list-owned representation permission.
    #[verifier::opaque]
    pub open spec fn relate_region_at(self, regions: MetaRegionOwners, i: int) -> bool {
        let idx = meta_to_index(self.list[i].slot_vaddr);
        let value = self.meta_value_at(regions, i);
        &&& regions.contains(idx)
        &&& regions.slots[idx].addr() == self.list[i].slot_vaddr
        &&& regions.ref_count(idx) == REF_COUNT_UNIQUE
        &&& regions.slot_owners[idx].metadata_perm.is_resource_vacant()
        &&& self.metadata_perms[i].storage_perm.id() == regions.slots[idx].value().storage.id()
        &&& self.metadata_perms[i].vtable_ptr_perm.pptr() == regions.slots[idx].value().vtable_ptr
        &&& self.metadata_perms[i].vtable_ptr_perm.is_init()
        &&& regions.slot_owners[idx].usage is Frame
        &&& regions.slot_owners[idx].in_list_perm.value() == self.list_id
        &&& self.meta_wf_at(regions, i)
        &&& regions.slots[idx].addr() % META_SLOT_SIZE == 0
        &&& FRAME_METADATA_RANGE.start <= regions.slots[idx].addr() < FRAME_METADATA_RANGE.start
            + MAX_NR_PAGES * META_SLOT_SIZE
        &&& value.wf(self.list[i])
        &&& i == 0 <==> value.prev is None
        &&& i == self.list.len() - 1 <==> value.next is None
        &&& 0 < i ==> {
            &&& value.prev is Some
            &&& value.prev->0.addr() == self.meta_addr_at(regions, i - 1)
        }
        &&& i < self.list.len() - 1 ==> {
            &&& value.next is Some
            &&& value.next->0.addr() == self.meta_addr_at(regions, i + 1)
        }
        &&& self.list[i].inv()
        &&& self.list[i].in_list == self.list_id
    }

    /// The list-wide region relation: every link satisfies `relate_region_at`,
    /// and distinct list positions map to distinct region slot indices (so a
    /// frame appears at most once — required by the borrow model, where link
    /// edits mutate `regions.slots[meta_to_index(self.list[i].slot_vaddr)]` and must not alias).
    #[verifier::opaque]
    pub open spec fn relate_region(self, regions: MetaRegionOwners) -> bool {
        &&& self.metadata_perms.len() == self.list.len()
        &&& forall|i: int|
            #![trigger self.list[i]]
            0 <= i < self.list.len() ==> self.relate_region_at(regions, i)
        &&& forall|i: int, j: int|
            #![trigger meta_to_index(self.list[i].slot_vaddr), meta_to_index(self.list[j].slot_vaddr)]
            0 <= i < self.list.len() && 0 <= j < self.list.len() && i != j ==> meta_to_index(
                self.list[i].slot_vaddr,
            ) != meta_to_index(self.list[j].slot_vaddr)
        &&& forall|i: int|
            #![trigger self.links_canonical_at(regions, i)]
            0 <= i < self.list.len() ==> self.links_canonical_at(regions, i)
        &&& self.list.len() > 0 ==> self.list_id != 0
    }

    /// Exposes only the non-quantified shape facts of `relate_region`.
    pub proof fn lemma_relate_region_shape(self, regions: MetaRegionOwners)
        requires
            self.relate_region(regions),
        ensures
            self.metadata_perms.len() == self.list.len(),
            self.list.len() > 0 ==> self.list_id != 0,
    {
        reveal(LinkedListOwner::relate_region);
    }

    /// Derives the owner invariant from the list's region relation.
    pub proof fn lemma_relate_region_implies_inv(self, regions: MetaRegionOwners)
        requires
            self.relate_region(regions),
        ensures
            self.inv(),
    {
        self.lemma_relate_region_shape(regions);
        assert forall|i: int| 0 <= i < self.list.len() implies self.inv_at(i) by {
            self.lemma_relate_region_at_index(regions, i);
            self.lemma_relate_region_at_facts(regions, i);
        }
    }

    /// Extracts the region relation at one list position without leaving the
    /// list-wide quantifiers visible in the caller.
    pub proof fn lemma_relate_region_at_index(self, regions: MetaRegionOwners, i: int)
        requires
            self.relate_region(regions),
            0 <= i < self.list.len(),
        ensures
            self.relate_region_at(regions, i),
    {
        reveal(LinkedListOwner::relate_region);
        let _ = self.list[i];
    }

    /// Extracts injectivity for one pair of list positions.
    pub proof fn lemma_relate_region_indices_distinct(
        self,
        regions: MetaRegionOwners,
        i: int,
        j: int,
    )
        requires
            self.relate_region(regions),
            0 <= i < self.list.len(),
            0 <= j < self.list.len(),
            i != j,
        ensures
            meta_to_index(self.list[i].slot_vaddr) != meta_to_index(self.list[j].slot_vaddr),
    {
        reveal(LinkedListOwner::relate_region);
        let _ = meta_to_index(self.list[i].slot_vaddr);
        let _ = meta_to_index(self.list[j].slot_vaddr);
    }

    /// Pigeonhole bound: the list is no longer than the number of meta slots.
    /// Each link occupies a region slot (`relate_region_at` ⟹
    /// `slots.contains_key(meta_to_index(self.list[i].slot_vaddr))`, and `regions.inv()` ⟹
    /// `meta_to_index(self.list[i].slot_vaddr) < MAX_NR_PAGES`), and distinct positions occupy
    /// distinct slots (`relate_region`'s injectivity). So the positions inject
    /// into `[0, MAX_NR_PAGES)` and the length is capped by it.
    pub proof fn lemma_length_le_max_meta_slots(self, regions: MetaRegionOwners)
        requires
            self.relate_region(regions),
            regions.inv(),
        ensures
            self.list.len() <= MAX_NR_PAGES,
    {
        reveal(LinkedListOwner::relate_region);
        let idxs = Seq::new(self.list.len(), |i: int| meta_to_index(self.list[i].slot_vaddr));

        idxs.unique_seq_to_set();

        let bound = set_int_range(0, MAX_NR_PAGES as int);
        assert(idxs.to_set().subset_of(bound)) by {
            assert forall|x: int|
                #![trigger idxs.to_set().contains(x)]
                idxs.to_set().contains(x) implies bound.contains(x) by {
                let i = choose|i: int| 0 <= i < idxs.len() && idxs[i] == x;
                self.lemma_relate_region_at_facts(regions, i);
                // `regions.inv()`: the contained slot index is `< MAX_NR_PAGES`.
            }
        }
        lemma_int_range(0, MAX_NR_PAGES as int);
        lemma_len_subset(idxs.to_set(), bound);
    }

    /// The list counter can never saturate: its length is capped by
    /// `MAX_NR_PAGES` (see [`Self::lemma_length_le_max_meta_slots`]), which is far
    /// below `usize::MAX`. Lets `insert_before` discharge the `size + 1`
    /// overflow check without a caller-supplied non-fullness precondition.
    pub proof fn lemma_length_lt_usize_max(self, regions: MetaRegionOwners)
        requires
            self.relate_region(regions),
            regions.inv(),
        ensures
            self.list.len() < usize::MAX,
    {
        self.lemma_length_le_max_meta_slots(regions);
    }

    /// Unfolds the opaque `relate_region_at` ONCE and exposes its clauses.
    pub proof fn lemma_relate_region_at_facts(self, regions: MetaRegionOwners, i: int)
        requires
            self.relate_region_at(regions, i),
        ensures
            ({
                let idx = meta_to_index(self.list[i].slot_vaddr);
                let value = self.meta_value_at(regions, i);
                &&& regions.contains(idx)
                &&& regions.slots[idx].addr() == self.list[i].slot_vaddr
                &&& regions.ref_count(idx) == REF_COUNT_UNIQUE
                &&& regions.slot_owners[idx].metadata_perm.is_resource_vacant()
                &&& self.metadata_perms[i].storage_perm.id()
                    == regions.slots[idx].value().storage.id()
                &&& self.metadata_perms[i].vtable_ptr_perm.pptr()
                    == regions.slots[idx].value().vtable_ptr
                &&& self.metadata_perms[i].vtable_ptr_perm.is_init()
                &&& regions.slot_owners[idx].usage is Frame
                &&& regions.slot_owners[idx].in_list_perm.value() == self.list_id
                &&& self.meta_wf_at(regions, i)
                &&& regions.slots[idx].addr() % META_SLOT_SIZE == 0
                &&& FRAME_METADATA_RANGE.start <= regions.slots[idx].addr()
                    < FRAME_METADATA_RANGE.start + MAX_NR_PAGES * META_SLOT_SIZE
                &&& value.wf(self.list[i])
                &&& (i == 0 <==> value.prev is None)
                &&& (i == self.list.len() - 1 <==> value.next is None)
                &&& (0 < i ==> {
                    &&& value.prev is Some
                    &&& value.prev->0.addr() == self.meta_addr_at(regions, i - 1)
                })
                &&& (i < self.list.len() - 1 ==> {
                    &&& value.next is Some
                    &&& value.next->0.addr() == self.meta_addr_at(regions, i + 1)
                })
                &&& self.list[i].inv()
                &&& self.list[i].in_list == self.list_id
            }),
    {
        reveal(LinkedListOwner::relate_region_at);
    }

    /// Constructor (inverse of [`lemma_relate_region_at_facts`]): establishes the
    /// opaque `relate_region_at` from its unfolded clauses. Used by the pop/
    /// insert "surgery" proofs, which assemble each clause for the new list and
    /// then fold them back into the opaque predicate.
    pub proof fn lemma_relate_region_at_from_clauses(self, regions: MetaRegionOwners, i: int)
        requires
            ({
                let idx = meta_to_index(self.list[i].slot_vaddr);
                let value = self.meta_value_at(regions, i);
                &&& regions.contains(idx)
                &&& self.metadata_perms.len() == self.list.len()
                &&& regions.slots[idx].addr() == self.list[i].slot_vaddr
                &&& regions.ref_count(idx) == REF_COUNT_UNIQUE
                &&& regions.slot_owners[idx].metadata_perm.is_resource_vacant()
                &&& self.metadata_perms[i].storage_perm.id()
                    == regions.slots[idx].value().storage.id()
                &&& self.metadata_perms[i].vtable_ptr_perm.pptr()
                    == regions.slots[idx].value().vtable_ptr
                &&& self.metadata_perms[i].vtable_ptr_perm.is_init()
                &&& regions.slot_owners[idx].usage is Frame
                &&& regions.slot_owners[idx].in_list_perm.value() == self.list_id
                &&& self.meta_wf_at(regions, i)
                &&& regions.slots[idx].addr() % META_SLOT_SIZE == 0
                &&& FRAME_METADATA_RANGE.start <= regions.slots[idx].addr()
                    < FRAME_METADATA_RANGE.start + MAX_NR_PAGES * META_SLOT_SIZE
                &&& value.wf(self.list[i])
                &&& (i == 0 <==> value.prev is None)
                &&& (i == self.list.len() - 1 <==> value.next is None)
                &&& (0 < i ==> {
                    &&& value.prev is Some
                    &&& value.prev->0.addr() == self.meta_addr_at(regions, i - 1)
                })
                &&& (i < self.list.len() - 1 ==> {
                    &&& value.next is Some
                    &&& value.next->0.addr() == self.meta_addr_at(regions, i + 1)
                })
                &&& self.list[i].inv()
                &&& self.list[i].in_list == self.list_id
            }),
        ensures
            self.relate_region_at(regions, i),
    {
        reveal(LinkedListOwner::relate_region_at);
    }

    /// Replacing the metadata permission at position `i` with any permission
    /// that still holds a well-formed `Link<M>` in the same slot, with the same
    /// neighbours, preserves `relate_region` and changes `values()` only at `i`.
    ///
    /// Stated for every candidate permission so that a caller can establish it
    /// *before* a mutable borrow of `metadata_perms[i]`, whose final value is
    /// only known as a prophecy at the end of the borrowing function.
    pub proof fn lemma_relate_region_update_meta(self, regions: MetaRegionOwners, i: int)
        requires
            self.relate_region(regions),
            0 <= i < self.list.len(),
        ensures
            forall|perm: MetadataPerm|
                #![trigger self.metadata_perms.update(i, perm)]
                typed_meta_wf::<Link<M>>(
                    *regions.slots[meta_to_index(self.list[i].slot_vaddr)],
                    perm,
                ) && typed_meta_value::<Link<M>>(perm).prev == self.meta_value_at(regions, i).prev
                    && typed_meta_value::<Link<M>>(perm).next == self.meta_value_at(
                    regions,
                    i,
                ).next ==> {
                    let new = LinkedListOwner::<M> {
                        metadata_perms: self.metadata_perms.update(i, perm),
                        ..self
                    };
                    &&& new.relate_region(regions)
                    &&& new.values() == self.values().update(
                        i,
                        typed_meta_value::<Link<M>>(perm).meta,
                    )
                },
    {
        reveal(LinkedListOwner::relate_region);
        let llen = self.list.len() as int;
        assert forall|perm: MetadataPerm|
            #![trigger self.metadata_perms.update(i, perm)]
            typed_meta_wf::<Link<M>>(*regions.slots[meta_to_index(self.list[i].slot_vaddr)], perm)
                && typed_meta_value::<Link<M>>(perm).prev == self.meta_value_at(regions, i).prev
                && typed_meta_value::<Link<M>>(perm).next == self.meta_value_at(
                regions,
                i,
            ).next implies {
            let new = LinkedListOwner::<M> {
                metadata_perms: self.metadata_perms.update(i, perm),
                ..self
            };
            &&& new.relate_region(regions)
            &&& new.values() == self.values().update(i, typed_meta_value::<Link<M>>(perm).meta)
        } by {
            let new = LinkedListOwner::<M> {
                metadata_perms: self.metadata_perms.update(i, perm),
                ..self
            };
            assert forall|k: int|
                #![trigger new.links_canonical_at(regions, k)]
                0 <= k < llen implies new.links_canonical_at(regions, k) by {
                assert(self.links_canonical_at(regions, k));
            }
            assert forall|k: int|
                #![trigger new.relate_region_at(regions, k)]
                0 <= k < llen implies new.relate_region_at(regions, k) by {
                let _ = self.list[k];
                self.lemma_relate_region_at_facts(regions, k);
                new.lemma_relate_region_at_from_clauses(regions, k);
            }
            assert forall|k: int| #![trigger new.list[k]] 0 <= k < llen implies new.relate_region_at(
                regions,
                k,
            ) by {
                assert(new.relate_region_at(regions, k));
            }
            assert(new.values() =~= self.values().update(
                i,
                typed_meta_value::<Link<M>>(perm).meta,
            ));
        }
    }

    /// `relate_region` is preserved under a region change that doesn't touch
    /// any of the list's slots. Used by `LinkedList::drop`'s loop body: after
    /// `take_current` pops position 0, the popped slot is dropped via
    /// `frame.drop`, which only modifies `regions.slot_owners[cur_idx]` and
    /// leaves `regions.slots` fully untouched. Since the cursor's remaining
    /// list never contains `cur_idx` (distinctness on the original list),
    /// `relate_region` carries through.
    pub proof fn lemma_relate_region_preserved_external_change(
        self,
        regions1: MetaRegionOwners,
        regions2: MetaRegionOwners,
    )
        requires
            self.relate_region(regions1),
            regions2.slots == regions1.slots,
            forall|i: int|
                #![trigger self.list[i]]
                0 <= i < self.list.len() ==> {
                    let idx = meta_to_index(self.list[i].slot_vaddr);
                    &&& regions2.contains(idx)
                    &&& regions2.slot_owners[idx] == regions1.slot_owners[idx]
                },
        ensures
            self.relate_region(regions2),
    {
        reveal(LinkedListOwner::relate_region);
        let llen = self.list.len() as int;
        assert forall|k: int|
            #![trigger self.links_canonical_at(regions2, k)]
            0 <= k < llen implies self.links_canonical_at(regions2, k) by {
            assert(self.links_canonical_at(regions1, k));
        }
        assert forall|k: int|
            #![trigger self.relate_region_at(regions2, k)]
            0 <= k < llen implies self.relate_region_at(regions2, k) by {
            let _ = self.list[k];
            self.lemma_relate_region_at_facts(regions1, k);
            self.lemma_relate_region_at_from_clauses(regions2, k);
        }
    }

    /// The list-rewiring "surgery" for popping the element at index `n`: given
    /// the entry invariant `old.relate_region(r0)` and a characterization of the
    /// post-pop region `fr` (every surviving slot keeps its local facts and
    /// pointers, except the two neighbors whose `next`/`prev` were rewired to
    /// bridge the gap), the shrunk list `new` satisfies `relate_region(fr)`.
    ///
    /// New position `k` maps to old position `p = (k < n ? k : k+1)`; the
    /// neighbor of `k` maps to `p ± 1` except across the cut (new position `n-1`
    /// reaches old `n+1`, new position `n` reaches old `n-1`), which is exactly
    /// where the body rewired the link pointers.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(120)]
    pub proof fn lemma_pop_preserves_relate_region(
        old: LinkedListOwner<M>,
        r0: MetaRegionOwners,
        new: LinkedListOwner<M>,
        fr: MetaRegionOwners,
        n: int,
    )
        requires
            0 <= n < old.list.len(),
            old.relate_region(r0),
            new.list == old.list.remove(n),
            fr.slots == r0.slots,
            new.metadata_perms.len() == new.list.len(),
            new.list_id == old.list_id,
            forall|p: int|
                #![trigger meta_to_index(old.list[p].slot_vaddr)]
                (0 <= p < old.list.len() && p != n) ==> ({
                    let i = meta_to_index(old.list[p].slot_vaddr);
                    let np = if p < n {
                        p
                    } else {
                        p - 1
                    };
                    let fp = typed_meta_value::<Link<M>>(new.metadata_perms[np]);
                    &&& fr.contains(i)
                    &&& fr.slots[i].addr() == old.list[p].slot_vaddr
                    &&& fr.slots[i].ptr() == r0.slots[i].ptr()
                    &&& fr.ref_count(i) == REF_COUNT_UNIQUE
                    &&& fr.slot_owners[i].metadata_perm.is_resource_vacant()
                    &&& new.metadata_perms[np].storage_perm.id() == fr.slots[i].value().storage.id()
                    &&& new.metadata_perms[np].vtable_ptr_perm.pptr()
                        == fr.slots[i].value().vtable_ptr
                    &&& new.metadata_perms[np].vtable_ptr_perm.is_init()
                    &&& fr.slot_owners[i].usage is Frame
                    &&& fr.slot_owners[i].in_list_perm.value() == new.list_id
                    &&& typed_meta_wf::<Link<M>>(*fr.slots[i], new.metadata_perms[np])
                    &&& fr.slots[i].addr() % META_SLOT_SIZE == 0
                    &&& FRAME_METADATA_RANGE.start <= fr.slots[i].addr()
                        < FRAME_METADATA_RANGE.start + MAX_NR_PAGES * META_SLOT_SIZE
                    &&& (p == n - 1 ==> fp.next == old.meta_value_at(r0, n).next)
                    &&& (p != n - 1 ==> fp.next == old.meta_value_at(r0, p).next)
                    &&& (p == n + 1 ==> fp.prev == old.meta_value_at(r0, n).prev)
                    &&& (p != n + 1 ==> fp.prev == old.meta_value_at(r0, p).prev)
                }),
        ensures
            new.relate_region(fr),
    {
        old.lemma_relate_region_shape(r0);
        let nlen = new.list.len() as int;

        assert forall|k: int|
            #![trigger meta_to_index(new.list[k].slot_vaddr)]
            0 <= k < nlen implies {
            let p = if k < n {
                k
            } else {
                k + 1
            };
            &&& new.list[k] == old.list[p]
            &&& meta_to_index(new.list[k].slot_vaddr) == meta_to_index(old.list[p].slot_vaddr)
        } by {}

        assert forall|a: int, b: int|
            #![trigger meta_to_index(new.list[a].slot_vaddr), meta_to_index(new.list[b].slot_vaddr)]
            0 <= a < nlen && 0 <= b < nlen && a != b implies meta_to_index(new.list[a].slot_vaddr)
            != meta_to_index(new.list[b].slot_vaddr) by {
            let pa = if a < n {
                a
            } else {
                a + 1
            };
            let pb = if b < n {
                b
            } else {
                b + 1
            };
            old.lemma_relate_region_indices_distinct(r0, pa, pb);
        }

        assert forall|m: int| #![trigger new.meta_addr_at(fr, m)] 0 <= m < nlen implies {
            let pm = if m < n {
                m
            } else {
                m + 1
            };
            &&& new.meta_addr_at(fr, m) == old.meta_addr_at(r0, pm)
            &&& new.meta_ptr_at(fr, m) == old.meta_ptr_at(r0, pm)
        } by {
            let pm = if m < n {
                m
            } else {
                m + 1
            };
            let _ = old.list[pm];
            old.lemma_relate_region_at_index(r0, pm);
            old.lemma_relate_region_at_facts(r0, pm);
        }

        assert forall|k: int|
            #![trigger new.relate_region_at(fr, k)]
            0 <= k < nlen implies new.relate_region_at(fr, k) by {
            let p = if k < n {
                k
            } else {
                k + 1
            };
            let _ = old.list[p];
            old.lemma_relate_region_at_index(r0, p);
            old.lemma_relate_region_at_facts(r0, p);
            let _ = old.list[n];
            old.lemma_relate_region_at_index(r0, n);
            old.lemma_relate_region_at_facts(r0, n);
            if p - 1 >= 0 {
                let _ = old.list[p - 1];
                old.lemma_relate_region_at_index(r0, p - 1);
                old.lemma_relate_region_at_facts(r0, p - 1);
            }
            if p + 1 < old.list.len() {
                let _ = old.list[p + 1];
                old.lemma_relate_region_at_index(r0, p + 1);
                old.lemma_relate_region_at_facts(r0, p + 1);
            }
            if n - 1 >= 0 {
                let _ = old.list[n - 1];
                old.lemma_relate_region_at_index(r0, n - 1);
                old.lemma_relate_region_at_facts(r0, n - 1);
            }
            if n + 1 < old.list.len() {
                old.lemma_relate_region_at_index(r0, n + 1);
                old.lemma_relate_region_at_facts(r0, n + 1);
            }
            new.lemma_relate_region_at_from_clauses(fr, k);
        }

        assert forall|k: int|
            #![trigger new.links_canonical_at(fr, k)]
            0 <= k < new.list.len() implies new.links_canonical_at(fr, k) by {
            reveal(LinkedListOwner::relate_region_at);
            old.lemma_links_canonical_at(r0, n);
            if k < n {
                let _ = meta_to_index(old.list[k].slot_vaddr);
                old.lemma_links_canonical_at(r0, k);
            }
            if k >= n {
                let _ = meta_to_index(old.list[k + 1].slot_vaddr);
                old.lemma_links_canonical_at(r0, k + 1);
            }
        }
        assert(new.relate_region(fr)) by {
            reveal(LinkedListOwner::relate_region);
        };
    }

    /// The list-rewiring "surgery" for inserting `link` before index `n`
    /// (`0 <= n <= old.list.len()`): given the entry `relate_region` and a
    /// per-slot characterization of the post-insert region `fr`, the longer list
    /// `new = old.list.insert(n, link)` satisfies `relate_region(fr)`.
    ///
    /// New position `k` maps to old position `k` (k<n), is the inserted link
    /// (k==n), or maps to old `k-1` (k>n). The inserted link sits at slot
    /// `ins = meta_to_index(new.list[n].slot_vaddr)`; its `prev`/`next` point to old `n-1`/`n`
    /// (or `None` at the endsP), and old `n-1`'s `next` / old `n`'s `prev` are
    /// rewired to point at the inserted link. Mirror of
    /// [`lemma_pop_preserves_relate_region`].
    pub open spec fn insert_old_slot_post_clauses(
        self,
        fr: MetaRegionOwners,
        old: LinkedListOwner<M>,
        r0: MetaRegionOwners,
        n: int,
        link: LinkOwner,
        p: int,
    ) -> bool {
        let i = meta_to_index(old.list[p].slot_vaddr);
        let ins = meta_to_index(self.list[n].slot_vaddr);
        let np = if p < n {
            p
        } else {
            p + 1
        };
        let fp = typed_meta_value::<Link<M>>(self.metadata_perms[np]);
        &&& fr.contains(i)
        &&& fr.slots[i].is_init()
        &&& fr.slots[i].addr() == old.list[p].slot_vaddr
        &&& fr.slots[i].ptr() == r0.slots[i].ptr()
        &&& fr.ref_count(i) == REF_COUNT_UNIQUE
        &&& fr.slot_owners[i].metadata_perm.is_resource_vacant()
        &&& self.metadata_perms[np].storage_perm.id() == fr.slots[i].value().storage.id()
        &&& self.metadata_perms[np].vtable_ptr_perm.pptr() == fr.slots[i].value().vtable_ptr
        &&& self.metadata_perms[np].vtable_ptr_perm.is_init()
        &&& fr.slot_owners[i].usage is Frame
        &&& fr.slot_owners[i].in_list_perm.value() == self.list_id
        &&& self.meta_wf_at(fr, np)
        &&& fr.slots[i].addr() % META_SLOT_SIZE == 0
        &&& FRAME_METADATA_RANGE.start <= fr.slots[i].addr() < FRAME_METADATA_RANGE.start
            + MAX_NR_PAGES * META_SLOT_SIZE
        &&& (p == n - 1 ==> {
            &&& fp.next is Some
            &&& fp.next->0.addr() == link.slot_vaddr
            &&& fp.next->0 == fr.slots[ins].ptr() as *mut Link<M>
        })
        &&& (p != n - 1 ==> fp.next == old.meta_value_at(r0, p).next)
        &&& (p == n ==> {
            &&& fp.prev is Some
            &&& fp.prev->0.addr() == link.slot_vaddr
            &&& fp.prev->0 == fr.slots[ins].ptr() as *mut Link<M>
        })
        &&& (p != n ==> fp.prev == old.meta_value_at(r0, p).prev)
    }

    #[verifier::opaque]
    pub open spec fn insert_old_slot_post_at(
        self,
        fr: MetaRegionOwners,
        old: LinkedListOwner<M>,
        r0: MetaRegionOwners,
        n: int,
        link: LinkOwner,
        p: int,
    ) -> bool {
        self.insert_old_slot_post_clauses(fr, old, r0, n, link, p)
    }

    /// Projects one node's [`Self::links_canonical_at`] out of
    /// [`Self::relate_region`].
    pub proof fn lemma_links_canonical_at(self, regions: MetaRegionOwners, i: int)
        requires
            self.relate_region(regions),
            0 <= i < self.list.len(),
        ensures
            self.links_canonical_at(regions, i),
    {
        reveal(LinkedListOwner::relate_region);
    }

    pub proof fn lemma_insert_old_slot_post_at_facts(
        self,
        fr: MetaRegionOwners,
        old: LinkedListOwner<M>,
        r0: MetaRegionOwners,
        n: int,
        link: LinkOwner,
        p: int,
    )
        requires
            self.insert_old_slot_post_at(fr, old, r0, n, link, p),
        ensures
            self.insert_old_slot_post_clauses(fr, old, r0, n, link, p),
    {
        reveal(LinkedListOwner::insert_old_slot_post_at);
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(120)]
    pub proof fn lemma_insert_preserves_relate_region(
        old: LinkedListOwner<M>,
        r0: MetaRegionOwners,
        new: LinkedListOwner<M>,
        fr: MetaRegionOwners,
        n: int,
        link: LinkOwner,
    )
        requires
            0 <= n <= old.list.len(),
            old.relate_region(r0),
            new.list == old.list.insert(n, link),
            fr.slots == r0.slots,
            new.metadata_perms.len() == new.list.len(),
            new.list_id != 0,
            old.list.len() > 0 ==> new.list_id == old.list_id,
            link.inv(),
            link.in_list == new.list_id,
            forall|p: int|
                #![trigger meta_to_index(old.list[p].slot_vaddr)]
                (0 <= p < old.list.len()) ==> meta_to_index(old.list[p].slot_vaddr)
                    != meta_to_index(new.list[n].slot_vaddr),
            ({
                let ins = meta_to_index(new.list[n].slot_vaddr);
                let fpn = new.meta_value_at(fr, n);
                &&& fr.contains(ins)
                &&& fr.slots[ins].is_init()
                &&& fr.slots[ins].addr() == link.slot_vaddr
                &&& fr.ref_count(ins) == REF_COUNT_UNIQUE
                &&& fr.slot_owners[ins].metadata_perm.is_resource_vacant()
                &&& new.metadata_perms[n].storage_perm.id() == fr.slots[ins].value().storage.id()
                &&& new.metadata_perms[n].vtable_ptr_perm.pptr() == fr.slots[ins].value().vtable_ptr
                &&& new.metadata_perms[n].vtable_ptr_perm.is_init()
                &&& fr.slot_owners[ins].usage is Frame
                &&& fr.slot_owners[ins].in_list_perm.value() == new.list_id
                &&& new.meta_wf_at(fr, n)
                &&& fr.slots[ins].addr() % META_SLOT_SIZE == 0
                &&& FRAME_METADATA_RANGE.start <= fr.slots[ins].addr() < FRAME_METADATA_RANGE.start
                    + MAX_NR_PAGES * META_SLOT_SIZE
                &&& (n == 0 <==> fpn.prev is None)
                &&& (n == old.list.len() <==> fpn.next is None)
                &&& (n > 0 ==> {
                    &&& fpn.prev is Some
                    &&& fpn.prev->0.addr() == old.list[n - 1].slot_vaddr
                    &&& fpn.prev->0 == Self::link_ptr_at(r0, meta_to_index(fpn.prev->0.addr()))
                })
                &&& (n < old.list.len() ==> {
                    &&& fpn.next is Some
                    &&& fpn.next->0.addr() == old.list[n].slot_vaddr
                    &&& fpn.next->0 == Self::link_ptr_at(r0, meta_to_index(fpn.next->0.addr()))
                })
            }),
            forall|p: int|
                #![trigger new.insert_old_slot_post_at(fr, old, r0, n, link, p)]
                (0 <= p < old.list.len()) ==> new.insert_old_slot_post_at(fr, old, r0, n, link, p),
        ensures
            new.relate_region(fr),
    {
        old.lemma_relate_region_shape(r0);
        let nlen = new.list.len() as int;
        let ins = meta_to_index(new.list[n].slot_vaddr);

        assert forall|k: int|
            #![trigger meta_to_index(new.list[k].slot_vaddr)]
            0 <= k < nlen implies ({
            &&& (k < n ==> new.list[k] == old.list[k] && meta_to_index(new.list[k].slot_vaddr)
                == meta_to_index(old.list[k].slot_vaddr))
            &&& (k == n ==> new.list[k] == link && meta_to_index(new.list[k].slot_vaddr) == ins)
            &&& (k > n ==> new.list[k] == old.list[k - 1] && meta_to_index(new.list[k].slot_vaddr)
                == meta_to_index(old.list[k - 1].slot_vaddr))
        }) by {}

        assert forall|a: int, b: int|
            #![trigger meta_to_index(new.list[a].slot_vaddr), meta_to_index(new.list[b].slot_vaddr)]
            0 <= a < nlen && 0 <= b < nlen && a != b implies meta_to_index(new.list[a].slot_vaddr)
            != meta_to_index(new.list[b].slot_vaddr) by {
            if a != n && b != n {
                let pa = if a < n {
                    a
                } else {
                    a - 1
                };
                let pb = if b < n {
                    b
                } else {
                    b - 1
                };
                old.lemma_relate_region_indices_distinct(r0, pa, pb);
            }
        }

        assert forall|m: int| #![trigger new.meta_addr_at(fr, m)] 0 <= m < nlen implies ({
            &&& (m < n ==> new.meta_addr_at(fr, m) == old.meta_addr_at(r0, m) && new.meta_ptr_at(
                fr,
                m,
            ) == old.meta_ptr_at(r0, m))
            &&& (m > n ==> new.meta_addr_at(fr, m) == old.meta_addr_at(r0, m - 1)
                && new.meta_ptr_at(fr, m) == old.meta_ptr_at(r0, m - 1))
        }) by {
            if m < n {
                let _ = old.list[m];
                old.lemma_relate_region_at_index(r0, m);
                old.lemma_relate_region_at_facts(r0, m);
                new.lemma_insert_old_slot_post_at_facts(fr, old, r0, n, link, m);
            }
            if m > n {
                let _ = old.list[m - 1];
                old.lemma_relate_region_at_index(r0, m - 1);
                old.lemma_relate_region_at_facts(r0, m - 1);
                new.lemma_insert_old_slot_post_at_facts(fr, old, r0, n, link, m - 1);
            }
        }

        assert forall|k: int|
            #![trigger new.relate_region_at(fr, k)]
            0 <= k < nlen implies new.relate_region_at(fr, k) by {
            if k < n {
                let _ = old.list[k];
                old.lemma_relate_region_at_index(r0, k);
                old.lemma_relate_region_at_facts(r0, k);
                new.lemma_insert_old_slot_post_at_facts(fr, old, r0, n, link, k);
            }
            if k > n {
                let _ = old.list[k - 1];
                old.lemma_relate_region_at_index(r0, k - 1);
                old.lemma_relate_region_at_facts(r0, k - 1);
                new.lemma_insert_old_slot_post_at_facts(fr, old, r0, n, link, k - 1);
            }
            if n - 1 >= 0 && n - 1 < old.list.len() {
                let _ = old.list[n - 1];
                old.lemma_relate_region_at_index(r0, n - 1);
                old.lemma_relate_region_at_facts(r0, n - 1);
            }
            if n >= 0 && n < old.list.len() {
                let _ = old.list[n];
                old.lemma_relate_region_at_index(r0, n);
                old.lemma_relate_region_at_facts(r0, n);
            }
            new.lemma_relate_region_at_from_clauses(fr, k);
        }
        assert forall|k: int|
            #![trigger new.links_canonical_at(fr, k)]
            0 <= k < new.list.len() implies new.links_canonical_at(fr, k) by {
            reveal(LinkedListOwner::relate_region_at);
            if k < n {
                old.lemma_links_canonical_at(r0, k);
                new.lemma_insert_old_slot_post_at_facts(fr, old, r0, n, link, k);
            }
            if k > n {
                old.lemma_links_canonical_at(r0, k - 1);
                new.lemma_insert_old_slot_post_at_facts(fr, old, r0, n, link, k - 1);
            }
        }
        assert(new.relate_region(fr)) by {
            reveal(LinkedListOwner::relate_region);
        };
    }

    pub open spec fn view_helper(owners: Seq<LinkOwner>) -> Seq<LinkModel> {
        owners.map_values(|owner: LinkOwner| owner@)
    }

    /// Proves that view_helper commutes with insert:
    /// view_helper(s.insert(i, v)) == view_helper(s).insert(i, v.view())
    pub proof fn lemma_view_helper_insert(owners: Seq<LinkOwner>, i: int, v: LinkOwner)
        requires
            0 <= i <= owners.len(),
        ensures
            Self::view_helper(owners.insert(i, v)) == Self::view_helper(owners).insert(i, v.view()),
    {
        assert forall|j: int|
            0 <= j < Self::view_helper(
                owners.insert(i, v),
            ).len() implies #[trigger] Self::view_helper(owners.insert(i, v))[j]
            == Self::view_helper(owners).insert(i, v.view())[j] by {};
    }
}

impl<M: AnyFrameMeta + MaxSize<LINK_INNER_SIZE>> View for LinkedListOwner<M> {
    type V = LinkedListModel;

    open spec fn view(&self) -> Self::V {
        LinkedListModel { list: Self::view_helper(self.list) }
    }
}

impl<M: AnyFrameMeta + MaxSize<LINK_INNER_SIZE>> InvView for LinkedListOwner<M> {
    proof fn view_preserves_inv(self) {
    }
}

impl<M: AnyFrameMeta + MaxSize<LINK_INNER_SIZE>> LinkedListOwner<M> {
    /// Take ownership of `*owner` by swapping it with a fresh empty
    /// `LinkedListOwner`. The resulting "leftover" `*owner` has an empty
    /// `list`, so its `inv()` holds vacuously. Used by drop-style call sites
    /// that need to feed an owned `LinkedListOwner` to a downstream API while
    /// themselves only having a `&mut` to it.
    pub proof fn tracked_take(tracked owner: &mut Self) -> (tracked res: Self)
        ensures
            res == *old(owner),
            final(owner).list == Seq::<LinkOwner>::empty(),
            final(owner).metadata_perms == Seq::<MetadataPerm>::empty(),
            final(owner).inv(),
    {
        let tracked mut tmp = crate::specs::mm::embedding::list_store::tracked_empty_list_owner::<
            M,
        >();
        tracked_swap(owner, &mut tmp);
        tmp
    }

    /// Discard a logically-empty `LinkedListOwner`. Sound because such an
    /// owner has an empty `list` and claims no external permissions (the
    /// borrow model parks all permissions in `MetaRegionOwners`).
    #[verifier::external_body]
    pub proof fn tracked_destroy_empty(tracked self)
        requires
            self.list =~= Seq::<LinkOwner>::empty(),
            self.metadata_perms =~= Seq::<MetadataPerm>::empty(),
    {
        unimplemented!()
    }
}

impl<M: AnyFrameMeta + MaxSize<LINK_INNER_SIZE>> OwnerOf for LinkedList<M> {
    type Owner = LinkedListOwner<M>;

    /// Structural well-formedness of the LinkedList against its owner: size,
    /// list_id, and front/back addresses match. The per-link pointer-permission
    /// facts (pptr/ptr equality against the front/back) live in `wf_region`,
    /// which sources them from `MetaRegionOwners`.
    open spec fn wf(self, owner: Self::Owner) -> bool {
        &&& self.front is None <==> owner.list.len() == 0
        &&& self.back is None <==> owner.list.len() == 0
        &&& owner.list.len() > 0 ==> self.front is Some && self.front->0.addr()
            == owner.list[0].slot_vaddr && self.back is Some && self.back->0.addr()
            == owner.list[owner.list.len() - 1].slot_vaddr
        &&& self.size == owner.list.len()
        &&& self.list_id == owner.list_id
    }
}

pub ghost struct CursorModel {
    pub ghost fore: Seq<LinkModel>,
    pub ghost rear: Seq<LinkModel>,
    pub ghost list_model: LinkedListModel,
}

impl Inv for CursorModel {
    open spec fn inv(self) -> bool {
        self.list_model.inv()
    }
}

pub tracked struct CursorOwner<M: AnyFrameMeta + MaxSize<LINK_INNER_SIZE>> {
    pub list_own: LinkedListOwner<M>,
    pub ghost index: int,
}

impl<M: AnyFrameMeta + MaxSize<LINK_INNER_SIZE>> Inv for CursorOwner<M> {
    open spec fn inv(self) -> bool {
        &&& 0 <= self.index <= self.length()
        &&& self.list_own.inv()
    }
}

impl<M: AnyFrameMeta + MaxSize<LINK_INNER_SIZE>> View for CursorOwner<M> {
    type V = CursorModel;

    open spec fn view(&self) -> Self::V {
        let list = self.list_own.view();
        CursorModel {
            fore: list.list[..self.index],
            rear: list.list[self.index..],
            list_model: list,
        }
    }
}

impl<M: AnyFrameMeta + MaxSize<LINK_INNER_SIZE>> InvView for CursorOwner<M> {
    proof fn view_preserves_inv(self) {
    }
}

impl<'a, M: AnyFrameMeta + MaxSize<LINK_INNER_SIZE>> OwnerOf for CursorMut<'a, M> {
    type Owner = CursorOwner<M>;

    /// Structural well-formedness: `current` matches the link at `index`'s
    /// address. Pointer-permission facts (pptr/ptr equality) are stated in
    /// `wf_region` over the region-owned slot pointers.
    open spec fn wf(self, owner: Self::Owner) -> bool {
        &&& 0 <= owner.index < owner.length() ==> self.current.is_some() && self.current->0.addr()
            == owner.list_own.list[owner.index].slot_vaddr
        &&& owner.index == owner.list_own.list.len() ==> self.current.is_none()
        &&& (*self.list).wf(owner.list_own)
    }
}

impl<M: AnyFrameMeta + MaxSize<LINK_INNER_SIZE>> LinkedList<M> {
    /// Region-based analog of [`LinkedList::wf`]: the front/back pointer facts
    /// are stated directly over the region-owned slot pointers.
    pub open spec fn wf_region(self, owner: LinkedListOwner<M>, regions: MetaRegionOwners) -> bool {
        &&& self.front is None <==> owner.list.len() == 0
        &&& self.back is None <==> owner.list.len() == 0
        &&& owner.list.len() > 0 ==> self.front is Some && self.front->0.addr()
            == owner.list[0].slot_vaddr && owner.meta_ptr_at(regions, 0).addr()
            == self.front->0.addr() && self.back is Some && self.back->0.addr()
            == owner.list[owner.list.len() - 1].slot_vaddr && owner.meta_ptr_at(
            regions,
            owner.list.len() - 1,
        ).addr() == self.back->0.addr()
        // Pointer, not just address: the ends store the slots' pointers
        // re-typed, so a cursor built from `front`/`back` inherits the
        // canonical fact its own `wf_region` needs.
        &&& owner.list.len() > 0 ==> {
            &&& self.front->0 == owner.meta_ptr_at(regions, 0) as *mut Link<M>
            &&& self.back->0 == owner.meta_ptr_at(regions, owner.list.len() - 1) as *mut Link<M>
        }
        &&& self.size == owner.list.len()
        &&& self.list_id == owner.list_id
    }
}

impl<'a, M: AnyFrameMeta + MaxSize<LINK_INNER_SIZE>> CursorMut<'a, M> {
    /// Region-based analog of [`CursorMut::wf`]: the current-link pointer facts
    /// are stated over the corresponding region-owned slot pointer.
    pub open spec fn wf_region(self, owner: CursorOwner<M>, regions: MetaRegionOwners) -> bool {
        &&& 0 <= owner.index < owner.length() ==> self.current.is_some() && self.current->0.addr()
            == owner.list_own.list[owner.index].slot_vaddr
        // Pointer, not just address: the cursor stores the slot's pointer
        // re-typed, which is what lets the stored pointer be dereferenced
        // against a permission derived from that slot.
        &&& 0 <= owner.index < owner.length() ==> self.current->0
            == owner.list_own.meta_ptr_at(regions, owner.index) as *mut Link<M>
        &&& owner.index == owner.list_own.list.len() ==> self.current.is_none()
        &&& (*self.list).wf_region(owner.list_own, regions)
    }
}

impl CursorModel {
    pub open spec fn current(self) -> Option<LinkModel> {
        if self.rear.len() > 0 {
            Some(self.rear[0])
        } else {
            None
        }
    }
}

impl<M: AnyFrameMeta + MaxSize<LINK_INNER_SIZE>> CursorOwner<M> {
    pub open spec fn length(self) -> int {
        self.list_own.list.len() as int
    }

    /// Region-based analog of [`CursorOwner::inv`]: replaces `list_own.inv()`
    /// (over the owned `perms`) with `list_own.relate_region(regions)` (over
    /// the region permissions).
    pub open spec fn wf_with_region(self, regions: MetaRegionOwners) -> bool {
        &&& 0 <= self.index <= self.length()
        &&& self.list_own.relate_region(regions)
    }

    pub open spec fn current(self) -> Option<LinkOwner> {
        if 0 <= self.index < self.length() {
            Some(self.list_own.list[self.index])
        } else {
            None
        }
    }

    pub open spec fn list_insert(
        cursor: Self,
        link: LinkOwner,
        metadata_perms: MetadataPerm,
        list_id: u64,
    ) -> (Self, LinkOwner) {
        let link = LinkOwner { slot_vaddr: link.slot_vaddr, in_list: list_id };
        (
            Self {
                list_own: LinkedListOwner::<M> {
                    list: cursor.list_own.list.insert(cursor.index, link),
                    metadata_perms: cursor.list_own.metadata_perms.insert(
                        cursor.index,
                        metadata_perms,
                    ),
                    list_id,
                    _marker: PhantomData,
                },
                index: cursor.index + 1,
            },
            link,
        )
    }

    /// Tracked update to the cursor's owner state when a new link is inserted
    /// before the current position. The inserted `link`'s `paddr` is unchanged
    /// and its `in_list` is stamped with `list_id` — the (non-zero) id the
    /// concrete `lazy_get_id` resolved. The cursor's list gains `link` at
    /// `old.index`, adopts `list_id` (which equals the old id when that was
    /// already non-zero), and `index` advances by one. In the borrow model, the
    /// link's tracked permission remains parked in `MetaRegionOwners.slots`;
    /// this axiom doesn't need to take or carry a perm.
    pub proof fn tracked_list_insert(
        tracked cursor: &mut Self,
        tracked link: &mut LinkOwner,
        tracked metadata_perms: MetadataPerm,
        list_id: u64,
    )
        requires
            list_id != 0,
            0 <= old(cursor).index <= old(cursor).list_own.list.len(),
            old(cursor).list_own.metadata_perms.len() == old(cursor).list_own.list.len(),
            old(cursor).list_own.list.len() > 0 ==> list_id == old(cursor).list_own.list_id,
            old(cursor).list_own.list_id != 0 ==> list_id == old(cursor).list_own.list_id,
        ensures
            ({
                let res = Self::list_insert(
                    *old(cursor),
                    *old(link),
                    metadata_perms,
                    list_id,
                );

                res.0 == *final(cursor) && res.1 == *final(link)
            }),
    {
        let ghost idx = cursor.index;
        let ghost link_paddr = link.slot_vaddr;
        let tracked list_entry = LinkOwner { slot_vaddr: link_paddr, in_list: list_id };

        cursor.list_own.list.tracked_insert(idx, list_entry);
        cursor.list_own.metadata_perms.tracked_insert(idx, metadata_perms);
        cursor.list_own.list_id = list_id;
        cursor.index = idx + 1;
        *link = LinkOwner { slot_vaddr: link_paddr, in_list: list_id };
    }

    pub open spec fn front_owner(list_own: LinkedListOwner<M>) -> Self {
        CursorOwner::<M> { list_own: list_own, index: 0 }
    }

    pub open spec fn cursor_mut_at_owner(list_own: LinkedListOwner<M>, index: int) -> Self {
        CursorOwner::<M> { list_own: list_own, index: index }
    }

    pub proof fn tracked_cursor_mut_at_owner(
        tracked list_own: LinkedListOwner<M>,
        index: int,
    ) -> tracked Self
        returns
            Self::cursor_mut_at_owner(list_own, index),
    {
        let tracked res = CursorOwner::<M> { list_own, index };
        res
    }

    pub proof fn tracked_front_owner(tracked list_own: LinkedListOwner<M>) -> tracked Self
        returns
            Self::front_owner(list_own),
    {
        let tracked res = CursorOwner::<M> { list_own, index: 0 };
        res
    }

    pub open spec fn back_owner(list_own: LinkedListOwner<M>) -> Self {
        CursorOwner::<M> {
            list_own: list_own,
            index: if list_own.list.len() > 0 {
                list_own.list.len() - 1
            } else {
                0
            },
        }
    }

    pub proof fn tracked_back_owner(tracked list_own: LinkedListOwner<M>) -> (tracked res: Self)
        ensures
            res == Self::back_owner(list_own),
    {
        CursorOwner::<M> {
            list_own: list_own,
            index: if list_own.list.len() > 0 {
                list_own.list.len() - 1
            } else {
                0
            },
        }
    }
}

impl<M: AnyFrameMeta + MaxSize<LINK_INNER_SIZE>> UniqueFrameOwner<Link<M>> {
    pub open spec fn frame_link_inv(&self, regions: MetaRegionOwners) -> bool {
        &&& self.meta_value(regions).prev is None
        &&& self.meta_value(regions).next is None
        &&& self.meta_own.slot_vaddr == regions.slots[self.slot_index].addr()
        &&& regions.slot_owners[self.slot_index].in_list_perm.value() == 0
    }
}

impl<M: AnyFrameMeta + MaxSize<LINK_INNER_SIZE>> UniqueFrame<Link<M>> {
    pub open spec fn frame_link_inv(
        self,
        owner: UniqueFrameOwner<Link<M>>,
        regions: MetaRegionOwners,
    ) -> bool {
        &&& self.meta_value(owner).prev is None
        &&& self.meta_value(owner).next is None
        &&& owner.meta_own.slot_vaddr == regions.slots[owner.slot_index].addr()
        &&& regions.slot_owners[owner.slot_index].in_list_perm.value() == 0
    }
}

} // verus!
