//! What a thread may do to one page-table node: the [`PtBundle`] of
//! permissions its lock hands out, and the linear [`PtParentage`] ticket that
//! records which slot owns it.
//!
//! | piece | where |
//! |---|---|
//! | a node's identity | its [`PtLockConst`], whose `key` is its physical address |
//! | a node's lock | `PageTablePageMeta::lock`, in the metadata region |
//! | a node's contents | the [`PtBundle`], in its lock or held by a thread |
//! | a parent-to-child edge | a [`PtParentage`] ticket, in the parent's [`PtBundle::tickets`] |
//!
//! # The edge is a resource
//!
//! A node has exactly one [`PtParentage`] ticket while some PTE points at it.
//! Installing it into the parent's bundle represents the edge; withdrawing it
//! detaches the node, which keeps its own lock and goes on being lockable.
//! Both happen on the rewiring path below, and [`tickets_match`] records the
//! level relation that bounds the depth.
//!
//! [`tickets_match`] ties each ticket to the PTE model's
//! [`PtLockPayload::child_key`], so a holder cannot change where a slot points
//! without moving the matching ticket. Together with [`tickets_complete`] and
//! [`tickets_from`] it is part of [`PtBundle::inv_bundle`], the atomic invariant
//! that must be restored by the time the node is unlocked.
//!
//! The authority tickets are minted from
//! ([`MetaRegionOwners::parentage`]) is recorded in each node's
//! [`PtLockConst`], providing a local way to tell that the child answers to the
//! same authority as its parent's tickets.
//!
//! # Where a ticket lives
//!
//! A node's ticket rides in [`PtBundle::tickets`] of the parent.
//! So a ticket exists exactly while some PTE points at the node.
//! `Child::into_pte` mints one ([`MetaRegionOwners::tracked_mint_parentage`])
//! as a slot takes ownership of a child; `Child::from_pte` retires it
//! ([`MetaRegionOwners::tracked_release_parentage`]) as the slot gives that
//! ownership up.
//!
//! A parentless node has no ticket. A node fresh out of `PageTableNode::alloc`, and a
//! node detached into a `PageTableFrag`, are both unticketed, and that
//! absence is readable from `regions` alone -- no lock, no tree walk.
//!
//! # Rewiring a slot
//!
//! A ticket enters and leaves its parent's bundle in two steps, because the
//! two things it must agree with move at different times:
//!
//! 1. `NodeOwner::tracked_take_slot_node` takes the child's counted token
//!    *and* its ticket out together, leaving the slot ticket-free. The ticket
//!    goes to `Child::from_pte`, which retires it.
//! 2. `Child::into_pte` mints the replacement, and
//!    `NodeOwner::tracked_put_slot_node` puts the new token in -- but not the
//!    ticket, because `child_key` still names the old child.
//! 3. `PageTableNode::write_pte` writes the PTE and installs the ticket in
//!    the same step, which is the only moment at which they can be made to
//!    agree. It is the one route into [`PtBundle::tickets`].
//!
//! [`tickets_wf_except`] is the state between 1 and 3: everything holds but
//! the one slot being rewired, which holds no ticket.
//!
//! The payoff is that `lock_range` delivers a tree whose every grafted edge
//! the holder has the ticket for (`locking::held_nodes_wf`, stated over the owner
//! tree and the bundles it holds). That follows from [`tickets_complete`] and
//! `PageTableOwner::pt_edge_at`, which forces a grafted child's
//! `node_permission` to be `Some` -- so a slot that has a child owns its
//! token, and a slot that owns a token holds its ticket.
//!
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::map::{GhostMapAuth, GhostPointsTo};
use vstd_extra::ghost_tree::{TreeNode, TreePath};
use vstd_extra::ownership::Inv;
use vstd_extra::prelude::TreeNodeValue;
use vstd_extra::resource::ghost_resource::excl::UniqueToken;

use crate::specs::mm::frame::meta_owners::{PtLockConst, PtLockPayload};
use crate::specs::mm::page_table::node::PageMetaOwner;
use vstd::cell::pcell_maybe_uninit;

use crate::specs::arch::{NR_ENTRIES, NR_LEVELS};

use crate::mm::Paddr;

verus! {

broadcast use vstd_extra::ghost_tree::group_ghost_tree_lemmas;

/// The exclusive right for the node at a physical address to be some parent's
/// child, carrying that node's level.
pub tracked struct PtParentage {
    tracked points_to: GhostPointsTo<Paddr, nat>,
}

impl PtParentage {
    /// The parentage authority this ticket came from.
    pub closed spec fn auth(self) -> Loc {
        self.points_to.id()
    }

    /// The node this ticket is for.
    pub closed spec fn paddr(self) -> Paddr {
        self.points_to.key()
    }

    /// That node's level.
    pub closed spec fn level(self) -> nat {
        self.points_to.value()
    }

    /// **One parent per node.** Two tickets from the same authority never
    /// name the same physical address.
    pub proof fn lemma_unique(tracked &mut self, tracked other: &Self)
        requires
            old(self).auth() == other.auth(),
        ensures
            final(self).auth() == old(self).auth(),
            final(self).paddr() == old(self).paddr(),
            final(self).level() == old(self).level(),
            final(self).paddr() != other.paddr(),
    {
        self.points_to.disjoint(&other.points_to);
    }

    /// Returns the ticket to its authority, retiring the key.
    pub proof fn tracked_into_auth(tracked self, tracked auth: &mut GhostMapAuth<Paddr, nat>)
        requires
            self.auth() == old(auth).id(),
        ensures
            final(auth).id() == old(auth).id(),
            final(auth)@ == old(auth)@.remove(self.paddr()),
    {
        auth.delete_points_to(self.points_to);
    }

    /// Mints the ticket of a fresh node at `paddr`.
    pub proof fn tracked_new(
        tracked auth: &mut GhostMapAuth<Paddr, nat>,
        paddr: Paddr,
        level: nat,
    ) -> (tracked res: Self)
        requires
            !old(auth)@.contains_key(paddr),
        ensures
            final(auth).id() == old(auth).id(),
            final(auth)@ == old(auth)@.insert(paddr, level),
            res.auth() == final(auth).id(),
            res.paddr() == paddr,
            res.level() == level,
    {
        let tracked points_to = auth.insert(paddr, level);
        PtParentage { points_to }
    }
}

/// Everything owned by the lock of one page-table node: its
/// payload, the tickets of the children its PTEs point to, and a token whose
/// location ties this bundle to that one lock.
///
/// Identity is *derived* ([`Self::lock_const`]) rather than stored, so the
/// fields are only what the lock holder may change. The ticket obligations
/// live in [`tickets_match`], [`tickets_from`] and [`tickets_complete`],
/// carried by [`PtBundle::inv_bundle`].
pub tracked struct PtBundle {
    tracked token: UniqueToken,
    tracked value: PtLockPayload,
    tracked tickets: Map<int, PtParentage>,
}

impl PtBundle {
    pub closed spec fn value(self) -> PtLockPayload {
        self.value
    }

    pub closed spec fn loc(self) -> Loc {
        self.token.id()
    }

    /// This node's flat-tree depth: `0` at the root, `NR_LEVELS - 1` at
    /// level-1 nodes.
    ///
    /// Derived, not stored. The node's depth has exactly one representation,
    /// the payload's `pt_level`, which is part of the node's identity
    /// ([`Self::lock_const`]) and so fixed for its lifetime;
    /// [`PtLockPayload::inv`] keeps `pt_level` in range, which is what makes
    /// the subtraction meaningful.
    pub open spec fn level(self) -> nat {
        (NR_LEVELS - self.value().pt_level) as nat
    }

    pub closed spec fn tickets(self) -> Map<int, PtParentage> {
        self.tickets
    }

    pub open spec fn key(self) -> Paddr {
        self.value().key()
    }

    /// This node's identity: the lock constant its lock was created with.
    pub open spec fn lock_const(self) -> PtLockConst {
        PtLockConst { loc: self.loc(), key: self.value().key(), consts: self.value().consts() }
    }

    /// Where this node's child tickets came from.
    pub open spec fn auth(self) -> Loc {
        self.value().parentage_auth
    }

    /// Whether this node's PTE at slot `i` points at a child node.
    pub open spec fn has_edge(self, i: int) -> bool {
        self.tickets().contains_key(i)
    }

    /// The physical address slot `i` points at, if any.
    pub open spec fn edge(self, i: int) -> Option<Paddr> {
        if self.has_edge(i) {
            Some(self.tickets()[i].paddr())
        } else {
            None
        }
    }

    /// What the lock promises about a bundle at rest.
    ///
    /// Node-local: the payload's own invariant plus the ticket
    /// properties that survive a lock/unlock cycle. Those have to be here
    /// rather than only in a held-tree property, because a bundle's tickets travel
    /// *inside* the bundle into the lock: whatever the atomic invariant does
    /// not say about them is forgotten when the lock is taken.
    ///
    /// All three ticket properties are here, and none is in
    /// `NodeOwner::holds`. They cannot all be: [`tickets_complete`] ties a
    /// ticket to the slot's counted token, which moves with
    /// `tracked_put_slot_node`, while [`tickets_match`] ties it to the PTE
    /// model's `child_key`, which moves with `write_pte` -- so a holder
    /// rewiring a slot necessarily breaks one of them in between. What it
    /// owes is to have restored all of them by the time the bundle goes
    /// back in its lock, which is exactly what `inv_bundle` is for.
    pub open spec fn inv_bundle(self) -> bool {
        &&& self.value().inv()
        &&& self.level() < NR_LEVELS
        &&& self.level() + 1 == NR_LEVELS ==> forall|i: int|
            0 <= i < NR_ENTRIES ==> (#[trigger] self.value().child_key(i)) is None
        &&& tickets_from(self)
        &&& tickets_complete(self)
        &&& tickets_match(self)
    }

    /// Reads the payload.
    pub proof fn tracked_borrow_value(tracked &self) -> (tracked res: &PtLockPayload)
        returns
            self.value(),
    {
        &self.value
    }

    /// The bundle with its payload replaced, keeping identity and tickets.
    pub closed spec fn with_value(self, v: PtLockPayload) -> Self {
        PtBundle { value: v, ..self }
    }

    pub proof fn lemma_with_value(self, v: PtLockPayload, w: PtLockPayload)
        ensures
            self.with_value(self.value()) == self,
            self.with_value(v).with_value(w) == self.with_value(w),
            self.with_value(v).value() == v,
            self.with_value(v).loc() == self.loc(),
            self.with_value(v).tickets() == self.tickets(),
    {
    }

    /// Mutably borrows the payload
    pub(in crate::specs::mm::page_table) proof fn tracked_borrow_mut_value(
        tracked &mut self,
    ) -> (tracked res: &mut PtLockPayload)
        ensures
            *res == old(self).value(),
            final(self).value() == *final(res),
            final(self).loc() == old(self).loc(),
            final(self).tickets() == old(self).tickets(),
            *final(self) == old(self).with_value(final(self).value()),
    {
        &mut self.value
    }

    /// The permission for the `nr_children` cell, and nothing else.
    ///
    /// One of the *checked* payload operations. `tracked_borrow_mut_value` is
    /// confined to the proof layer; executable code reaches a payload only
    /// through these, each of which pins every field it does not name. So a
    /// holder writing a counter provably cannot disturb the tickets, the slot
    /// snapshots or the PTE model -- which is what makes the obligations in
    /// [`Self::inv_bundle`] something only the proof layer can owe.
    pub proof fn tracked_borrow_mut_nr_children(tracked &mut self) -> (tracked res:
        &mut pcell_maybe_uninit::PointsTo<u16>)
        ensures
            *res == old(self).value().meta.nr_children,
            final(self).value() == (PtLockPayload {
                meta: PageMetaOwner { nr_children: *final(res), ..old(self).value().meta },
                ..old(self).value()
            }),
            final(self).loc() == old(self).loc(),
            final(self).level() == old(self).level(),
            final(self).tickets() == old(self).tickets(),
            *final(self) == old(self).with_value(final(self).value()),
    {
        &mut self.value.meta.nr_children
    }

    /// The permission for the `stray` cell, and nothing else. See
    /// [`Self::tracked_borrow_mut_nr_children`].
    pub proof fn tracked_borrow_mut_stray_cell(tracked &mut self) -> (tracked res:
        &mut pcell_maybe_uninit::PointsTo<bool>)
        ensures
            *res == old(self).value().meta.stray,
            final(self).value() == (PtLockPayload {
                meta: PageMetaOwner { stray: *final(res), ..old(self).value().meta },
                ..old(self).value()
            }),
            final(self).loc() == old(self).loc(),
            final(self).level() == old(self).level(),
            final(self).tickets() == old(self).tickets(),
            *final(self) == old(self).with_value(final(self).value()),
    {
        &mut self.value.meta.stray
    }

    /// Sets the model half of the `stray` flag, and nothing else. The bundle's
    /// own value moves through [`Self::tracked_borrow_mut_stray_cell`]; the
    /// two must agree before the bundle goes back in its lock
    /// ([`PtLockPayload::inv`]).
    pub proof fn tracked_set_stray(tracked &mut self, stray: bool)
        ensures
            final(self).value() == (PtLockPayload { stray, ..old(self).value() }),
            final(self).loc() == old(self).loc(),
            final(self).level() == old(self).level(),
            final(self).tickets() == old(self).tickets(),
            *final(self) == old(self).with_value(final(self).value()),
    {
        self.value.stray = stray;
    }

    /// The permission for the node's PTE array, and nothing else. See
    /// [`Self::tracked_borrow_mut_nr_children`].
    ///
    /// Writing a PTE through this changes `child_key`, so the caller still
    /// owes [`tickets_match`] -- that is what `PageTableNode::write_pte`
    /// discharges by installing the slot's ticket in the same step.
    pub proof fn tracked_borrow_mut_ptes(tracked &mut self) -> (tracked res:
        &mut vstd_extra::array_ptr::PointsTo<usize, NR_ENTRIES>)
        ensures
            *res == old(self).value().ptes,
            final(self).value() == (PtLockPayload { ptes: *final(res), ..old(self).value() }),
            final(self).loc() == old(self).loc(),
            final(self).level() == old(self).level(),
            final(self).tickets() == old(self).tickets(),
            *final(self) == old(self).with_value(final(self).value()),
    {
        &mut self.value.ptes
    }

    /// The frame item permissions this node's PTEs map, and nothing else. See
    /// [`Self::tracked_borrow_mut_nr_children`].
    pub proof fn tracked_borrow_mut_frame_perms(tracked &mut self) -> (tracked res: &mut Map<
        int,
        crate::specs::mm::frame::frame_specs::FrameRawPerms,
    >)
        ensures
            *res == old(self).value().frame_perms,
            final(self).value() == (PtLockPayload {
                frame_perms: *final(res),
                ..old(self).value()
            }),
            final(self).loc() == old(self).loc(),
            final(self).level() == old(self).level(),
            final(self).tickets() == old(self).tickets(),
            *final(self) == old(self).with_value(final(self).value()),
    {
        &mut self.value.frame_perms
    }

    /// The payload replaced, in tracked form.
    proof fn tracked_with_value(tracked self, tracked v: PtLockPayload) -> (tracked res: Self)
        ensures
            res == self.with_value(v),
    {
        PtBundle { value: v, ..self }
    }

    /// Takes slot `i`'s ticket out of the bundle, leaving the slot edgeless.
    ///
    /// The payload is untouched, so on its own this breaks
    /// [`tickets_match`]: the caller owes a matching `child_key` update
    /// through [`Self::tracked_borrow_mut_value`] before the bundle can be
    /// assembled again. Paired with it by
    /// `NodeOwner::tracked_take_slot_node`, which moves the child's counted
    /// token in the same step.
    pub proof fn tracked_take_ticket(tracked &mut self, i: int) -> (tracked res: Option<
        PtParentage,
    >)
        ensures
            res == if old(self).has_edge(i) {
                Some(old(self).tickets()[i])
            } else {
                None
            },
            final(self).tickets() == old(self).tickets().remove(i),
            !final(self).has_edge(i),
            final(self).value() == old(self).value(),
            final(self).loc() == old(self).loc(),
            final(self).level() == old(self).level(),
            final(self).lock_const() == old(self).lock_const(),
            forall|j: int| j != i ==> #[trigger] final(self).edge(j) == old(self).edge(j),
    {
        let tracked res = if self.tickets.contains_key(i) {
            Some(self.tickets.tracked_remove(i))
        } else {
            None
        };
        assert(self.tickets() =~= old(self).tickets().remove(i));
        res
    }

    /// Puts `t` into slot `i`, which has no ticket. The dual of
    /// [`Self::tracked_take_ticket`], with the same obligation on the
    /// payload.
    pub proof fn tracked_put_ticket(tracked &mut self, i: int, tracked t: Option<PtParentage>)
        requires
    // Passing `None` is a no-op, so it needs no empty slot: a
    // prop-only PTE write hands the slot's ticket straight back.

            t is Some ==> !old(self).has_edge(i),
        ensures
            final(self).tickets() == if t is Some {
                old(self).tickets().insert(i, t->Some_0)
            } else {
                old(self).tickets()
            },
            final(self).edge(i) == match t {
                Some(x) => Some(x.paddr()),
                None => old(self).edge(i),
            },
            final(self).value() == old(self).value(),
            final(self).loc() == old(self).loc(),
            final(self).level() == old(self).level(),
            final(self).lock_const() == old(self).lock_const(),
            forall|j: int| j != i ==> #[trigger] final(self).edge(j) == old(self).edge(j),
    {
        let ghost t0 = t;
        if t is Some {
            self.tickets.tracked_insert(i, t.tracked_unwrap());
            assert(self.tickets() =~= old(self).tickets().insert(i, t0->Some_0));
        } else {
            assert(self.tickets() =~= old(self).tickets());
        }
    }

    /// Creates the bundle of a fresh node, with no tickets.
    pub proof fn tracked_new(tracked value: PtLockPayload) -> (tracked res: Self)
        ensures
            res.value() == value,
            res.tickets() == Map::<int, PtParentage>::empty(),
            forall|i: int| !#[trigger] res.has_edge(i),
    {
        PtBundle { token: UniqueToken::alloc(()), value, tickets: Map::tracked_empty() }
    }

    /// Two bundles never share a lock location.
    pub proof fn lemma_distinct(tracked &mut self, tracked other: &Self)
        ensures
            *final(self) == *old(self),
            final(self).loc() != other.loc(),
    {
        self.token.validate_with_other(&other.token);
    }
}

/// Every ticket this bundle holds names the node its PTE model points to, one
/// level down, so a holder cannot rewire a ticketed slot without moving the
/// ticket.
///
/// One-directional on purpose. A slot may point at a page table node without
/// a ticket for it: a *borrowed* slot -- a user page table's kernel half --
/// points at a node another page table owns, whose ticket answers to that
/// page table's authority. What `locking::held_nodes_wf` requires instead is that
/// every *grafted* child be ticketed, which is what makes the subtree a
/// holder actually has a tree. Slots it has not descended into need nothing.
///
/// Part of [`PtBundle::inv_bundle`], so the lock promises it -- but a holder
/// rewiring a slot breaks it for that slot in between; see
/// [`tickets_wf_except`].
pub open spec fn tickets_match(b: PtBundle) -> bool {
    forall|i: int|
        #![trigger b.tickets().contains_key(i)]
        b.has_edge(i) ==> {
            &&& 0 <= i < NR_ENTRIES
            &&& b.value().child_key(i) == b.edge(i)
            &&& b.tickets()[i].level() == b.level() + 1
        }
}

} // verus!
verus! {

// Kept although nothing builds a `TreeNode<PtBundle>` any more: removing this
// impl changes how the `TreeNodeValue` trait is encoded, and that destabilises
// five `structural_inv` proofs over in `specs::mm::embedding`. The fragility is
// theirs, not this impl's, but deleting it is not free.
impl TreeNodeValue<NR_LEVELS> for PtBundle {
    open spec fn la_inv(self, lv: nat) -> bool {
        self.level() == lv
    }

    /// **The edge relation.** A present child is the node this bundle's PTE
    /// model names, so [`TreeNode::inv`] on a held tree already carries the
    /// structural agreement between a parent's PTEs and its children.
    ///
    /// Deliberately in terms of `child_key` and not [`PtBundle::edge`]: a
    /// bundle with no tickets must still be able to have children, or a
    /// tree of them would be unbuildable. [`tickets_match`] is what ties the
    /// PTE model back to the tickets, and it is required of assembled trees.
    open spec fn rel_children(self, index: int, child: Option<Self>) -> bool {
        match child {
            Some(c) => self.value().child_key(index) == Some(c.key()),
            None => true,
        }
    }
}

impl Inv for PtBundle {
    open spec fn inv(self) -> bool {
        true
    }
}

/// Every ticket this bundle holds came from the authority the bundle records.
///
/// Part of [`PtBundle::inv_bundle`], like [`tickets_match`] and
/// [`tickets_complete`]. Unlike those two it is never broken in between: no
/// operation changes which authority a ticket answers to.
pub open spec fn tickets_from(b: PtBundle) -> bool {
    forall|i: int|
        0 <= i < NR_ENTRIES && #[trigger] b.has_edge(i) ==> b.tickets()[i].auth() == b.auth()
}

/// What a holder has while it is rewiring slot `i`: every ticket is still
/// right, and every slot but `i` still has the ticket its token entitles it
/// to -- but `i` holds none, because its ticket has been taken out and its
/// replacement is not installed until the PTE is written.
///
/// This is the state between `NodeOwner::tracked_take_slot_node` and
/// `PageTableNode::write_pte`. It exists because [`tickets_complete`] and
/// [`tickets_match`] cannot both hold throughout a rewiring: the former ties
/// a ticket to the slot's counted token, which moves first, and the latter
/// ties it to `child_key`, which moves last. Keeping slot `i` ticket-free in
/// between satisfies [`tickets_match`] vacuously there, and this predicate
/// records the one hole in [`tickets_complete`].
pub open spec fn tickets_wf_except(b: PtBundle, i: int) -> bool {
    &&& !b.has_edge(i)
    &&& forall|j: int| #[trigger]
        b.tickets().contains_key(j) ==> {
            &&& 0 <= j < NR_ENTRIES
            &&& b.value().slot_auth@[j].node is Some
            &&& b.value().child_key(j) == b.edge(j)
            &&& b.tickets()[j].level() == b.level() + 1
        }
    &&& forall|j: int|
        0 <= j < NR_ENTRIES && j != i && (#[trigger] b.value().slot_auth@[j]).node is Some
            ==> b.tickets().contains_key(j)
}

/// Both assembled-ticket clauses survive any change that leaves the tickets,
/// which slots own a child token, and the PTE model alone -- a `nr_children`
/// write, or a frame permission moving in or out of a slot.
pub proof fn lemma_tickets_wf_preserved(b0: PtBundle, b1: PtBundle)
    requires
        tickets_match(b0),
        tickets_complete(b0),
        b1.tickets() == b0.tickets(),
        b1.level() == b0.level(),
        forall|j: int|
            0 <= j < NR_ENTRIES ==> #[trigger] b1.value().child_key(j) == b0.value().child_key(j),
        forall|j: int|
            0 <= j < NR_ENTRIES ==> ((#[trigger] b1.value().slot_auth@[j]).node is Some) == (
            b0.value().slot_auth@[j].node is Some),
    ensures
        tickets_match(b1),
        tickets_complete(b1),
{
    assert forall|j: int| #![trigger b1.tickets().contains_key(j)] b1.has_edge(j) implies {
        &&& 0 <= j < NR_ENTRIES
        &&& b1.value().child_key(j) == b1.edge(j)
        &&& b1.tickets()[j].level() == b1.level() + 1
    } by {
        assert(b0.has_edge(j));
    }
    assert forall|j: int|
        0 <= j < NR_ENTRIES && (
        #[trigger] b1.value().slot_auth@[j]).node is Some implies b1.tickets().contains_key(j) by {
        assert(b0.value().slot_auth@[j].node is Some);
    }
}

/// An assembled bundle whose slot `i` happens to hold no ticket is already
/// mid-rewiring for that slot -- what a PTE write on a frame or absent slot
/// starts from.
pub proof fn lemma_tickets_wf_except_from_wf(b: PtBundle, i: int)
    requires
        tickets_match(b),
        tickets_complete(b),
        !b.has_edge(i),
    ensures
        tickets_wf_except(b, i),
{
}

/// [`tickets_match`] survives rewiring one slot, once both the PTE write and
/// the ticket install have landed.
///
/// A holder breaks it for one slot in between; this is what it uses to show
/// it has put the slot back together before the bundle returns to its lock.
pub proof fn lemma_tickets_match_one_slot(b0: PtBundle, b1: PtBundle, i: int)
    requires
        tickets_match(b0),
        0 <= i < NR_ENTRIES,
        b1.level() == b0.level(),
        forall|j: int| j != i ==> #[trigger] b1.edge(j) == b0.edge(j),
        forall|j: int|
            0 <= j < NR_ENTRIES && j != i ==> #[trigger] b1.value().child_key(j)
                == b0.value().child_key(j),
        forall|j: int| j != i && #[trigger] b1.has_edge(j) ==> b1.tickets()[j] == b0.tickets()[j],
        b1.has_edge(i) ==> {
            &&& b1.value().child_key(i) == b1.edge(i)
            &&& b1.tickets()[i].level() == b1.level() + 1
        },
    ensures
        tickets_match(b1),
{
    assert forall|j: int| #![trigger b1.tickets().contains_key(j)] b1.has_edge(j) implies {
        &&& 0 <= j < NR_ENTRIES
        &&& b1.value().child_key(j) == b1.edge(j)
        &&& b1.tickets()[j].level() == b1.level() + 1
    } by {
        if j != i {
            assert(b0.has_edge(j));
        }
    }
}

/// A slot holds its child's parentage ticket exactly while it holds that
/// child's counted token.
///
/// The ticket and the token are two halves of one ownership: a slot that
/// owns the node it points at holds both, and a slot that holds neither owns
/// nothing it points at -- an absent slot, a mapped frame, or a *borrowed*
/// sub-table that another page table owns. `NodeOwner::tracked_take_slot_node`
/// and `tracked_put_slot_node` move the two together, which is why this
/// never breaks.
///
/// This is the clause that makes ticketing non-vacuous. A grafted child has
/// `node_permission is Some` (`PageTableOwner::pt_edge_at`), which is the
/// slot snapshot's `node`, so every grafted child's slot is ticketed -- what
/// `locking::held_nodes_wf_rec` asks for.
pub open spec fn tickets_complete(b: PtBundle) -> bool {
    &&& forall|i: int| #[trigger]
        b.tickets().contains_key(i) ==> 0 <= i < NR_ENTRIES && b.value().slot_auth@[i].node is Some
    &&& forall|i: int|
        0 <= i < NR_ENTRIES && (#[trigger] b.value().slot_auth@[i]).node is Some
            ==> b.tickets().contains_key(i)
}

} // verus!
