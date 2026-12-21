// SPDX-License-Identifier: MPL-2.0
//! Contracts for the mutable entry API in `alloc::collections::btree_map`.
//! Based on Rust 1.100.0, `library/alloc/src/collections/btree/map.rs` and
//! `map/entry.rs`. The two methods share an exclusive borrow of the stored value.
use alloc::collections::btree_map::{BTreeMap, Entry};
#[cfg(verus_keep_ghost)]
use core::alloc::AllocatorClone;
use vstd::{
    laws_cmp::{obeys_cmp, obeys_cmp_concrete_eq},
    prelude::*,
    std_specs::btree::{btree_map_insert_ensures, btree_map_remove_ensures, btree_map_wf},
};

verus! {

/// Only the value before and after the entry borrow is exposed by these contracts.
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(A)]
pub struct ExEntry<'a, K: 'a, V: 'a, A: AllocatorClone>(Entry<'a, K, V, A>);

/// Value at the entry when the map is borrowed, or `None` for a vacant entry.
pub uninterp spec fn entry_value<K, V, A: AllocatorClone>(entry: Entry<'_, K, V, A>) -> Option<V>;

/// Value left at the entry when its borrow ends. The entry may also be removed.
#[verifier::prophetic]
pub uninterp spec fn entry_final_value<K, V, A: AllocatorClone>(
    entry: Entry<'_, K, V, A>,
) -> Option<V>;

/// Relates the entry's initial and final values to the map's insert and remove contracts.
pub open spec fn btree_map_entry_ensures<K: Ord, V, A: AllocatorClone>(
    old_map: &BTreeMap<K, V, A>,
    final_map: &BTreeMap<K, V, A>,
    key: K,
    initial_value: Option<V>,
    final_value: Option<V>,
) -> bool {
    match final_value {
        Some(v) => btree_map_insert_ensures(old_map, final_map, key, v, initial_value),
        None => btree_map_remove_ensures(old_map, final_map, &key, initial_value),
    }
}

pub broadcast proof fn lemma_btree_map_entry_ensures_if_obeys_cmp_concrete_eq<
    K: Ord,
    V,
    A: AllocatorClone,
>(
    old_map: &BTreeMap<K, V, A>,
    final_map: &BTreeMap<K, V, A>,
    key: K,
    initial_value: Option<V>,
    final_value: Option<V>,
)
    requires
        obeys_cmp::<K>(),
        obeys_cmp_concrete_eq::<K>(),
        btree_map_wf(old_map),
        #[trigger] btree_map_entry_ensures(old_map, final_map, key, initial_value, final_value),
    ensures
        initial_value == old_map@.get(key),
        final_map@ == match final_value {
            Some(v) => old_map@.insert(key, v),
            None => old_map@.remove(key),
        },
{
    broadcast use {
        vstd::std_specs::btree::lemma_btree_map_insert_ensures_if_obeys_cmp_concrete_eq,
        vstd::std_specs::btree::lemma_btree_map_remove_ensures_if_obeys_cmp_concrete_eq,
    };

}

/// An unused entry preserves the binding. Mutations of an occupied entry use
/// the stored key that compares equal to the query. A vacant entry inserts
/// with the supplied key.
pub assume_specification<'a, K: Ord, V, A: AllocatorClone>[ BTreeMap::<K, V, A>::entry ](
    map: &'a mut BTreeMap<K, V, A>,
    key: K,
) -> (entry: Entry<'a, K, V, A>)
    ensures
        has_resolved(entry) ==> entry_final_value(entry) == entry_value(entry),
        btree_map_wf(old(map)) ==> btree_map_wf(final(map)),
        btree_map_entry_ensures(
            old(map),
            final(map),
            key,
            entry_value(entry),
            entry_final_value(entry),
        ),
;

/// Rust calls `OccupiedEntry::into_mut` or `VacantEntry::insert(default)`.
/// Both return a mutable reference to the value stored at this entry.
pub assume_specification<'a, K: Ord, V, A: AllocatorClone>[ Entry::<'a, K, V, A>::or_insert ](
    entry: Entry<'a, K, V, A>,
    default: V,
) -> (value: &'a mut V)
    ensures
        *value == entry_value(entry).unwrap_or(default),
        entry_final_value(entry) == Some(*final(value)),
;

} // verus!
