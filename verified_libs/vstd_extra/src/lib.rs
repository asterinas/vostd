//! The "extra standard library" for [Verus](https://github.com/verus-lang/verus).
//! Contains various utilities and general datatypes for proofs useful in Asterinas verification,
//! as well as extending [Verus standard library(vstd)](https://verus-lang.github.io/verus/verusdoc/vstd) with additional functionality.
#![no_std]
#![feature(sized_hierarchy)]
#![feature(min_specialization)]
#![feature(btree_cursors)]
#![feature(proc_macro_hygiene)]
#![feature(ptr_metadata)]
#![cfg_attr(verus_keep_ghost, feature(allocator_api))]
#![allow(non_snake_case)]
#![allow(unused_parens)]
#![allow(unused_braces)]
#![allow(rustdoc::invalid_rust_codeblocks)]
#![allow(rustdoc::invalid_html_tags)]
#![allow(rustdoc::broken_intra_doc_links)]

extern crate alloc;

pub use vstd_extra_macros::SpecAccessors;

pub mod arithmetic;
pub mod array_ptr;
pub mod atomic_data;
#[cfg(feature = "irc11")]
pub mod atomic_irc11;
pub mod auxiliary;
pub mod bits;
pub mod drop_tracking;
pub mod external;
pub mod function_properties;
pub mod ghost_tree;
pub mod layout;
pub mod number;
pub mod once;
pub mod ownership;
pub mod resource;
#[cfg(feature = "irc11")]
pub mod scheduler_thread_view;

pub mod map_extra;

pub mod prelude;
pub mod range;
pub mod raw_ptr;
pub mod raw_ptr_extra;
pub mod rcu_objects;
pub mod rcu_read_lease;
pub mod resource_invariant;
pub mod seq_extra;
pub mod set_extra;
pub mod spec_operators;
pub mod state_machine;
pub mod substructural;
pub mod sum;
pub mod temporal_logic;
pub mod transmute;
pub mod typing;
