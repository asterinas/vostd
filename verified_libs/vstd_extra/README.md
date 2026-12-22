# vstd_extra

This crate extends the Verus standard library (`vstd`) with specifications and reusable proof tools for Asterinas OSTD.

- [`src/external/`](src/external/) provides Verus specifications for APIs from the Rust standard library (including `core` and `alloc`) and third-party crates such as `log` and `spin`. These contracts describe the behavior that proofs may rely on when calling those APIs.
- The other modules under [`src/`](src/) provide reusable proof definitions, models, and lemmas. For example, `seq_extra.rs` and `set_extra.rs` contain lemmas about sequences and sets, and `resource/` contains abstractions for reasoning about resources.
