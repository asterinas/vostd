# Formal Verification of Asterinas OSTD with Verus

[![docs](https://img.shields.io/badge/docs-vostd-blue)](https://asterinas.github.io/vostd/verusdoc)
[![verify](https://img.shields.io/github/actions/workflow/status/asterinas/vostd/ci.yml?branch=main&label=verify)](https://github.com/asterinas/vostd/actions/workflows/ci.yml)
[![verify (verus-lang/verus)](https://img.shields.io/github/actions/workflow/status/asterinas/vostd/ci-upstream-verus.yml?branch=main&label=verify%20(verus-lang%2Fverus))](https://github.com/asterinas/vostd/actions/workflows/ci-upstream-verus.yml)

> [!NOTE]
> This repository is currently in a transitional state: the components under `ostd/src/sync`, `ostd/libs/id-alloc`, `ostd/src/io/io_port` and `ostd/src/boot/memory_region.rs` track Asterinas [v0.19.0](https://github.com/asterinas/asterinas/releases/tag/v0.19.0), while every other OSTD component is still based on [v0.16.0](https://github.com/asterinas/asterinas/releases/tag/v0.16.0).

## Overview

The `vostd` project provides a formally-verified version of [OSTD](https://asterinas.github.io/book/ostd/index.html), the (unofficial) standard library for OS development in safe Rust. OSTD encapsulates low-level hardware interactions—which require `unsafe` Rust—into a small set of high-level, safe abstractions, enabling complex, general-purpose OSes like [Asterinas](https://github.com/asterinas/asterinas) to be written entirely in safe Rust. By design, OSTD guarantees *soundness*: no undefined behavior is possible regardless of how its API is used. The goal of `vostd` is to bolster this soundness through formal verification with [Verus](https://github.com/verus-lang/verus).

This work is ongoing. Our current focus is OSTD's *memory management* and *synchronization* subsystems—core components directly tied to kernel memory safety—and we aim to extend verification to further parts of OSTD over time.

## Publications

This project is tied to the following papers:

- 🏆 **CortenMM** — *CortenMM: Efficient Memory Management with Strong Correctness Guarantees*, SOSP 2025 (**Best Paper Award**). Concurrency proofs for OSTD memory management. [[paper](https://dl.acm.org/doi/10.1145/3731569.3764836)] [[code](https://github.com/TELOS-syslab/CortenMM-Artifact)]
- **KVerus** — *KVerus: Scalable and Resilient Formal Verification Proof Generation for Rust Code*, ASE 2026 (Industry Track). Retrieval-augmented, self-adaptive proof synthesis and repair for Verus. KVerus-generated proofs accepted upstream are tracked under the [`AI-assist` label](https://github.com/asterinas/vostd/pulls?q=is%3Apr+label%3AAI-assist+). [[paper](https://dl.acm.org/doi/10.1145/3832783.3834503)] [[code](https://github.com/asterinas/KVerus)]
- **StarVerus** - *StarVerus: LLM-Powered Multi-Agent Collaboration for Industrial Rust Code Verification Automation*, KDD 2026 (ADS Track). Multi-agent verification for industrial Rust. [[paper](https://dl.acm.org/doi/10.1145/3770855.3818485)]
- **Beyond Benchmarks** — *Beyond Benchmarks: A Case Study of LLM-Generated Verus Specification Failures on Asterinas Vostd*, ASE 2026 (Industry Track). [[paper](https://dl.acm.org/doi/10.1145/3832783.3834504)]
- **Verified RCU Reclamation** — *Towards Verified RCU Reclamation in Asterinas under Relaxed Memory*, arXiv preprint, 2026. Weak-memory reasoning in Verus for verifying OSTD's RCU reclamation beyond sequential consistency. [[paper](https://arxiv.org/abs/2612.17460)]

## Bugs Found by Verification

Formal verification has surfaced real bugs in OSTD and the upstream Asterinas kernel, including undefined behavior, deadlocks, arithmetic overflows, and reachable panics. We track them in [issue #645](https://github.com/asterinas/vostd/issues/645).

## Project Structure

```tree
vostd/
├── dv/               # Build system
├── ostd/
│   ├── libs/         # Auxiliary libraries for OSTD
│   │   ├── align_ext/
│   │   ├── id-alloc/
│   │   └── ostd-pod/
│   ├── specs/        # Verus specifications
│   └── src/          # OSTD implementation and proofs
└── verified_libs/    # Auxiliary verified libraries
    ├── bitflags/
    └── vstd_extra/
```

## Building

### Prerequisites

- [Install Rust](https://www.rust-lang.org/tools/install).

### Build Verus

```bash
make verus      # or: cargo dv bootstrap
```

Verus is cloned and built under `tools/verus`. If the download fails, clone it manually into `tools/verus` and re-run `cargo dv bootstrap`.

> [!NOTE]
> We use our [own fork](https://github.com/asterinas/verus) of Verus, kept in sync with upstream. To build against upstream Verus instead, use `cargo dv bootstrap --upstream-verus` (however, we do not guarantee our code will always verify with the upstream version).

### Verify

```bash
make                                                                # verify OSTD and its dependencies for x86_64 (same as make verify-x86)
make all                                                            # verify OSTD for x86_64, RISC-V, LoongArch and AArch64
make verify-riscv                                                   # verify the RISC-V arch code of OSTD (or: cargo dv verify --target riscv64imac-unknown-none-elf)
make verify-loongarch                                               # verify the LoongArch arch code of OSTD (or: cargo dv verify --target loongarch64-unknown-none-softfloat)
make verify-arm                                                     # verify OSTD for AArch64 (or: cargo dv verify --target aarch64-unknown-none-softfloat)
cargo dv focus --package ostd                                       # ostd only, skip dependency proofs
cargo dv focus --package ostd -- --verify-only-module sync::rwlock  # verify one ostd module
cargo dv verify --package vstd_extra                                # the verified dependency crate
```

Partial verification selectors such as `--verify-only-module` require the
`focus` command.

`--package` (`-p`) selects packages; `--target` selects the Rust target triple
(default: `x86_64-unknown-none`).

Verify bzImage mappings on the [Linux host target](dv/README.md#linux-host-target),
assuming valid setup ELF address and offset ranges:

```bash
cargo dv verify -p linux-bzimage-builder --target x86_64-unknown-linux-gnu
```

### Clean

```bash
make clean      # or: cargo dv clean          # remove build artifacts for a fresh build
```

### Build & Docs

```bash
make build      # or: cargo dv build               # build the verification targets
make doc        # or: cargo dv doc --package ostd  # generate API docs at doc/index.html
```

> [!NOTE]
> Run `cargo dv build` before invoking `cargo dv doc` directly.

The generated documentation can be found at `doc/`.
An [online version](https://asterinas.github.io/vostd/verusdoc) is also available.

### IDE Support

- VSCode: [`verus-analyzer`](https://marketplace.visualstudio.com/items?itemName=verus-lang.verus-analyzer)
- Emacs: [`verus-mode`](https://github.com/verus-lang/verus-mode.el)

## Contributing

We welcome your contributions! Follow the
[VOSTD Verus Coding Guidelines](docs/coding-guidelines/README.md)
for coding, specification, proof, naming, and organization conventions.

Before submitting:

- Run `make verus-upgrade` (`cargo dv bootstrap --upgrade`) to update the supported Verus toolchain.
- Run `make fmt` to format your changes, including the build tool in `dv/`; formatting is enforced.
- For changes to OSTD or verified libraries, run `make` to verify them.

For changes to Verus itself, prefer contributing to
[upstream Verus](https://github.com/verus-lang/verus)
to minimize differences between upstream and our fork.
