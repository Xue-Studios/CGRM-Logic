# Contributing to CGRM-Logic

Thank you for your interest in contributing to **CGRM-Logic**, an open-source deterministic logic & formal verification coprocessor maintained by **Xue Studios LLC** (`https://xuestudios.com`).

## Development Guidelines

1. **Zero external solver or GUI dependencies:** Keep SAT/DPLL, CSP, Datalog, graph algorithms, and proof sheet PNG rendering 100% pure Rust without requiring Z3, Python, or system fonts.
2. **Soundness & bit-exact determinism:** Every verdict (`PROVED`, `EQUIVALENT`, `NOT_EQUIVALENT`, `UNIQUE_SOLUTION`, `CYCLE_DETECTED`) must be mathematically sound and produce identical canonical proof `SHA-256` hashes across runs.
3. **Tests & zero warnings:** Run `cargo test` and `cargo build --release` cleanly with zero compiler warnings before opening a Pull Request.

## Licensing & Contributor Agreement

By submitting a Pull Request or other contribution to this repository, you agree that:

1. Your contribution is your original work (or you have the legal right to submit it).
2. Your contribution is licensed under the **Apache License, Version 2.0** (matching `LICENSE`).
3. You grant **Xue Studios LLC** a perpetual, worldwide, non-exclusive, irrevocable license to use, sublicense, distribute, and incorporate your contribution in both open-source releases and commercial/educational software products developed by Xue Studios LLC.
