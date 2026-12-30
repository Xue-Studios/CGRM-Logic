# CGRM-Logic

> **Deterministic formal logic, Tseitin CNF + DPLL SAT/equivalence verifier, finite-domain CSP solver, stratified Datalog deductive engine, graph analyzer, and visual proof sheet renderer for LLMs.**

`CGRM-Logic` is a modular, zero-eval, pure-Rust formal verification coprocessor (`~757 KB` release binary, zero Z3/Python/font dependencies) built by **Xue Studios LLC** to plug into any local or cloud LLM pipeline. Instead of letting an LLM guess boolean refactors, syllogisms, or scheduling constraints in free text, the LLM emits `~44–240` tokens of JSON and `CGRM-Logic` mathematically proves or refutes the claim in **25–90 microseconds** (`0.025–0.090 ms`) with:

1. **Exact Verdict & Witness / Counterexample JSON** (`PROVED`, `EQUIVALENT`, `NOT_EQUIVALENT`, `VALID`, `INVALID (FALLACY)`, `UNIQUE_SOLUTION`, `UNSAT`, `CYCLE_DETECTED`) + canonical `SHA-256` proof hash.
2. **`1600×900` Visual Logic Proof Sheet `.PNG`** (truth matrices, highlighted counterexample chips, CSP assignment grids, Datalog proof traces, and dependency cycle graphs).

---

## Visual Showcase (100% Pure-Rust Output)

### Code Refactor Boolean Equivalence Audit (`0.081 ms` — Catches Hidden Auth Bug)
![Code Auth Refactor Equivalence Audit](docs/assets/code_refactor_bug.png)

### Formal Deductive Syllogism & Fallacy Refutation (`0.043 ms`)
![Deductive Syllogism Fallacy Refutation](docs/assets/syllogism_fallacy.png)

### 5-Task Exact Dependency Schedule (`csp` — `0.050 ms`, Unique Solution Proved)
![5-Task Exact Dependency Schedule CSP](docs/assets/schedule_csp.png)

### Transitive RBAC Permission Proof (`deduce` — `0.083 ms`, Fixed-Point Trace)
![RBAC Transitive Permission Proof Datalog](docs/assets/rbac_deduce.png)

### Software Module Deadlock / Cycle Detector (`graph` — `0.031 ms`)
![Module Dependency Deadlock Detector Graph](docs/assets/dep_cycle_graph.png)

---

## Head-to-Head A/B Benchmark (Local 7B Model — Zero-Shot)

Evaluated on the exact same local 7B model (`cgrm-unified-7b-v2:latest` via Ollama):

| Task | **Without `CGRM-Logic`** (Raw LLM) | **With `CGRM-Logic`** (Rust Solver) | Gain |
| :--- | :--- | :--- | :--- |
| **Auth Refactor Equivalence** | `118 tok` (`4.54 s`) — **HALLUCINATED FALSE counterexample** (`LHS=true, RHS=true`!) | **`47 tok`** (`0.91 s` + `0.084 ms`) — **Exact true counterexample** (`LHS=true, RHS=false`) | **2.5× fewer tokens · 5.0× faster · Eliminated hallucination** |
| **4-Premise Syllogism Fallacy** | `194 tok` (`2.16 s`) | **`44 tok`** (`0.61 s` + `0.060 ms`) — Exact refutation + 16-row matrix | **4.4× fewer tokens · 3.5× faster** |
| **5-Variable Integer CSP Puzzle** | `323 tok` (`3.57 s`) | **`237 tok`** (`2.67 s` + `0.048 ms`) — Proved `UNIQUE_SOLUTION` (`Alpha=2, Beta=4, Delta=5, Epsilon=3, Gamma=1`) | **-27% tokens · Mathematically proved uniqueness** |

## Quick Start

```bash
cargo test
cargo build --release

# Run built-in proof presets (.png + JSON report)
./target/release/cgrm-logic preset code_refactor_bug --png renders/code_refactor_bug.png
./target/release/cgrm-logic preset syllogism_fallacy --png renders/syllogism_fallacy.png
./target/release/cgrm-logic preset schedule_csp --png renders/schedule_csp.png
./target/release/cgrm-logic preset rbac_deduce --png renders/rbac_deduce.png
./target/release/cgrm-logic preset dep_cycle_graph --png renders/dep_cycle_graph.png

# Solve custom LLM JSON query
./target/release/cgrm-logic solve --in examples/schedule_csp.json --png out.png

# Print compact LLM system prompt
./target/release/cgrm-logic spec
```

## Governance, Security & License

- **License:** [Apache License, Version 2.0](LICENSE) — see [NOTICE](NOTICE).
- **Security:** See [SECURITY.md](SECURITY.md) (`security@xuestudios.com`).
- **Contributing:** See [CONTRIBUTING.md](CONTRIBUTING.md) and [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md).

Copyright 2026 **Xue Studios LLC** ([xuestudios.com](https://xuestudios.com)).
