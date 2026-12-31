# CGRM-Logic

> **Deterministic formal logic, sound DPLL SAT/equivalence verifier, finite-domain CSP solver, Datalog deductive engine (positive rules, no negation), graph analyzer, axiomatic theory MUS prover, Hoare imperative program verifier, and visual proof sheet renderer for LLMs.**

`CGRM-Logic` v0.2.0 is a modular, zero-eval, pure-Rust formal verification coprocessor (`~958 KB` release binary, zero Z3/Python/font dependencies) built by **Xue Studios LLC** to plug into any local or cloud LLM pipeline. Instead of letting an LLM guess boolean refactors, syllogisms, scheduling constraints, axiomatic theories, or imperative code contracts in free text, the LLM emits compact JSON and `CGRM-Logic` mathematically verifies or refutes the claim in **0.03–254 ms** with:

1. **Exact Sound Verdict & Witness / Counterexample JSON** (`PROVED`, `EQUIVALENT`, `NOT_EQUIVALENT`, `VALID`, `INVALID (FALLACY)`, `VACUOUS_EXPLOSION`, `UNIQUE_SOLUTION`, `UNSAT`, `CYCLE_DETECTED`, `THEORY_VERIFIED`, `INCONSISTENT_AXIOMS` + Minimal Unsatisfiable Core, `VERIFIED`, `BUG_FOUND`, `NO_PATH`, `UNKNOWN (TIMEOUT)`, `UNKNOWN_SPACE_EXCEEDED`, `UNKNOWN_LOOP_LIMIT`) + canonical `SHA-256` proof hash.
2. **Strict Mathematical Soundness Guarantees:** Running out of budget NEVER masquerades as `UNSAT`, `PROVED`, `NOT_DERIVED` or `BUG_FOUND` — it always returns `UNKNOWN (TIMEOUT)` / `UNKNOWN_SPACE_EXCEEDED` / `UNKNOWN_LOOP_LIMIT` and `status: "undecided"`. Every report has one `status` with the same meaning in all modes: `yes`, `no`, `contradictory` or `undecided`. Budgets count work, not seconds, so the same request gets the same answer on every machine. A field that does not exist, or that the `kind` does not read, is an error, not ignored. So is a name written in two ways or a name that a program never defines. Contradictory premises in `entails` trigger `VACUOUS_EXPLOSION` instead of vacuous `VALID (PROVED)`.
3. **`1600×900` Visual Logic Proof Sheet `.PNG`** (truth matrices, highlighted counterexample chips, CSP assignment grids, Datalog proof traces, dependency cycle graphs, axiomatic MUS/proof chains, and Hoare execution traces).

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

### Axiomatic Theory Consistency, Redundancy & Lemma-Theorem Chain (`theory` — v0.2.0)
![Axiomatic Theory Proof Chain](docs/assets/axiomatic_theory.png)

### Hoare Imperative Program Contract Audit (`hoare` — v0.2.0, Catches Overdraft / Div-by-Zero / Non-Termination)
![Hoare Imperative Contract Audit](docs/assets/hoare_withdraw_bug.png)

---

## Pure-Rust Engine Adversarial Stress Tests (v0.2.0)

| Benchmark | Complexity / Property | Verdict | Solve Time |
| :--- | :--- | :--- | ---: |
| **8-Queens CSP** | 8 vars, 28 diagonal + `all_different` | `SAT` (64 solutions, 905 nodes) | `3.03 ms` |
| **10-Queens CSP** | 10 vars, 45 diagonal + `all_different` | `SAT` (64 solutions, 2,071 nodes) | `12.73 ms` |
| **Pigeonhole `PHP(7,6)`** | 42 boolean vars, classic UNSAT | `UNSAT` (1,439 MOMs DPLL steps) | `22.74 ms` |
| **Pigeonhole `PHP(8,7)`** | 56 boolean vars, classic UNSAT | `UNSAT` (10,079 MOMs DPLL steps) | `254.34 ms` |
| **Explosion Guard** | Contradictory premises `P->Q, P, !Q ⊢ X` | `VACUOUS_EXPLOSION` (`is_proved: false`) | `0.028 ms` |
| **8-Axiom Hidden Contradiction** | Deletion-based Minimal Unsatisfiable Core | `INCONSISTENT_AXIOMS` · MUS `[A2, A4, A7]` | `0.113 ms` |
| **Hoare Euclid GCD** | `while` + `%`, exhaustive `[1..60]²` | `VERIFIED` (`3,600 / 3,600` states) | `5.92 ms` |
| **Hoare `DIV_BY_ZERO` & `NON_TERMINATION`** | Hidden edge-case faults + execution trace | `BUG_FOUND` (`a=0, b=0` / `x=1`) | `0.050 ms` |
| **Hoare Oversized Domain** | `1,030,301` states > `5,000` budget | `UNKNOWN_SPACE_EXCEEDED` (`is_proved: false`) | `0.115 ms` |

---

## Head-to-Head A/B Benchmark & Autoformalization Limits

Evaluated on a local 7B model (`cgrm-unified-7b-v2:latest`, trained only on Sci+Canvas — zero-shot on `CGRM-Logic`):

| Task | **Without `CGRM-Logic`** (Raw 7B) | **With `CGRM-Logic`** (Rust Solver) | Gain / Finding |
| :--- | :--- | :--- | :--- |
| **Auth Refactor Equivalence** | `118 tok` (`4.54 s`) — **HALLUCINATED FALSE counterexample** (`LHS=true, RHS=true`) | **`47 tok`** (`0.91 s` + `0.084 ms`) — **Exact true counterexample** | **2.5× fewer tokens · Eliminated hallucination** |
| **Checkout Imperative Contract (`hoare`)** | `303 tok` — **Falsely certified buggy code as "formally verified"** (`result = -14` missed!) | **`162 tok`** (`0.049 ms`) — **Caught exact bug** (`price=1, coupon=0, shipping=0 -> -14`) | **-46.5% tokens · Prevented silent financial bug** |
| **6-Axiom Reactor Theory (`theory` + 1 repair)** | `226 tok` — **Incomplete MUS** (`{A4, A5}` is satisfiable!) | **`297 tok`** (`0.088 ms`) — **Exact MUS** `[A1, A2, A4, A5]` | **Exact minimal core proved** |
| **Zero-Shot Autoformalization Limit (7B)** | Raw 7B scored `0/5` on unseen Spanish adversarial logic suite | Engine is `100%` exact, but zero-shot 7B still mis-translates negations/early-returns on prose puzzles | **Motivates dedicated Logic autoformalization LoRA (`v3`) or stronger base (Qwen3-8B/14B)** |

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
./target/release/cgrm-logic preset axiomatic_theory --png renders/axiomatic_theory.png
./target/release/cgrm-logic preset hoare_withdraw_bug --png renders/hoare_withdraw_bug.png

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
