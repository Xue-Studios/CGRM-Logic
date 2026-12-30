---
name: cgrm-logic
description: Verify boolean code refactors, formal arguments/syllogisms, finite-domain integer CSP puzzles, Datalog deductive rules, and software dependency graphs deterministically using CGRM-Logic.
---

# CGRM-Logic Formal Verification Skill

Use `cgrm-logic` to offload formal reasoning, boolean refactor verification, constraint satisfaction, deductive inference, and dependency analysis to an exact pure-Rust solver (`~25–90 µs`).

## Supported `kind` Modes
- `equivalent`: Prove two boolean code expressions 100% equivalent or return an exact diverging counterexample.
- `entails`: Prove whether premises logically entail a conclusion (`VALID`) or refute fallacies with an exact counterexample (`INVALID`).
- `sat` / `tautology`: Exact Tseitin CNF + DPLL SAT solver.
- `csp`: Exact finite-domain integer constraint satisfaction (`all_different` + arithmetic comparisons).
- `deduce`: Stratified Datalog least fixed-point deduction with step-by-step proof trace.
- `graph`: Cycle/deadlock detection, Kahn topological sort, and exact Dijkstra shortest paths.
