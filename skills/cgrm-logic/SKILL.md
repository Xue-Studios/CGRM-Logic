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
- `deduce`: Datalog least fixed-point deduction with step-by-step proof trace. Positive rules only: no negation, no comparisons, one rule per case instead of `or`.
- `graph`: Cycle/deadlock detection in directed graphs, Kahn topological sort, and exact Dijkstra shortest paths (`start` and `end`).
- `theory`: Consistency of a set of axioms (with the clashing ones), redundant axioms, and proofs of lemmas and theorems.
- `hoare`: Checks a short integer program against `requires` and `ensures` on every input of a bounded range.

## Request
`cgrm-logic spec` prints the exact JSON for each `kind`; send it with `cgrm-logic solve --stdin`. A misspelt field, or one that the `kind` does not read, is an error.

- Operators, tightest first, as in code: `!`, then `==` and `!=`, then `^`, `&&`, `||`, `->`, `<->`.
- In `deduce`, write names in lower case (`ana`), variables as `X`, `Y`, and `?` for what the query looks for.
- Write each name the same way everywhere. `Wet` and `wet`, or `Ana` and `ana`, in one request is an error, because the answer would be about the spelling.
- In `hoare`, `/` drops the fraction, `//` starts a comment, and a block changes an outer variable with `v = ...`, without `let`. An unknown name or function is an error in the request and never `BUG_FOUND`.
- Read `status` first: `yes`, `no`, `contradictory` (the premises clash or no input fits, so nothing follows) or `undecided` (a limit was reached).
- `UNKNOWN (TIMEOUT)`, `UNKNOWN_SPACE_EXCEEDED` and `UNKNOWN_LOOP_LIMIT` mean that nothing was proved either way. Do not report them as true or false.
