//! CGRM-Logic: Deterministic exact formal logic, sound DPLL SAT/equivalence verifier,
//! finite-domain CSP solver, Datalog deductive engine, graph analyzer, axiomatic theory
//! consistency/MUS prover, Hoare imperative program verifier, and visual proof renderer.

pub mod csp;
pub mod datalog;
pub mod graph;
pub mod hoare;
pub mod prop;
pub mod theory;
pub mod viz;

use std::time::Instant;

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::csp::{solve_csp, CspResult, CspSpec, CspVarSpec};
use crate::datalog::{run_datalog, DatalogResult, DatalogSpec};
use crate::graph::{analyze_graph, EdgeSpec, GraphResult, GraphSpec};
use crate::hoare::{verify_hoare, HoareResult, HoareSpec, HoareVarSpec};
use crate::prop::{run_entails, run_equivalent, run_sat, run_tautology, PropResult};
use crate::theory::{verify_theory, NamedStatement, TheoryResult, TheorySpec};
pub use crate::viz::render_proof_sheet_png;

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LogicSpec {
    #[serde(default = "def_title")]
    pub title: String,
    /// "sat" | "tautology" | "equivalent" | "entails" | "csp" | "deduce" | "graph" | "theory" | "hoare"
    pub kind: String,

    // Propositional fields
    #[serde(default)]
    pub formula: Option<String>,
    #[serde(default)]
    pub lhs: Option<String>,
    #[serde(default)]
    pub rhs: Option<String>,
    #[serde(default)]
    pub premises: Vec<String>,
    #[serde(default)]
    pub conclusion: Option<String>,

    // Sub-engine specs
    #[serde(default)]
    pub csp: Option<CspSpec>,
    #[serde(default)]
    pub datalog: Option<DatalogSpec>,
    #[serde(default)]
    pub graph: Option<GraphSpec>,
    #[serde(default)]
    pub theory: Option<TheorySpec>,
    #[serde(default)]
    pub hoare: Option<HoareSpec>,
}

fn def_title() -> String { "CGRM-Logic Verification".into() }

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "engine", content = "data")]
pub enum LogicOutcome {
    Prop(PropResult),
    Csp(CspResult),
    Datalog(DatalogResult),
    Graph(GraphResult),
    Theory(TheoryResult),
    Hoare(HoareResult),
}

/// What the answer means, the same for every `kind`. `verdict` says it in the words of
/// each solver; this is the field a program should read.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Status {
    /// Certain: what was asked holds (there is a solution, it follows, there is a path...).
    Yes,
    /// Certain: what was asked does not hold. `NOT_DERIVED` means these facts and rules do not give it.
    No,
    /// Certain: the premises, axioms or preconditions leave no case, so nothing follows from them.
    Contradictory,
    /// Not known: a limit was reached or nothing was asked. Never read it as `No`.
    Undecided,
}

impl Status {
    fn of(verdict: &str) -> Self {
        match verdict {
            "SAT" | "SAT (UNPROVED_UNIQUENESS)" | "UNIQUE_SOLUTION" | "VALID" | "VALID (PROVED)" | "EQUIVALENT"
            | "PROVED" | "SHORTEST_PATH" | "ACYCLIC_DAG" | "THEORY_VERIFIED" | "VERIFIED" => Self::Yes,
            "UNSAT" | "REFUTED" | "INVALID" | "INVALID (FALLACY)" | "NOT_EQUIVALENT" | "NOT_DERIVED" | "NO_PATH"
            | "CYCLE_DETECTED" | "THEOREM_REFUTED" | "BUG_FOUND" => Self::No,
            "VACUOUS_EXPLOSION" | "INCONSISTENT_AXIOMS" | "VACUOUS_PRECONDITION" => Self::Contradictory,
            _ => Self::Undecided,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LogicReport {
    pub title: String,
    pub kind: String,
    pub status: Status,
    pub verdict: String,
    /// True only for a positive answer: `UNSAT` or `BUG_FOUND` are just as certain and
    /// come with `false`. Read `status` instead.
    pub is_proved: bool,
    pub solve_ms: f64,
    pub proof_sha256: String,
    pub outcome: LogicOutcome,
}

/// Anti-anchoring system prompt teaching any local or cloud LLM to formalize
/// natural-language logic, axiomatic theories, and imperative code into exact `CGRM-Logic` JSON.
/// Uses abstract placeholders (never real domain examples) to prevent small-LLM copy-paste hallucination.
pub const LLM_LOGIC_SYSTEM_PROMPT: &str = r#"You translate the USER'S EXACT problem into ONE valid JSON object for CGRM-Logic (exact Rust verifier).
CRITICAL RULES:
- NEVER copy placeholder names from this prompt. ALWAYS use the exact variable/entity/function names from the user's message.
- Output ONLY valid JSON, with no markdown fences and no explanation outside JSON.

Choose the EXACT `kind` that matches the user's task:
1. Boolean logic puzzle / Knights-and-Knaves / finding truth values (`kind: "sat"`):
   {"title":"<SHORT_TITLE>","kind":"sat","formula":"<CONJUNCTION_OF_ALL_CONSTRAINTS>"}
   Tip: For Knights/Knaves where person X says S, encode `(X <-> (S))` and join all statements with `&&`.
2. Checking if two boolean functions/refactors are identical (`kind: "equivalent"`):
   {"title":"<SHORT_TITLE>","kind":"equivalent","lhs":"<ORIGINAL_BOOL_EXPR>","rhs":"<REFACTORED_BOOL_EXPR>"}
3. Checking if premises strictly entail a single conclusion (`kind: "entails"`):
   {"title":"<SHORT_TITLE>","kind":"entails","premises":["<P1>","<P2>"],"conclusion":"<C>"}
4. Checking if a formula is always true (`kind: "tautology"`):
   {"title":"<SHORT_TITLE>","kind":"tautology","formula":"<EXPR>"}
5. Integer placement / scheduling / arithmetic constraints (`kind: "csp"`):
   {"title":"<SHORT_TITLE>","kind":"csp","csp":{"variables":[{"name":"<V1>","domain":[1,2,3]}],"all_different":[["<V1>","<V2>"]],"constraints":["<V1> < <V2>","abs(<V1> - <V2>) == 1"]}}
6. Relational rules / permissions / family / transitive facts (`kind: "deduce"`):
   {"title":"<SHORT_TITLE>","kind":"deduce","datalog":{"facts":["pred(a, b)"],"rules":["head(X, Z) :- body1(X, Y), body2(Y, Z)"],"query":"head(a, ?)"}}
7. Directed/weighted graph cycles, topological sort, shortest path (`kind: "graph"`):
   {"title":"<SHORT_TITLE>","kind":"graph","graph":{"nodes":["<N1>","<N2>"],"edges":[{"from":"<N1>","to":"<N2>","weight":1}],"directed":true,"start":"<N1>","end":"<N2>"}}
8. Axiomatic theory consistency + lemma/theorem proof chain (`kind: "theory"`):
   {"title":"<SHORT_TITLE>","kind":"theory","theory":{"axioms":[{"id":"A1","statement":"<FORMULA>"}],"lemmas":[{"id":"L1","statement":"<FORMULA>"}],"theorems":[{"id":"T1","statement":"<FORMULA>"}]}}
9. Imperative program verification with integer/bool variables, if/else, while, requires/ensures (`kind: "hoare"`):
   {"title":"<SHORT_TITLE>","kind":"hoare","hoare":{"inputs":[{"name":"<X>","min":0,"max":20}],"requires":["<PRECOND>"],"program":"<SAFE_CODE_ENDING_IN_RETURN>","ensures":["<POSTCOND_USING_result_AND_old_X>"]}}

Boolean operators, tightest first, as in code: !, == and !=, ^ (XOR), &&, ||, ->, <->. Use parentheses when in doubt.
Write each name the same way everywhere: Wet and wet is an error. Send only the fields of your `kind`.
Datalog: names in lower case (ana), variables in capitals (X, Y), ? for the unknown in the query. No negation, no 'or', no comparisons such as neq: write one rule per case.
CSP operators: ==, !=, <, <=, >, >=, +, -, *, abs(...).
Hoare statements: let v = expr; v = expr; if (c) { ... } else { ... } while (c) { ... } assert(c); return expr; (functions: abs, min, max). `/` drops the fraction, as in Rust, and // starts a comment. Inside { } write v = expr, without let, to change v. In ensures use only result, old_X and the inputs."#;

/// A field that this `kind` does not read would be left out of the answer without a word:
/// `sat` with `premises` used to answer about the formula alone.
fn check_fields(spec: &LogicSpec, kind: &str) -> Result<(), String> {
    let reads: &[&str] = match kind {
        "sat" | "tautology" => &["formula"],
        "equivalent" | "equiv" => &["lhs", "rhs"],
        "entails" | "valid" => &["premises", "conclusion"],
        "csp" => &["csp"],
        "deduce" | "datalog" => &["datalog"],
        "graph" => &["graph"],
        "theory" | "axioms" => &["theory"],
        "hoare" | "program" | "code" => &["hoare"],
        _ => return Ok(()),
    };
    let given = [
        ("formula", spec.formula.is_some()),
        ("lhs", spec.lhs.is_some()),
        ("rhs", spec.rhs.is_some()),
        ("premises", !spec.premises.is_empty()),
        ("conclusion", spec.conclusion.is_some()),
        ("csp", spec.csp.is_some()),
        ("datalog", spec.datalog.is_some()),
        ("graph", spec.graph.is_some()),
        ("theory", spec.theory.is_some()),
        ("hoare", spec.hoare.is_some()),
    ];
    match given.iter().find(|(name, there)| *there && !reads.contains(name)) {
        Some((extra, _)) => Err(format!("kind '{kind}' does not read '{extra}', only {}. Remove it or change the kind.", reads.join(" and "))),
        None => Ok(()),
    }
}

pub fn solve_logic(spec: &LogicSpec) -> Result<LogicReport, String> {
    let t0 = Instant::now();
    let kind = spec.kind.to_ascii_lowercase();
    check_fields(spec, &kind)?;

    let (verdict, is_proved, outcome) = match kind.as_str() {
        "sat" => {
            let f = spec.formula.as_deref().ok_or("Missing 'formula' for kind 'sat'.")?;
            let r = run_sat(f)?;
            (r.verdict.clone(), r.is_proved, LogicOutcome::Prop(r))
        }
        "tautology" => {
            let f = spec.formula.as_deref().ok_or("Missing 'formula' for kind 'tautology'.")?;
            let r = run_tautology(f)?;
            (r.verdict.clone(), r.is_proved, LogicOutcome::Prop(r))
        }
        "equivalent" | "equiv" => {
            let lhs = spec.lhs.as_deref().ok_or("Missing 'lhs' for kind 'equivalent'.")?;
            let rhs = spec.rhs.as_deref().ok_or("Missing 'rhs' for kind 'equivalent'.")?;
            let r = run_equivalent(lhs, rhs)?;
            (r.verdict.clone(), r.is_proved, LogicOutcome::Prop(r))
        }
        "entails" | "valid" => {
            let conc = spec.conclusion.as_deref().ok_or("Missing 'conclusion' for kind 'entails'.")?;
            let r = run_entails(&spec.premises, conc)?;
            (r.verdict.clone(), r.is_proved, LogicOutcome::Prop(r))
        }
        "csp" => {
            let c = spec.csp.as_ref().ok_or("Missing 'csp' object for kind 'csp'.")?;
            let r = solve_csp(c)?;
            (r.verdict.clone(), r.is_proved, LogicOutcome::Csp(r))
        }
        "deduce" | "datalog" => {
            let d = spec.datalog.as_ref().ok_or("Missing 'datalog' object for kind 'deduce'.")?;
            let r = run_datalog(d)?;
            (r.verdict.clone(), r.is_proved, LogicOutcome::Datalog(r))
        }
        "graph" => {
            let g = spec.graph.as_ref().ok_or("Missing 'graph' object for kind 'graph'.")?;
            let r = analyze_graph(g)?;
            (r.verdict.clone(), r.is_proved, LogicOutcome::Graph(r))
        }
        "theory" | "axioms" => {
            let t = spec.theory.as_ref().ok_or("Missing 'theory' object for kind 'theory'.")?;
            let r = verify_theory(t)?;
            (r.verdict.clone(), r.is_proved, LogicOutcome::Theory(r))
        }
        "hoare" | "program" | "code" => {
            let h = spec.hoare.as_ref().ok_or("Missing 'hoare' object for kind 'hoare'.")?;
            let r = verify_hoare(h)?;
            (r.verdict.clone(), r.is_proved, LogicOutcome::Hoare(r))
        }
        other => return Err(format!("Unknown logic kind '{other}'.")),
    };

    let solve_ms = (t0.elapsed().as_secs_f64() * 1000.0 * 1000.0).round() / 1000.0;
    let canonical = serde_json::to_string(&outcome).unwrap();
    let mut hasher = Sha256::new();
    hasher.update(canonical.as_bytes());
    let proof_sha256 = format!("{:x}", hasher.finalize());

    Ok(LogicReport {
        title: spec.title.clone(),
        kind,
        status: Status::of(&verdict),
        verdict,
        is_proved,
        solve_ms,
        proof_sha256,
        outcome,
    })
}

pub fn list_presets() -> &'static [&'static str] {
    &[
        "code_refactor_bug",
        "syllogism_fallacy",
        "schedule_csp",
        "rbac_deduce",
        "dep_cycle_graph",
        "axiomatic_theory",
        "hoare_withdraw_bug",
    ]
}

pub fn preset_spec(name: &str) -> Result<LogicSpec, String> {
    match name.to_ascii_lowercase().as_str() {
        "code_refactor_bug" => Ok(LogicSpec {
            title: "CODE AUTH REFACTOR EQUIVALENCE AUDIT".into(),
            kind: "equivalent".into(),
            formula: None,
            lhs: Some("!(is_admin && !is_banned) && (has_token || is_owner)".into()),
            rhs: Some("(!is_admin || is_banned) && has_token".into()),
            premises: vec![],
            conclusion: None,
            csp: None,
            datalog: None,
            graph: None,
            theory: None,
            hoare: None,
        }),
        "syllogism_fallacy" => Ok(LogicSpec {
            title: "DEDUCTIVE SYLLOGISM & HIDDEN FALLACY PROOF".into(),
            kind: "entails".into(),
            formula: None,
            lhs: None,
            rhs: None,
            premises: vec![
                "verified -> deploys".into(),
                "deploys -> passes_ci".into(),
                "hotfix -> passes_ci".into(),
                "passes_ci".into(),
            ],
            conclusion: Some("verified".into()),
            csp: None,
            datalog: None,
            graph: None,
            theory: None,
            hoare: None,
        }),
        "schedule_csp" => Ok(LogicSpec {
            title: "5-TASK EXACT DEPENDENCY SCHEDULE (CSP)".into(),
            kind: "csp".into(),
            formula: None,
            lhs: None,
            rhs: None,
            premises: vec![],
            conclusion: None,
            csp: Some(CspSpec {
                variables: ["Physics", "Math", "Rust", "Audio", "CAD"]
                    .iter()
                    .map(|&n| CspVarSpec { name: n.into(), domain: vec![1, 2, 3, 4, 5] })
                    .collect(),
                all_different: vec![vec![
                    "Physics".into(),
                    "Math".into(),
                    "Rust".into(),
                    "Audio".into(),
                    "CAD".into(),
                ]],
                constraints: vec![
                    "Math == 1".into(),
                    "Math < Physics".into(),
                    "Physics + 1 == Audio".into(),
                    "Rust > Audio".into(),
                    "CAD == 2".into(),
                ],
                max_solutions: 10,
            }),
            datalog: None,
            graph: None,
            theory: None,
            hoare: None,
        }),
        "rbac_deduce" => Ok(LogicSpec {
            title: "RBAC TRANSITIVE PERMISSION PROOF (DATALOG)".into(),
            kind: "deduce".into(),
            formula: None,
            lhs: None,
            rhs: None,
            premises: vec![],
            conclusion: None,
            csp: None,
            datalog: Some(DatalogSpec {
                facts: vec![
                    "member(alice, research_lead)".into(),
                    "inherits(research_lead, ml_engineer)".into(),
                    "inherits(ml_engineer, gpu_runner)".into(),
                    "perm(gpu_runner, launch_a100)".into(),
                ],
                rules: vec![
                    "has_role(U, R) :- member(U, R)".into(),
                    "has_role(U, R2) :- has_role(U, R1), inherits(R1, R2)".into(),
                    "can(U, P) :- has_role(U, R), perm(R, P)".into(),
                ],
                query: "can(alice, ?)".into(),
            }),
            graph: None,
            theory: None,
            hoare: None,
        }),
        "dep_cycle_graph" => Ok(LogicSpec {
            title: "MODULE DEPENDENCY DEADLOCK DETECTOR (GRAPH)".into(),
            kind: "graph".into(),
            formula: None,
            lhs: None,
            rhs: None,
            premises: vec![],
            conclusion: None,
            csp: None,
            datalog: None,
            graph: Some(GraphSpec {
                nodes: vec!["Core".into(), "Auth".into(), "Canvas".into(), "Audio".into(), "LabUI".into()],
                edges: vec![
                    EdgeSpec { from: "LabUI".into(), to: "Canvas".into(), weight: 2.0 },
                    EdgeSpec { from: "LabUI".into(), to: "Audio".into(), weight: 3.0 },
                    EdgeSpec { from: "Canvas".into(), to: "Auth".into(), weight: 1.0 },
                    EdgeSpec { from: "Auth".into(), to: "Core".into(), weight: 1.0 },
                    EdgeSpec { from: "Core".into(), to: "Canvas".into(), weight: 4.0 },
                ],
                directed: true,
                start: None,
                end: None,
            }),
            theory: None,
            hoare: None,
        }),
        "axiomatic_theory" => Ok(LogicSpec {
            title: "AXIOMATIC CONSISTENCY & LEMMA-THEOREM CHAIN".into(),
            kind: "theory".into(),
            formula: None,
            lhs: None,
            rhs: None,
            premises: vec![],
            conclusion: None,
            csp: None,
            datalog: None,
            graph: None,
            theory: Some(TheorySpec {
                axioms: vec![
                    NamedStatement { id: "A1".into(), statement: "sealed -> deterministic".into() },
                    NamedStatement { id: "A2".into(), statement: "deterministic -> reproducible".into() },
                    NamedStatement { id: "A3".into(), statement: "reproducible && audited -> certifiable".into() },
                    NamedStatement { id: "A4".into(), statement: "sealed -> audited".into() },
                ],
                lemmas: vec![
                    NamedStatement { id: "L1".into(), statement: "sealed -> reproducible".into() },
                ],
                theorems: vec![
                    NamedStatement { id: "T1".into(), statement: "sealed -> certifiable".into() },
                    NamedStatement { id: "T2".into(), statement: "!certifiable -> !sealed".into() },
                ],
            }),
            hoare: None,
        }),
        "hoare_withdraw_bug" => Ok(LogicSpec {
            title: "HOARE IMPERATIVE CONTRACT AUDIT (OVERDRAFT BUG)".into(),
            kind: "hoare".into(),
            formula: None,
            lhs: None,
            rhs: None,
            premises: vec![],
            conclusion: None,
            csp: None,
            datalog: None,
            graph: None,
            theory: None,
            hoare: Some(HoareSpec {
                inputs: vec![
                    HoareVarSpec { name: "balance".into(), values: None, min: Some(0), max: Some(30) },
                    HoareVarSpec { name: "amount".into(), values: None, min: Some(1), max: Some(30) },
                    HoareVarSpec { name: "fee".into(), values: None, min: Some(0), max: Some(5) },
                ],
                requires: vec!["amount > 0 && amount <= balance".into()],
                program: "let new_bal = balance - amount - fee; return new_bal;".into(),
                ensures: vec!["result >= 0".into(), "result == old_balance - old_amount - old_fee".into()],
                max_loop_iters: 64,
                max_states: 100_000,
            }),
        }),
        other => Err(format!("Unknown preset '{other}'. Available: {}", list_presets().join(", "))),
    }
}
