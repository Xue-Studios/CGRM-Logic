//! CGRM-Logic: Deterministic exact formal logic, DPLL SAT/equivalence verifier,
//! finite-domain CSP solver, Datalog deductive engine, graph analyzer, and visual proof renderer.

pub mod csp;
pub mod datalog;
pub mod graph;
pub mod prop;
pub mod viz;

use std::time::Instant;

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::csp::{solve_csp, CspResult, CspSpec, CspVarSpec};
use crate::datalog::{run_datalog, DatalogResult, DatalogSpec};
use crate::graph::{analyze_graph, EdgeSpec, GraphResult, GraphSpec};
use crate::prop::{run_entails, run_equivalent, run_sat, run_tautology, PropResult};
pub use crate::viz::render_proof_sheet_png;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LogicSpec {
    #[serde(default = "def_title")]
    pub title: String,
    /// "sat" | "tautology" | "equivalent" | "entails" | "csp" | "deduce" | "graph"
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
}

fn def_title() -> String { "CGRM-Logic Verification".into() }

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "engine", content = "data")]
pub enum LogicOutcome {
    Prop(PropResult),
    Csp(CspResult),
    Datalog(DatalogResult),
    Graph(GraphResult),
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LogicReport {
    pub title: String,
    pub kind: String,
    pub verdict: String,
    pub is_proved: bool,
    pub solve_ms: f64,
    pub proof_sha256: String,
    pub outcome: LogicOutcome,
}

/// Compact system prompt (<450 tokens) teaching any local or cloud LLM to emit
/// valid deterministic `CGRM-Logic` JSON verification queries.
pub const LLM_LOGIC_SYSTEM_PROMPT: &str = r#"You are a formal logic & program verification assistant paired with CGRM-Logic (exact Rust SAT/CSP/Datalog/Graph verifier).
Output ONLY a valid JSON object matching ONE of these exact schemas (no prose outside JSON):

1. Code / Boolean Equivalence (`kind: "equivalent"`):
{"title":"Auth Refactor Check","kind":"equivalent","lhs":"!(a && !b) && (c || d)","rhs":"(!a || b) && c"}

2. Formal Argument / Syllogism Validity (`kind: "entails"`):
{"title":"Syllogism Check","kind":"entails","premises":["A -> B","B -> C","C"],"conclusion":"A"}

3. SAT or Tautology (`kind: "sat"` or `"tautology"`):
{"title":"Formula Check","kind":"tautology","formula":"((A -> B) && !B) -> !A"}

4. Finite-Domain Constraint Satisfaction (`kind: "csp"`):
{"title":"Schedule CSP","kind":"csp","csp":{"variables":[{"name":"A","domain":[1,2,3,4,5]},{"name":"B","domain":[1,2,3,4,5]}],"all_different":[["A","B"]],"constraints":["A < B","A + B == 5"]}}

5. Deductive Rules (`kind: "deduce"`):
{"title":"RBAC Proof","kind":"deduce","datalog":{"facts":["member(alice, dev)"],"rules":["can(U, deploy) :- member(U, dev)"],"query":"can(alice, ?)"}}

6. Graph / Dependencies (`kind: "graph"`):
{"title":"Dep Check","kind":"graph","graph":{"nodes":["A","B","C"],"edges":[{"from":"A","to":"B","weight":2}],"directed":true,"start":"A","end":"C"}}

Propositional operators: !, &&, ||, ^, ->, <-> (or not, and, or, xor, implies, iff).
CSP constraints: ==, !=, <, <=, >, >=, +, -, *, abs(...). Always include EVERY variable in `csp.variables`."#;

pub fn solve_logic(spec: &LogicSpec) -> Result<LogicReport, String> {
    let t0 = Instant::now();
    let kind = spec.kind.to_ascii_lowercase();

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
        verdict,
        is_proved,
        solve_ms,
        proof_sha256,
        outcome,
    })
}

pub fn list_presets() -> &'static [&'static str] {
    &["code_refactor_bug", "syllogism_fallacy", "schedule_csp", "rbac_deduce", "dep_cycle_graph"]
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
        }),
        other => Err(format!("Unknown preset '{other}'. Available: {}", list_presets().join(", "))),
    }
}
