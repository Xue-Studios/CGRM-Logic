//! Exact Finite-Domain Constraint Satisfaction Problem (CSP) Solver.
//!
//! Solves scheduling, allocation, graph coloring, Zebra/Einstein puzzles, and
//! integer code-invariant checks with MRV backtracking and zero `eval()`.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CspVarSpec {
    pub name: String,
    pub domain: Vec<i64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CspSpec {
    pub variables: Vec<CspVarSpec>,
    #[serde(default)]
    pub all_different: Vec<Vec<String>>,
    /// Safe relational expressions, e.g. `"A < B"`, `"A + B == 7"`, `"abs(C - D) == 1"`, `"E != 3"`
    #[serde(default)]
    pub constraints: Vec<String>,
    #[serde(default = "def_max_sol")]
    pub max_solutions: usize,
}

fn def_max_sol() -> usize { 16 }

#[derive(Debug, Clone)]
enum ArithExpr {
    Num(i64),
    Var(usize),
    Neg(Box<ArithExpr>),
    Abs(Box<ArithExpr>),
    Add(Box<ArithExpr>, Box<ArithExpr>),
    Sub(Box<ArithExpr>, Box<ArithExpr>),
    Mul(Box<ArithExpr>, Box<ArithExpr>),
}

#[derive(Debug, Clone, Copy)]
enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Debug, Clone)]
struct CompiledConstraint {
    lhs: ArithExpr,
    op: CmpOp,
    rhs: ArithExpr,
    vars_used: Vec<usize>,
}

fn split_cmp(raw: &str) -> Result<(&str, CmpOp, &str), String> {
    for (pat, op) in [
        ("==", CmpOp::Eq),
        ("!=", CmpOp::Ne),
        ("<=", CmpOp::Le),
        (">=", CmpOp::Ge),
        ("<", CmpOp::Lt),
        (">", CmpOp::Gt),
        ("=", CmpOp::Eq),
    ] {
        if let Some((a, b)) = raw.split_once(pat) {
            return Ok((a.trim(), op, b.trim()));
        }
    }
    Err(format!("Constraint '{raw}' missing comparison operator (==, !=, <, <=, >, >=)."))
}

fn parse_arith(src: &str, vmap: &BTreeMap<String, usize>, used: &mut BTreeSet<usize>) -> Result<ArithExpr, String> {
    let toks = lex_arith(src)?;
    let mut pos = 0usize;
    let e = parse_add(&toks, &mut pos, vmap, used)?;
    if pos < toks.len() {
        return Err(format!("Unexpected token '{}' in '{src}'.", toks[pos]));
    }
    Ok(e)
}

fn lex_arith(src: &str) -> Result<Vec<String>, String> {
    let bytes = src.as_bytes();
    let mut i = 0;
    let mut out = Vec::new();
    while i < bytes.len() {
        let c = bytes[i] as char;
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if c.is_ascii_digit() {
            let s = i;
            while i < bytes.len() && (bytes[i] as char).is_ascii_digit() {
                i += 1;
            }
            out.push(src[s..i].to_string());
        } else if c.is_ascii_alphabetic() || c == '_' {
            let s = i;
            while i < bytes.len() && ((bytes[i] as char).is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            out.push(src[s..i].to_string());
        } else if "+-*()".contains(c) {
            out.push(c.to_string());
            i += 1;
        } else {
            return Err(format!("Unsupported char '{c}' in CSP constraint '{src}'."));
        }
    }
    Ok(out)
}

fn parse_add(toks: &[String], pos: &mut usize, vmap: &BTreeMap<String, usize>, used: &mut BTreeSet<usize>) -> Result<ArithExpr, String> {
    let mut node = parse_mul(toks, pos, vmap, used)?;
    while let Some(t) = toks.get(*pos) {
        if t == "+" {
            *pos += 1;
            let r = parse_mul(toks, pos, vmap, used)?;
            node = ArithExpr::Add(Box::new(node), Box::new(r));
        } else if t == "-" {
            *pos += 1;
            let r = parse_mul(toks, pos, vmap, used)?;
            node = ArithExpr::Sub(Box::new(node), Box::new(r));
        } else {
            break;
        }
    }
    Ok(node)
}

fn parse_mul(toks: &[String], pos: &mut usize, vmap: &BTreeMap<String, usize>, used: &mut BTreeSet<usize>) -> Result<ArithExpr, String> {
    let mut node = parse_atom(toks, pos, vmap, used)?;
    while let Some(t) = toks.get(*pos) {
        if t == "*" {
            *pos += 1;
            let r = parse_atom(toks, pos, vmap, used)?;
            node = ArithExpr::Mul(Box::new(node), Box::new(r));
        } else {
            break;
        }
    }
    Ok(node)
}

fn parse_atom(toks: &[String], pos: &mut usize, vmap: &BTreeMap<String, usize>, used: &mut BTreeSet<usize>) -> Result<ArithExpr, String> {
    let t = toks.get(*pos).ok_or_else(|| "Unexpected end of CSP expression.".to_string())?.clone();
    *pos += 1;
    if t == "-" {
        return Ok(ArithExpr::Neg(Box::new(parse_atom(toks, pos, vmap, used)?)));
    }
    if t == "(" {
        let e = parse_add(toks, pos, vmap, used)?;
        if toks.get(*pos).map(|s| s.as_str()) != Some(")") {
            return Err("Missing closing ')' in CSP constraint.".into());
        }
        *pos += 1;
        return Ok(e);
    }
    if t.eq_ignore_ascii_case("abs") && toks.get(*pos).map(|s| s.as_str()) == Some("(") {
        *pos += 1;
        let e = parse_add(toks, pos, vmap, used)?;
        if toks.get(*pos).map(|s| s.as_str()) != Some(")") {
            return Err("Missing closing ')' in abs(...).".into());
        }
        *pos += 1;
        return Ok(ArithExpr::Abs(Box::new(e)));
    }
    if let Ok(n) = t.parse::<i64>() {
        return Ok(ArithExpr::Num(n));
    }
    if let Some(&vid) = vmap.get(&t) {
        used.insert(vid);
        return Ok(ArithExpr::Var(vid));
    }
    Err(format!("Unknown CSP variable '{t}'."))
}

fn eval_arith(e: &ArithExpr, assign: &[Option<i64>]) -> i64 {
    match e {
        ArithExpr::Num(n) => *n,
        ArithExpr::Var(id) => assign[*id].unwrap(),
        ArithExpr::Neg(a) => -eval_arith(a, assign),
        ArithExpr::Abs(a) => eval_arith(a, assign).abs(),
        ArithExpr::Add(a, b) => eval_arith(a, assign).saturating_add(eval_arith(b, assign)),
        ArithExpr::Sub(a, b) => eval_arith(a, assign).saturating_sub(eval_arith(b, assign)),
        ArithExpr::Mul(a, b) => eval_arith(a, assign).saturating_mul(eval_arith(b, assign)),
    }
}

fn check_constraint(c: &CompiledConstraint, assign: &[Option<i64>]) -> bool {
    if !c.vars_used.iter().all(|&id| assign[id].is_some()) {
        return true; // not yet fully assigned
    }
    let l = eval_arith(&c.lhs, assign);
    let r = eval_arith(&c.rhs, assign);
    match c.op {
        CmpOp::Eq => l == r,
        CmpOp::Ne => l != r,
        CmpOp::Lt => l < r,
        CmpOp::Le => l <= r,
        CmpOp::Gt => l > r,
        CmpOp::Ge => l >= r,
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CspResult {
    pub verdict: String, // "UNIQUE_SOLUTION" | "SAT" | "UNSAT"
    pub is_proved: bool,
    pub solutions_found: usize,
    pub search_nodes: usize,
    pub summary: String,
    pub first_solution: Option<BTreeMap<String, i64>>,
    pub all_solutions_preview: Vec<BTreeMap<String, i64>>,
    pub verified_constraints: Vec<String>,
}

pub fn solve_csp(spec: &CspSpec) -> Result<CspResult, String> {
    if spec.variables.is_empty() || spec.variables.len() > 24 {
        return Err("CSP supports 1..24 variables.".into());
    }
    let mut vmap = BTreeMap::new();
    let mut domains: Vec<Vec<i64>> = Vec::new();
    for (idx, v) in spec.variables.iter().enumerate() {
        if v.domain.is_empty() || v.domain.len() > 64 {
            return Err(format!("Variable '{}' domain must have 1..64 integer values.", v.name));
        }
        vmap.insert(v.name.clone(), idx);
        domains.push(v.domain.clone());
    }

    let mut compiled = Vec::new();
    for raw in &spec.constraints {
        let (l_s, op, r_s) = split_cmp(raw)?;
        let mut used = BTreeSet::new();
        let lhs = parse_arith(l_s, &vmap, &mut used)?;
        let rhs = parse_arith(r_s, &vmap, &mut used)?;
        compiled.push(CompiledConstraint {
            lhs,
            op,
            rhs,
            vars_used: used.into_iter().collect(),
        });
    }

    // Expand all_different groups into pairwise inequality constraints
    for group in &spec.all_different {
        let ids: Vec<usize> = group
            .iter()
            .map(|name| vmap.get(name).copied().ok_or_else(|| format!("Unknown var '{name}' in all_different.")))
            .collect::<Result<_, _>>()?;
        for i in 0..ids.len() {
            for j in (i + 1)..ids.len() {
                compiled.push(CompiledConstraint {
                    lhs: ArithExpr::Var(ids[i]),
                    op: CmpOp::Ne,
                    rhs: ArithExpr::Var(ids[j]),
                    vars_used: vec![ids[i], ids[j]],
                });
            }
        }
    }

    let max_sols = spec.max_solutions.clamp(1, 64);
    let mut assign = vec![None; spec.variables.len()];
    let mut solutions: Vec<BTreeMap<String, i64>> = Vec::new();
    let mut nodes = 0usize;
    let mut timed_out = false;
    const MAX_CSP_NODES: usize = 300_000;

    fn backtrack(
        spec: &CspSpec,
        domains: &[Vec<i64>],
        constraints: &[CompiledConstraint],
        assign: &mut [Option<i64>],
        solutions: &mut Vec<BTreeMap<String, i64>>,
        max_sols: usize,
        nodes: &mut usize,
        timed_out: &mut bool,
    ) {
        if solutions.len() >= max_sols {
            return;
        }
        if *nodes >= MAX_CSP_NODES {
            *timed_out = true;
            return;
        }
        *nodes += 1;

        // MRV: pick unassigned variable with fewest currently consistent values
        let mut best_var = None;
        let mut best_vals: Vec<i64> = Vec::new();
        for v in 0..assign.len() {
            if assign[v].is_some() {
                continue;
            }
            let mut valid = Vec::new();
            for &val in &domains[v] {
                assign[v] = Some(val);
                if constraints.iter().all(|c| check_constraint(c, assign)) {
                    valid.push(val);
                }
            }
            assign[v] = None;
            if valid.is_empty() {
                return; // dead end
            }
            if best_var.is_none() || valid.len() < best_vals.len() {
                best_var = Some(v);
                best_vals = valid;
                if best_vals.len() == 1 {
                    break;
                }
            }
        }

        let Some(v) = best_var else {
            let mut sol = BTreeMap::new();
            for (i, vs) in spec.variables.iter().enumerate() {
                sol.insert(vs.name.clone(), assign[i].unwrap());
            }
            solutions.push(sol);
            return;
        };

        for val in best_vals {
            assign[v] = Some(val);
            backtrack(spec, domains, constraints, assign, solutions, max_sols, nodes, timed_out);
            if solutions.len() >= max_sols || *timed_out {
                break;
            }
        }
        assign[v] = None;
    }

    backtrack(spec, &domains, &compiled, &mut assign, &mut solutions, max_sols, &mut nodes, &mut timed_out);

    let (verdict, is_proved, summary) = if solutions.is_empty() && timed_out {
        (
            "UNKNOWN (TIMEOUT)",
            false,
            format!("CSP search hit {MAX_CSP_NODES} node budget without finding a solution (result UNKNOWN, NOT proved UNSAT)."),
        )
    } else if solutions.len() == 1 && timed_out {
        (
            "SAT (UNPROVED_UNIQUENESS)",
            true,
            format!("Found 1 valid solution, but hit {MAX_CSP_NODES} node budget before proving uniqueness."),
        )
    } else {
        match solutions.len() {
            0 => ("UNSAT", false, "No assignment satisfies all constraints (PROVED IMPOSSIBLE / UNSAT).".into()),
            1 => ("UNIQUE_SOLUTION", true, format!("Exact UNIQUE solution proved in {nodes} search nodes.")),
            n => ("SAT", true, format!("Found {n} valid solutions (capped at {max_sols}) in {nodes} search nodes.")),
        }
    };

    Ok(CspResult {
        verdict: verdict.into(),
        is_proved,
        solutions_found: solutions.len(),
        search_nodes: nodes,
        summary,
        first_solution: solutions.first().cloned(),
        all_solutions_preview: solutions.into_iter().take(5).collect(),
        verified_constraints: spec.constraints.clone(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_unique_csp_scheduling_solution() {
        let dom = vec![1, 2, 3, 4, 5];
        let spec = CspSpec {
            variables: ["A", "B", "C", "D", "E"]
                .iter()
                .map(|&n| CspVarSpec { name: n.into(), domain: dom.clone() })
                .collect(),
            all_different: vec![vec!["A".into(), "B".into(), "C".into(), "D".into(), "E".into()]],
            constraints: vec![
                "A < B".into(),
                "B + 1 == C".into(),
                "D == 1".into(),
                "E > C".into(),
                "A == 2".into(),
            ],
            max_solutions: 10,
        };
        let res = solve_csp(&spec).unwrap();
        assert_eq!(res.verdict, "UNIQUE_SOLUTION");
        let s = res.first_solution.unwrap();
        assert_eq!((s["D"], s["A"], s["B"], s["C"], s["E"]), (1, 2, 3, 4, 5));
    }
}
