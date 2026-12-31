//! Exact Finite-Domain Constraint Satisfaction Problem (CSP) Solver.
//!
//! Solves scheduling, allocation, graph coloring, Zebra/Einstein puzzles, and
//! integer code-invariant checks with MRV backtracking and zero `eval()`.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CspVarSpec {
    pub name: String,
    pub domain: Vec<i64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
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

/// Tokens allowed on one side of a constraint. It also bounds the recursion of
/// the parser and the evaluator, which would otherwise overflow the stack.
const MAX_CONSTRAINT_TOKENS: usize = 512;

fn parse_arith(src: &str, vmap: &BTreeMap<String, usize>, used: &mut BTreeSet<usize>) -> Result<ArithExpr, String> {
    let toks = lex_arith(src)?;
    if toks.len() > MAX_CONSTRAINT_TOKENS {
        return Err(format!("A CSP constraint is too long (over {MAX_CONSTRAINT_TOKENS} symbols on one side). Split it."));
    }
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
            let c = src[i..].chars().next().unwrap_or('?');
            return Err(format!("Unsupported character '{c}' in CSP constraint '{src}'. Names use a-z, A-Z, 0-9 and _; operators are + - * and abs(...)."));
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
    if t.starts_with(|c: char| c.is_ascii_digit()) {
        return t
            .parse::<i64>()
            .map(ArithExpr::Num)
            .map_err(|_| format!("Number '{t}' is too large for a CSP constraint."));
    }
    if let Some(&vid) = vmap.get(&t) {
        used.insert(vid);
        return Ok(ArithExpr::Var(vid));
    }
    Err(format!("Unknown CSP variable '{t}'."))
}

/// Exact value, or `None` when it does not fit in 128 bits. Rounding to the largest
/// integer instead would make two different huge numbers compare as equal.
fn eval_arith(e: &ArithExpr, assign: &[Option<i64>]) -> Option<i128> {
    Some(match e {
        ArithExpr::Num(n) => i128::from(*n),
        ArithExpr::Var(id) => i128::from(assign[*id]?),
        ArithExpr::Neg(a) => eval_arith(a, assign)?.checked_neg()?,
        ArithExpr::Abs(a) => eval_arith(a, assign)?.checked_abs()?,
        ArithExpr::Add(a, b) => eval_arith(a, assign)?.checked_add(eval_arith(b, assign)?)?,
        ArithExpr::Sub(a, b) => eval_arith(a, assign)?.checked_sub(eval_arith(b, assign)?)?,
        ArithExpr::Mul(a, b) => eval_arith(a, assign)?.checked_mul(eval_arith(b, assign)?)?,
    })
}

/// `None` when the constraint overflows, `Some(true)` while a variable is still free.
fn check_constraint(c: &CompiledConstraint, assign: &[Option<i64>]) -> Option<bool> {
    if !c.vars_used.iter().all(|&id| assign[id].is_some()) {
        return Some(true); // not yet fully assigned
    }
    let l = eval_arith(&c.lhs, assign)?;
    let r = eval_arith(&c.rhs, assign)?;
    Some(match c.op {
        CmpOp::Eq => l == r,
        CmpOp::Ne => l != r,
        CmpOp::Lt => l < r,
        CmpOp::Le => l <= r,
        CmpOp::Gt => l > r,
        CmpOp::Ge => l >= r,
    })
}

/// Search state. The limits count work, not seconds, so the same request always
/// gets the same answer on every machine.
struct Search<'a> {
    spec: &'a CspSpec,
    domains: &'a [Vec<i64>],
    constraints: &'a [CompiledConstraint],
    assign: Vec<Option<i64>>,
    solutions: Vec<BTreeMap<String, i64>>,
    wanted: usize,
    nodes: usize,
    checks: usize,
    timed_out: bool,
    overflow: bool,
}

const MAX_CSP_NODES: usize = 300_000;
const MAX_CSP_CHECKS: usize = 60_000_000;

impl Search<'_> {
    fn stop(&self) -> bool {
        self.solutions.len() >= self.wanted || self.timed_out || self.overflow
    }

    fn consistent(&mut self) -> bool {
        for c in self.constraints {
            self.checks += 1;
            match check_constraint(c, &self.assign) {
                Some(true) => {}
                Some(false) => return false,
                None => {
                    self.overflow = true;
                    return false;
                }
            }
        }
        true
    }

    fn backtrack(&mut self) {
        if self.stop() {
            return;
        }
        if self.nodes >= MAX_CSP_NODES || self.checks >= MAX_CSP_CHECKS {
            self.timed_out = true;
            return;
        }
        self.nodes += 1;

        // MRV: pick unassigned variable with fewest currently consistent values
        let domains = self.domains;
        let mut best: Option<(usize, Vec<i64>)> = None;
        for (v, domain) in domains.iter().enumerate() {
            if self.assign[v].is_some() {
                continue;
            }
            let mut valid = Vec::new();
            for &val in domain {
                self.assign[v] = Some(val);
                if self.consistent() {
                    valid.push(val);
                }
            }
            self.assign[v] = None;
            if self.overflow || valid.is_empty() {
                return; // dead end
            }
            if best.as_ref().is_none_or(|(_, vals)| valid.len() < vals.len()) {
                let single = valid.len() == 1;
                best = Some((v, valid));
                if single {
                    break;
                }
            }
        }

        let Some((v, vals)) = best else {
            let names = self.spec.variables.iter().map(|vs| vs.name.clone());
            let sol = names.zip(self.assign.iter().map(|a| a.unwrap_or_default())).collect();
            self.solutions.push(sol);
            return;
        };

        for val in vals {
            self.assign[v] = Some(val);
            self.backtrack();
            if self.stop() {
                break;
            }
        }
        self.assign[v] = None;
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
        // `1 < 2` between variables called "1" and "2" would compare the numbers.
        if !v.name.starts_with(|c: char| c.is_alphabetic() || c == '_') {
            return Err(format!("Variable '{}' must start with a letter, for example 'v{}'.", v.name, v.name.trim()));
        }
        if vmap.insert(v.name.clone(), idx).is_some() {
            return Err(format!("Variable '{}' appears twice. Give each variable once.", v.name));
        }
        // A repeated value would count the same solution more than once.
        let mut seen = BTreeSet::new();
        domains.push(v.domain.iter().copied().filter(|x| seen.insert(*x)).collect());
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
        if let Some(name) = group.iter().enumerate().find_map(|(i, n)| group[..i].contains(n).then_some(n)) {
            return Err(format!("'{name}' appears twice in one all_different group, and it can't differ from itself."));
        }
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
    // Two solutions are needed to know that one of them is not the only one.
    let mut search = Search {
        spec,
        domains: &domains,
        constraints: &compiled,
        assign: vec![None; spec.variables.len()],
        solutions: Vec::new(),
        wanted: max_sols.max(2),
        nodes: 0,
        checks: 0,
        timed_out: false,
        overflow: false,
    };
    search.backtrack();
    if search.overflow {
        return Err("A CSP constraint gives a number that is too large to compute exactly. Use smaller values.".into());
    }
    let Search { mut solutions, nodes, timed_out, .. } = search;

    let (verdict, is_proved, summary) = if solutions.is_empty() && timed_out {
        (
            "UNKNOWN (TIMEOUT)",
            false,
            "CSP search reached its work limit without finding a solution (result UNKNOWN, NOT proved UNSAT).".into(),
        )
    } else if solutions.len() == 1 && timed_out {
        (
            "SAT (UNPROVED_UNIQUENESS)",
            true,
            "Found 1 valid solution, but the search reached its work limit before proving uniqueness.".into(),
        )
    } else {
        match solutions.len() {
            0 => ("UNSAT", false, "No assignment satisfies all constraints (PROVED IMPOSSIBLE / UNSAT).".into()),
            1 => ("UNIQUE_SOLUTION", true, format!("Exact UNIQUE solution proved in {nodes} search nodes.")),
            n if n < max_sols && !timed_out => ("SAT", true, format!("There are exactly {n} valid solutions ({nodes} search nodes).")),
            n => ("SAT", true, format!("Found {} valid solutions in {nodes} search nodes, and there may be more. The solution is NOT unique.", n.min(max_sols))),
        }
    };

    solutions.truncate(max_sols);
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
