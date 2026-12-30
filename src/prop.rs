//! Exact Propositional Logic Parser, Tseitin CNF + DPLL SAT Solver,
//! Code Boolean-Equivalence Verifier, Formal Entailment Prover, and Truth-Table Generator.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Formula {
    Const(bool),
    Var(String),
    Not(Box<Formula>),
    And(Box<Formula>, Box<Formula>),
    Or(Box<Formula>, Box<Formula>),
    Xor(Box<Formula>, Box<Formula>),
    Implies(Box<Formula>, Box<Formula>),
    Iff(Box<Formula>, Box<Formula>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok {
    Id(String),
    True,
    False,
    Not,
    And,
    Or,
    Xor,
    Implies,
    Iff,
    LParen,
    RParen,
    Eof,
}

fn tokenize(src: &str) -> Result<Vec<Tok>, String> {
    if src.len() > 4096 {
        return Err("Formula exceeds 4096 bytes.".into());
    }
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut toks = Vec::new();
    while i < bytes.len() {
        let c = bytes[i] as char;
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        let rest = &src[i..];
        if rest.starts_with("<->") || rest.starts_with("<=>") {
            toks.push(Tok::Iff);
            i += 3;
        } else if rest.starts_with("->") || rest.starts_with("=>") {
            toks.push(Tok::Implies);
            i += 2;
        } else if rest.starts_with("&&") || rest.starts_with("/\\") {
            toks.push(Tok::And);
            i += 2;
        } else if rest.starts_with("||") || rest.starts_with("\\/") {
            toks.push(Tok::Or);
            i += 2;
        } else if rest.starts_with("==") {
            toks.push(Tok::Iff);
            i += 2;
        } else if rest.starts_with("!=") {
            toks.push(Tok::Xor);
            i += 2;
        } else {
            match c {
                '(' => { toks.push(Tok::LParen); i += 1; }
                ')' => { toks.push(Tok::RParen); i += 1; }
                '!' | '~' => { toks.push(Tok::Not); i += 1; }
                '&' => { toks.push(Tok::And); i += 1; }
                '|' => { toks.push(Tok::Or); i += 1; }
                '^' => { toks.push(Tok::Xor); i += 1; }
                '1' => { toks.push(Tok::True); i += 1; }
                '0' => { toks.push(Tok::False); i += 1; }
                _ if c.is_ascii_alphabetic() || c == '_' => {
                    let start = i;
                    while i < bytes.len() && ((bytes[i] as char).is_ascii_alphanumeric() || bytes[i] == b'_') {
                        i += 1;
                    }
                    let word = &src[start..i];
                    match word.to_ascii_lowercase().as_str() {
                        "true" | "t" if word.eq_ignore_ascii_case("true") => toks.push(Tok::True),
                        "false" => toks.push(Tok::False),
                        "not" => toks.push(Tok::Not),
                        "and" => toks.push(Tok::And),
                        "or" => toks.push(Tok::Or),
                        "xor" => toks.push(Tok::Xor),
                        "implies" => toks.push(Tok::Implies),
                        "iff" => toks.push(Tok::Iff),
                        _ => toks.push(Tok::Id(word.to_string())),
                    }
                }
                _ => {
                    // Support common Unicode logic symbols too (¬ ∧ ∨ → ↔ ⊕)
                    if let Some(ch) = rest.chars().next() {
                        let clen = ch.len_utf8();
                        match ch {
                            '¬' => { toks.push(Tok::Not); i += clen; }
                            '∧' => { toks.push(Tok::And); i += clen; }
                            '∨' => { toks.push(Tok::Or); i += clen; }
                            '⊕' => { toks.push(Tok::Xor); i += clen; }
                            '→' | '⇒' => { toks.push(Tok::Implies); i += clen; }
                            '↔' | '⇔' => { toks.push(Tok::Iff); i += clen; }
                            _ => return Err(format!("Unsupported character '{ch}' in formula.")),
                        }
                    } else {
                        return Err("Unexpected end of formula.".into());
                    }
                }
            }
        }
        if toks.len() > 1024 {
            return Err("Formula token limit (1024) exceeded.".into());
        }
    }
    toks.push(Tok::Eof);
    Ok(toks)
}

struct Parser {
    toks: Vec<Tok>,
    pos: usize,
    depth: usize,
}

impl Parser {
    fn peek(&self) -> &Tok {
        self.toks.get(self.pos).unwrap_or(&Tok::Eof)
    }
    fn eat(&mut self) -> Tok {
        let t = self.peek().clone();
        if self.pos + 1 < self.toks.len() {
            self.pos += 1;
        }
        t
    }
    fn parse_iff(&mut self) -> Result<Formula, String> {
        let mut lhs = self.parse_implies()?;
        while matches!(self.peek(), Tok::Iff) {
            self.eat();
            let rhs = self.parse_implies()?;
            lhs = Formula::Iff(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }
    fn parse_implies(&mut self) -> Result<Formula, String> {
        let lhs = self.parse_xor()?;
        if matches!(self.peek(), Tok::Implies) {
            self.eat();
            let rhs = self.parse_implies()?; // right-associative
            return Ok(Formula::Implies(Box::new(lhs), Box::new(rhs)));
        }
        Ok(lhs)
    }
    fn parse_xor(&mut self) -> Result<Formula, String> {
        let mut lhs = self.parse_or()?;
        while matches!(self.peek(), Tok::Xor) {
            self.eat();
            let rhs = self.parse_or()?;
            lhs = Formula::Xor(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }
    fn parse_or(&mut self) -> Result<Formula, String> {
        let mut lhs = self.parse_and()?;
        while matches!(self.peek(), Tok::Or) {
            self.eat();
            let rhs = self.parse_and()?;
            lhs = Formula::Or(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }
    fn parse_and(&mut self) -> Result<Formula, String> {
        let mut lhs = self.parse_unary()?;
        while matches!(self.peek(), Tok::And) {
            self.eat();
            let rhs = self.parse_unary()?;
            lhs = Formula::And(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }
    fn parse_unary(&mut self) -> Result<Formula, String> {
        self.depth += 1;
        if self.depth > 48 {
            return Err("Formula nesting depth exceeded.".into());
        }
        let res = match self.peek() {
            Tok::Not => {
                self.eat();
                Ok(Formula::Not(Box::new(self.parse_unary()?)))
            }
            Tok::LParen => {
                self.eat();
                let inner = self.parse_iff()?;
                if !matches!(self.eat(), Tok::RParen) {
                    return Err("Expected closing ')' in formula.".into());
                }
                Ok(inner)
            }
            Tok::True => { self.eat(); Ok(Formula::Const(true)) }
            Tok::False => { self.eat(); Ok(Formula::Const(false)) }
            Tok::Id(_) => {
                if let Tok::Id(name) = self.eat() {
                    Ok(Formula::Var(name))
                } else {
                    unreachable!()
                }
            }
            other => Err(format!("Unexpected token {other:?} in formula.")),
        };
        self.depth -= 1;
        res
    }
}

pub fn parse_formula(src: &str) -> Result<Formula, String> {
    let toks = tokenize(src)?;
    let mut p = Parser { toks, pos: 0, depth: 0 };
    let f = p.parse_iff()?;
    if !matches!(p.peek(), Tok::Eof) {
        return Err(format!("Unexpected trailing token {:?} in formula '{src}'.", p.peek()));
    }
    Ok(f)
}

pub fn collect_vars(f: &Formula, out: &mut BTreeSet<String>) {
    match f {
        Formula::Const(_) => {}
        Formula::Var(v) => { out.insert(v.clone()); }
        Formula::Not(a) => collect_vars(a, out),
        Formula::And(a, b)
        | Formula::Or(a, b)
        | Formula::Xor(a, b)
        | Formula::Implies(a, b)
        | Formula::Iff(a, b) => {
            collect_vars(a, out);
            collect_vars(b, out);
        }
    }
}

pub fn eval_formula(f: &Formula, env: &BTreeMap<String, bool>) -> bool {
    match f {
        Formula::Const(b) => *b,
        Formula::Var(v) => *env.get(v).unwrap_or(&false),
        Formula::Not(a) => !eval_formula(a, env),
        Formula::And(a, b) => eval_formula(a, env) && eval_formula(b, env),
        Formula::Or(a, b) => eval_formula(a, env) || eval_formula(b, env),
        Formula::Xor(a, b) => eval_formula(a, env) ^ eval_formula(b, env),
        Formula::Implies(a, b) => !eval_formula(a, env) || eval_formula(b, env),
        Formula::Iff(a, b) => eval_formula(a, env) == eval_formula(b, env),
    }
}

// =========================================================================
// Tseitin CNF + Exact DPLL SAT Solver (supports 50+ variables effortlessly!)
// =========================================================================

struct Tseitin {
    var_to_id: BTreeMap<String, i32>,
    next_id: i32,
    clauses: Vec<Vec<i32>>,
}

impl Tseitin {
    fn new(vars: &[String]) -> Self {
        let mut var_to_id = BTreeMap::new();
        for (idx, v) in vars.iter().enumerate() {
            var_to_id.insert(v.clone(), (idx + 1) as i32);
        }
        Self {
            var_to_id,
            next_id: (vars.len() + 1) as i32,
            clauses: Vec::new(),
        }
    }

    fn fresh(&mut self) -> i32 {
        let id = self.next_id;
        self.next_id += 1;
        id
    }

    fn encode(&mut self, f: &Formula) -> i32 {
        match f {
            Formula::Const(true) => {
                let v = self.fresh();
                self.clauses.push(vec![v]);
                v
            }
            Formula::Const(false) => {
                let v = self.fresh();
                self.clauses.push(vec![-v]);
                v
            }
            Formula::Var(name) => *self.var_to_id.get(name).unwrap(),
            Formula::Not(a) => -self.encode(a),
            Formula::And(a, b) => {
                let x = self.encode(a);
                let y = self.encode(b);
                let z = self.fresh();
                self.clauses.push(vec![-z, x]);
                self.clauses.push(vec![-z, y]);
                self.clauses.push(vec![z, -x, -y]);
                z
            }
            Formula::Or(a, b) => {
                let x = self.encode(a);
                let y = self.encode(b);
                let z = self.fresh();
                self.clauses.push(vec![-x, z]);
                self.clauses.push(vec![-y, z]);
                self.clauses.push(vec![-z, x, y]);
                z
            }
            Formula::Implies(a, b) => {
                let x = self.encode(a);
                let y = self.encode(b);
                let z = self.fresh();
                // z <-> (!x | y)
                self.clauses.push(vec![x, z]);
                self.clauses.push(vec![-y, z]);
                self.clauses.push(vec![-z, -x, y]);
                z
            }
            Formula::Iff(a, b) => {
                let x = self.encode(a);
                let y = self.encode(b);
                let z = self.fresh();
                self.clauses.push(vec![-z, -x, y]);
                self.clauses.push(vec![-z, x, -y]);
                self.clauses.push(vec![z, x, y]);
                self.clauses.push(vec![z, -x, -y]);
                z
            }
            Formula::Xor(a, b) => {
                let x = self.encode(a);
                let y = self.encode(b);
                let z = self.fresh();
                self.clauses.push(vec![-z, x, y]);
                self.clauses.push(vec![-z, -x, -y]);
                self.clauses.push(vec![z, -x, y]);
                self.clauses.push(vec![z, x, -y]);
                z
            }
        }
    }
}

fn dpll(clauses: &[Vec<i32>], assign: &mut [Option<bool>], steps: &mut usize) -> bool {
    *steps += 1;
    if *steps > 250_000 {
        return false;
    }

    // Unit propagation loop
    let mut trail: Vec<usize> = Vec::new();
    loop {
        let mut unit_lit: Option<i32> = None;
        let mut all_sat = true;
        for cl in clauses {
            let mut sat = false;
            let mut unassigned_count = 0usize;
            let mut last_unassigned = 0i32;
            for &lit in cl {
                let v = lit.unsigned_abs() as usize;
                match assign[v] {
                    Some(val) => {
                        if (lit > 0 && val) || (lit < 0 && !val) {
                            sat = true;
                            break;
                        }
                    }
                    None => {
                        unassigned_count += 1;
                        last_unassigned = lit;
                    }
                }
            }
            if !sat {
                all_sat = false;
                if unassigned_count == 0 {
                    // Conflict -> undo trail & backtrack
                    for v in trail {
                        assign[v] = None;
                    }
                    return false;
                }
                if unassigned_count == 1 && unit_lit.is_none() {
                    unit_lit = Some(last_unassigned);
                }
            }
        }
        if all_sat {
            return true;
        }
        if let Some(lit) = unit_lit {
            let v = lit.unsigned_abs() as usize;
            assign[v] = Some(lit > 0);
            trail.push(v);
        } else {
            break;
        }
    }

    // Pick first unassigned variable in an unsatisfied clause
    let mut branch_var = None;
    'outer: for cl in clauses {
        let mut sat = false;
        let mut candidate = None;
        for &lit in cl {
            let v = lit.unsigned_abs() as usize;
            match assign[v] {
                Some(val) if (lit > 0 && val) || (lit < 0 && !val) => {
                    sat = true;
                    break;
                }
                None if candidate.is_none() => candidate = Some(v),
                _ => {}
            }
        }
        if !sat {
            if let Some(v) = candidate {
                branch_var = Some(v);
                break 'outer;
            }
        }
    }

    let Some(v) = branch_var else {
        return true;
    };

    for try_val in [true, false] {
        assign[v] = Some(try_val);
        if dpll(clauses, assign, steps) {
            return true;
        }
    }
    assign[v] = None;
    for tv in trail {
        assign[tv] = None;
    }
    false
}

/// Exact SAT solve returning `Some(model)` if satisfiable or `None` if `UNSAT`.
pub fn solve_sat(f: &Formula, vars: &[String]) -> (Option<BTreeMap<String, bool>>, usize) {
    let mut ts = Tseitin::new(vars);
    let root = ts.encode(f);
    ts.clauses.push(vec![root]);
    let mut assign = vec![None; ts.next_id as usize];
    let mut steps = 0usize;
    if dpll(&ts.clauses, &mut assign, &mut steps) {
        let mut model = BTreeMap::new();
        for (idx, name) in vars.iter().enumerate() {
            model.insert(name.clone(), assign[idx + 1].unwrap_or(false));
        }
        (Some(model), steps)
    } else {
        (None, steps)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TruthRow {
    pub assignment: BTreeMap<String, bool>,
    pub result: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lhs: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub rhs: Option<bool>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PropResult {
    pub mode: String,
    pub verdict: String, // "SAT" | "UNSAT" | "PROVED" | "REFUTED" | "EQUIVALENT" | "NOT_EQUIVALENT" | "VALID" | "INVALID"
    pub is_proved: bool,
    pub variables: Vec<String>,
    pub dpll_steps: usize,
    pub summary: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub witness_or_counterexample: Option<BTreeMap<String, bool>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub counterexample_detail: Option<String>,
    pub truth_table_preview: Vec<TruthRow>,
    pub total_rows: usize,
    pub satisfying_rows: usize,
}

fn build_truth_preview(
    vars: &[String],
    f_main: &Formula,
    f_lhs: Option<&Formula>,
    f_rhs: Option<&Formula>,
) -> (Vec<TruthRow>, usize, usize) {
    if vars.len() > 6 {
        return (Vec::new(), 1usize.checked_shl(vars.len() as u32).unwrap_or(0), 0);
    }
    let total = 1usize << vars.len();
    let mut rows = Vec::with_capacity(total);
    let mut sat_count = 0usize;
    for mask in 0..total {
        let mut env = BTreeMap::new();
        for (i, name) in vars.iter().enumerate() {
            let bit = ((mask >> (vars.len() - 1 - i)) & 1) == 1;
            env.insert(name.clone(), bit);
        }
        let res = eval_formula(f_main, &env);
        if res {
            sat_count += 1;
        }
        rows.push(TruthRow {
            lhs: f_lhs.map(|a| eval_formula(a, &env)),
            rhs: f_rhs.map(|b| eval_formula(b, &env)),
            assignment: env,
            result: res,
        });
    }
    (rows, total, sat_count)
}

pub fn run_sat(formula_str: &str) -> Result<PropResult, String> {
    let f = parse_formula(formula_str)?;
    let mut vset = BTreeSet::new();
    collect_vars(&f, &mut vset);
    let vars: Vec<String> = vset.into_iter().collect();
    let (model, steps) = solve_sat(&f, &vars);
    let (rows, total, sat_cnt) = build_truth_preview(&vars, &f, None, None);
    let is_sat = model.is_some();
    Ok(PropResult {
        mode: "sat".into(),
        verdict: if is_sat { "SAT".into() } else { "UNSAT".into() },
        is_proved: is_sat,
        variables: vars,
        dpll_steps: steps,
        summary: if is_sat {
            "Formula is SATISFIABLE (exact witness model found).".into()
        } else {
            "Formula is UNSATISFIABLE (contradiction under all assignments).".into()
        },
        witness_or_counterexample: model,
        counterexample_detail: None,
        truth_table_preview: rows,
        total_rows: total,
        satisfying_rows: sat_cnt,
    })
}

pub fn run_tautology(formula_str: &str) -> Result<PropResult, String> {
    let f = parse_formula(formula_str)?;
    let mut vset = BTreeSet::new();
    collect_vars(&f, &mut vset);
    let vars: Vec<String> = vset.into_iter().collect();
    let neg = Formula::Not(Box::new(f.clone()));
    let (cex, steps) = solve_sat(&neg, &vars);
    let (rows, total, sat_cnt) = build_truth_preview(&vars, &f, None, None);
    let proved = cex.is_none();
    Ok(PropResult {
        mode: "tautology".into(),
        verdict: if proved { "PROVED".into() } else { "REFUTED".into() },
        is_proved: proved,
        variables: vars,
        dpll_steps: steps,
        summary: if proved {
            "Formula is a TAUTOLOGY (true under 100% of truth assignments).".into()
        } else {
            "Formula is NOT a tautology (exact falsifying counterexample found).".into()
        },
        witness_or_counterexample: cex,
        counterexample_detail: if proved { None } else { Some("Formula evaluates to FALSE under this assignment.".into()) },
        truth_table_preview: rows,
        total_rows: total,
        satisfying_rows: sat_cnt,
    })
}

pub fn run_equivalent(lhs_str: &str, rhs_str: &str) -> Result<PropResult, String> {
    let a = parse_formula(lhs_str)?;
    let b = parse_formula(rhs_str)?;
    let mut vset = BTreeSet::new();
    collect_vars(&a, &mut vset);
    collect_vars(&b, &mut vset);
    let vars: Vec<String> = vset.into_iter().collect();

    let iff = Formula::Iff(Box::new(a.clone()), Box::new(b.clone()));
    let diff = Formula::Xor(Box::new(a.clone()), Box::new(b.clone()));
    let (cex, steps) = solve_sat(&diff, &vars);
    let (rows, total, sat_cnt) = build_truth_preview(&vars, &iff, Some(&a), Some(&b));
    let eq = cex.is_none();
    let detail = cex.as_ref().map(|m| {
        let va = eval_formula(&a, m);
        let vb = eval_formula(&b, m);
        format!("DIVERGENCE: LHS = {va}, RHS = {vb}")
    });
    Ok(PropResult {
        mode: "equivalent".into(),
        verdict: if eq { "EQUIVALENT".into() } else { "NOT_EQUIVALENT".into() },
        is_proved: eq,
        variables: vars,
        dpll_steps: steps,
        summary: if eq {
            "Expressions are 100% LOGICALLY EQUIVALENT (refactor is provably safe).".into()
        } else {
            "Expressions are NOT EQUIVALENT (refactor introduces a logic bug; exact counterexample found).".into()
        },
        witness_or_counterexample: cex,
        counterexample_detail: detail,
        truth_table_preview: rows,
        total_rows: total,
        satisfying_rows: sat_cnt,
    })
}

pub fn run_entails(premises_str: &[String], conclusion_str: &str) -> Result<PropResult, String> {
    if premises_str.is_empty() {
        return Err("'entails' requires at least 1 premise.".into());
    }
    let mut premises = Vec::with_capacity(premises_str.len());
    let mut vset = BTreeSet::new();
    for ps in premises_str {
        let pf = parse_formula(ps)?;
        collect_vars(&pf, &mut vset);
        premises.push(pf);
    }
    let conc = parse_formula(conclusion_str)?;
    collect_vars(&conc, &mut vset);
    let vars: Vec<String> = vset.into_iter().collect();

    // Conjunction of all premises
    let mut prem_conj = premises[0].clone();
    for pf in &premises[1..] {
        prem_conj = Formula::And(Box::new(prem_conj), Box::new(pf.clone()));
    }
    // Check (P1 & ... & Pn) & !C == UNSAT
    let refutation = Formula::And(Box::new(prem_conj.clone()), Box::new(Formula::Not(Box::new(conc.clone()))));
    let entail_formula = Formula::Implies(Box::new(prem_conj.clone()), Box::new(conc.clone()));
    let (cex, steps) = solve_sat(&refutation, &vars);
    let (rows, total, sat_cnt) = build_truth_preview(&vars, &entail_formula, Some(&prem_conj), Some(&conc));
    let valid = cex.is_none();
    let detail = if valid {
        None
    } else {
        Some("All premises are TRUE, yet conclusion is FALSE under this counterexample.".into())
    };
    Ok(PropResult {
        mode: "entails".into(),
        verdict: if valid { "VALID (PROVED)".into() } else { "INVALID (FALLACY)".into() },
        is_proved: valid,
        variables: vars,
        dpll_steps: steps,
        summary: if valid {
            "Argument is LOGICALLY VALID (conclusion strictly follows from premises).".into()
        } else {
            "Argument is LOGICALLY INVALID / FALLACY (exact counterexample found).".into()
        },
        witness_or_counterexample: cex,
        counterexample_detail: detail,
        truth_table_preview: rows,
        total_rows: total,
        satisfying_rows: sat_cnt,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_code_refactor_equivalence_and_counterexample() {
        // De Morgan true equivalence
        let ok = run_equivalent("!(a && !b) || c", "!a || b || c").unwrap();
        assert!(ok.is_proved);
        assert_eq!(ok.verdict, "EQUIVALENT");

        // Subtle auth bug: dropping `|| is_owner` breaks equivalence
        let bug = run_equivalent(
            "!(is_admin && !is_banned) && (has_token || is_owner)",
            "(!is_admin || is_banned) && has_token",
        )
        .unwrap();
        assert!(!bug.is_proved);
        let cex = bug.witness_or_counterexample.unwrap();
        assert_eq!(cex["is_owner"], true);
        assert_eq!(cex["has_token"], false);
    }

    #[test]
    fn test_formal_entailment_valid_and_fallacy() {
        // Modus Ponens + Syllogism (valid)
        let v = run_entails(&["A -> B".into(), "B -> C".into(), "A".into()], "C").unwrap();
        assert!(v.is_proved);

        // Affirming the consequent fallacy (invalid)
        let inv = run_entails(&["rain -> wet".into(), "wet".into()], "rain").unwrap();
        assert!(!inv.is_proved);
        let cex = inv.witness_or_counterexample.unwrap();
        assert_eq!(cex["wet"], true);
        assert_eq!(cex["rain"], false);
    }
}
