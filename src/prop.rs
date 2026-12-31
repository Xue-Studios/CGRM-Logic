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
    /// `==` and `!=` bind tighter than `&&`, as in every programming language.
    EqEq,
    NotEq,
    /// `^`, also tighter than `&&` in code. The word `xor` and `⊕` stay looser than `||`.
    Caret,
    LParen,
    RParen,
    Eof,
}

fn tokenize(src: &str) -> Result<Vec<Tok>, String> {
    if src.len() > 65_536 {
        return Err("Formula exceeds 65536 bytes.".into());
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
            toks.push(Tok::EqEq);
            i += 2;
        } else if rest.starts_with("!=") {
            toks.push(Tok::NotEq);
            i += 2;
        } else {
            match c {
                '(' => { toks.push(Tok::LParen); i += 1; }
                ')' => { toks.push(Tok::RParen); i += 1; }
                '!' | '~' => { toks.push(Tok::Not); i += 1; }
                '&' => { toks.push(Tok::And); i += 1; }
                '|' => { toks.push(Tok::Or); i += 1; }
                '^' => { toks.push(Tok::Caret); i += 1; }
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
                            _ => {
                                let hint = if "+-*/%<>[]".contains(ch) || ch.is_ascii_digit() {
                                    " Hint: arithmetic/integer constraints belong in kind='csp' or kind='hoare', not propositional 'sat'."
                                } else {
                                    ""
                                };
                                return Err(format!("Unsupported character '{ch}' in propositional formula.{hint}"));
                            }
                        }
                    } else {
                        return Err("Unexpected end of formula.".into());
                    }
                }
            }
        }
        if toks.len() > 16_384 {
            return Err("Formula token limit (16384) exceeded.".into());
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
            self.depth += 1;
            if self.depth > 128 {
                return Err("Formula nesting depth exceeded.".into());
            }
            let rhs = self.parse_implies()?; // right-associative
            self.depth -= 1;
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
        let mut terms = vec![self.parse_and()?];
        while matches!(self.peek(), Tok::Or) {
            self.eat();
            terms.push(self.parse_and()?);
        }
        Ok(join_all(terms, Formula::Or))
    }
    fn parse_and(&mut self) -> Result<Formula, String> {
        let mut terms = vec![self.parse_caret()?];
        while matches!(self.peek(), Tok::And) {
            self.eat();
            terms.push(self.parse_caret()?);
        }
        Ok(join_all(terms, Formula::And))
    }
    fn parse_caret(&mut self) -> Result<Formula, String> {
        let mut lhs = self.parse_equality()?;
        while matches!(self.peek(), Tok::Caret) {
            self.eat();
            let rhs = self.parse_equality()?;
            lhs = Formula::Xor(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }
    fn parse_equality(&mut self) -> Result<Formula, String> {
        let mut lhs = self.parse_unary()?;
        while matches!(self.peek(), Tok::EqEq | Tok::NotEq) {
            let same = matches!(self.eat(), Tok::EqEq);
            let rhs = self.parse_unary()?;
            lhs = if same {
                Formula::Iff(Box::new(lhs), Box::new(rhs))
            } else {
                Formula::Xor(Box::new(lhs), Box::new(rhs))
            };
        }
        Ok(lhs)
    }
    fn parse_unary(&mut self) -> Result<Formula, String> {
        self.depth += 1;
        if self.depth > 128 {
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

/// Joins the terms of `a && b && c ...`. A long list becomes a balanced tree: one
/// nested term inside the next, thousands deep, used to overflow the stack.
pub fn join_all(terms: Vec<Formula>, op: fn(Box<Formula>, Box<Formula>) -> Formula) -> Formula {
    const LONG: usize = 64;
    let mut terms = terms;
    while terms.len() > LONG {
        let mut pairs = Vec::with_capacity(terms.len().div_ceil(2));
        let mut it = terms.into_iter();
        while let Some(a) = it.next() {
            pairs.push(match it.next() {
                Some(b) => op(Box::new(a), Box::new(b)),
                None => a,
            });
        }
        terms = pairs;
    }
    let first = terms.remove(0);
    terms.into_iter().fold(first, |acc, f| op(Box::new(acc), Box::new(f)))
}

/// Everything below walks the formula recursively, and Windows gives the main
/// thread only 1 MB of stack.
const MAX_FORMULA_DEPTH: usize = 400;

fn check_depth(f: &Formula) -> Result<(), String> {
    let mut pending = vec![(f, 1usize)];
    while let Some((node, depth)) = pending.pop() {
        if depth > MAX_FORMULA_DEPTH {
            return Err(format!("Formula nesting depth exceeded ({MAX_FORMULA_DEPTH}). Split it with parentheses."));
        }
        match node {
            Formula::Const(_) | Formula::Var(_) => {}
            Formula::Not(a) => pending.push((a, depth + 1)),
            Formula::And(a, b)
            | Formula::Or(a, b)
            | Formula::Xor(a, b)
            | Formula::Implies(a, b)
            | Formula::Iff(a, b) => {
                pending.push((a, depth + 1));
                pending.push((b, depth + 1));
            }
        }
    }
    Ok(())
}

pub fn parse_formula(src: &str) -> Result<Formula, String> {
    let toks = tokenize(src)?;
    let mut p = Parser { toks, pos: 0, depth: 0 };
    let f = p.parse_iff()?;
    if !matches!(p.peek(), Tok::Eof) {
        return Err(format!("Unexpected trailing token {:?} in formula '{src}'.", p.peek()));
    }
    check_depth(&f)?;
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

/// `Wet` and `wet` are two variables, so an argument that mixes them is refuted for its
/// spelling. Nobody means that: it is said instead of answered.
pub fn check_spelling<'a>(names: impl IntoIterator<Item = &'a String>, what: &str) -> Result<(), String> {
    let mut seen: BTreeMap<String, &String> = BTreeMap::new();
    for name in names {
        if let Some(other) = seen.insert(name.to_lowercase(), name) {
            if other != name {
                return Err(format!("'{other}' and '{name}' would be two different {what}. Write them the same way, or give them clearly different names."));
            }
        }
    }
    Ok(())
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

/// Sound 3-state result from SAT solver: NEVER conflates step-budget exhaustion with UNSAT!
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SatStatus {
    Sat(BTreeMap<String, bool>),
    Unsat,
    UnknownTimeout,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DpllOutcome {
    Sat,
    Unsat,
    Timeout,
}

pub const DEFAULT_SAT_STEP_LIMIT: usize = 1_000_000;

/// Clauses that one solve may read. A step reads the whole formula, so a limit on
/// steps alone let 100 variables run for minutes.
const MAX_CLAUSE_READS: usize = 400_000_000;

fn dpll(
    clauses: &[Vec<i32>],
    assign: &mut [Option<bool>],
    steps: &mut usize,
    reads: &mut usize,
    step_limit: usize,
) -> DpllOutcome {
    *steps += 1;
    if *steps > step_limit || *reads > MAX_CLAUSE_READS {
        return DpllOutcome::Timeout;
    }

    // Unit propagation loop
    let mut trail: Vec<usize> = Vec::new();
    loop {
        let mut unit_lit: Option<i32> = None;
        let mut all_sat = true;
        *reads += clauses.len();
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
                    for v in trail {
                        assign[v] = None;
                    }
                    return DpllOutcome::Unsat;
                }
                if unassigned_count == 1 && unit_lit.is_none() {
                    unit_lit = Some(last_unassigned);
                }
            }
        }
        if all_sat {
            return DpllOutcome::Sat;
        }
        if let Some(lit) = unit_lit {
            let v = lit.unsigned_abs() as usize;
            assign[v] = Some(lit > 0);
            trail.push(v);
        } else {
            break;
        }
    }

    // Shortest-clause (MOMs-style) branching heuristic: pick an unassigned variable
    // from the shortest currently unsatisfied clause to trigger rapid unit cascades.
    let mut best_len = usize::MAX;
    let mut branch_var = None;
    for cl in clauses {
        let mut sat = false;
        let mut unassigned = 0usize;
        let mut first_unassigned = None;
        for &lit in cl {
            let v = lit.unsigned_abs() as usize;
            match assign[v] {
                Some(val) if (lit > 0 && val) || (lit < 0 && !val) => {
                    sat = true;
                    break;
                }
                None => {
                    unassigned += 1;
                    if first_unassigned.is_none() {
                        first_unassigned = Some(v);
                    }
                }
                _ => {}
            }
        }
        if !sat && unassigned > 0 && unassigned < best_len {
            best_len = unassigned;
            branch_var = first_unassigned;
            if best_len == 2 {
                break;
            }
        }
    }

    let Some(v) = branch_var else {
        return DpllOutcome::Sat;
    };

    for try_val in [true, false] {
        assign[v] = Some(try_val);
        match dpll(clauses, assign, steps, reads, step_limit) {
            DpllOutcome::Sat => return DpllOutcome::Sat,
            DpllOutcome::Timeout => {
                assign[v] = None;
                for tv in trail {
                    assign[tv] = None;
                }
                return DpllOutcome::Timeout;
            }
            DpllOutcome::Unsat => {}
        }
    }
    assign[v] = None;
    for tv in trail {
        assign[tv] = None;
    }
    DpllOutcome::Unsat
}

/// Sound SAT solve with explicit step limit: returns `Sat(model)`, `Unsat`, or `UnknownTimeout`.
pub fn solve_sat_with_limit(
    f: &Formula,
    vars: &[String],
    step_limit: usize,
) -> (SatStatus, usize) {
    let mut ts = Tseitin::new(vars);
    let root = ts.encode(f);
    ts.clauses.push(vec![root]);
    let mut assign = vec![None; ts.next_id as usize];
    let mut steps = 0usize;
    let mut reads = 0usize;
    match dpll(&ts.clauses, &mut assign, &mut steps, &mut reads, step_limit) {
        DpllOutcome::Sat => {
            let mut model = BTreeMap::new();
            for (idx, name) in vars.iter().enumerate() {
                model.insert(name.clone(), assign[idx + 1].unwrap_or(false));
            }
            (SatStatus::Sat(model), steps)
        }
        DpllOutcome::Unsat => (SatStatus::Unsat, steps),
        DpllOutcome::Timeout => (SatStatus::UnknownTimeout, steps),
    }
}

/// Sound SAT solve using the default step budget (`1,000,000` steps).
pub fn solve_sat(f: &Formula, vars: &[String]) -> (SatStatus, usize) {
    solve_sat_with_limit(f, vars, DEFAULT_SAT_STEP_LIMIT)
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
    /// Absent with 64 variables or more, where 2^n does not fit.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub total_rows: Option<usize>,
    /// Absent when the table was not built (more than 6 variables). It used to say 0.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub satisfying_rows: Option<usize>,
}

fn build_truth_preview(
    vars: &[String],
    f_main: &Formula,
    f_lhs: Option<&Formula>,
    f_rhs: Option<&Formula>,
) -> (Vec<TruthRow>, Option<usize>, Option<usize>) {
    if vars.len() > 6 {
        return (Vec::new(), 1usize.checked_shl(vars.len() as u32), None);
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
    (rows, Some(total), Some(sat_count))
}

pub fn run_sat(formula_str: &str) -> Result<PropResult, String> {
    let f = parse_formula(formula_str)?;
    let mut vset = BTreeSet::new();
    collect_vars(&f, &mut vset);
    check_spelling(&vset, "variables")?;
    let vars: Vec<String> = vset.into_iter().collect();
    let (status, steps) = solve_sat(&f, &vars);
    let (rows, total, sat_cnt) = build_truth_preview(&vars, &f, None, None);
    let (verdict, is_proved, summary, model) = match status {
        SatStatus::Sat(m) => (
            "SAT",
            true,
            "Formula is SATISFIABLE (exact witness model found).",
            Some(m),
        ),
        SatStatus::Unsat => (
            "UNSAT",
            false,
            "Formula is UNSATISFIABLE (contradiction under all assignments).",
            None,
        ),
        SatStatus::UnknownTimeout => (
            "UNKNOWN (TIMEOUT)",
            false,
            "Solver reached DPLL step budget before exhausting search space (result UNKNOWN, NOT proved UNSAT).",
            None,
        ),
    };
    Ok(PropResult {
        mode: "sat".into(),
        verdict: verdict.into(),
        is_proved,
        variables: vars,
        dpll_steps: steps,
        summary: summary.into(),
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
    check_spelling(&vset, "variables")?;
    let vars: Vec<String> = vset.into_iter().collect();
    let neg = Formula::Not(Box::new(f.clone()));
    let (status, steps) = solve_sat(&neg, &vars);
    let (rows, total, sat_cnt) = build_truth_preview(&vars, &f, None, None);
    let (verdict, proved, summary, cex, detail) = match status {
        SatStatus::Unsat => (
            "PROVED",
            true,
            "Formula is a TAUTOLOGY (true under 100% of truth assignments).",
            None,
            None,
        ),
        SatStatus::Sat(m) => (
            "REFUTED",
            false,
            "Formula is NOT a tautology (exact falsifying counterexample found).",
            Some(m),
            Some("Formula evaluates to FALSE under this assignment.".into()),
        ),
        SatStatus::UnknownTimeout => (
            "UNKNOWN (TIMEOUT)",
            false,
            "Solver reached DPLL step budget before refuting or proving tautology (result UNKNOWN).",
            None,
            None,
        ),
    };
    Ok(PropResult {
        mode: "tautology".into(),
        verdict: verdict.into(),
        is_proved: proved,
        variables: vars,
        dpll_steps: steps,
        summary: summary.into(),
        witness_or_counterexample: cex,
        counterexample_detail: detail,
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
    check_spelling(&vset, "variables")?;
    let vars: Vec<String> = vset.into_iter().collect();

    let iff = Formula::Iff(Box::new(a.clone()), Box::new(b.clone()));
    let diff = Formula::Xor(Box::new(a.clone()), Box::new(b.clone()));
    let (status, steps) = solve_sat(&diff, &vars);
    let (rows, total, sat_cnt) = build_truth_preview(&vars, &iff, Some(&a), Some(&b));
    let (verdict, eq, summary, cex, detail) = match status {
        SatStatus::Unsat => (
            "EQUIVALENT",
            true,
            "Expressions are 100% LOGICALLY EQUIVALENT (refactor is provably safe).",
            None,
            None,
        ),
        SatStatus::Sat(m) => {
            let va = eval_formula(&a, &m);
            let vb = eval_formula(&b, &m);
            (
                "NOT_EQUIVALENT",
                false,
                "Expressions are NOT EQUIVALENT (refactor introduces a logic bug; exact counterexample found).",
                Some(m),
                Some(format!("DIVERGENCE: LHS = {va}, RHS = {vb}")),
            )
        }
        SatStatus::UnknownTimeout => (
            "UNKNOWN (TIMEOUT)",
            false,
            "Solver reached DPLL step budget; equivalence NOT proved.",
            None,
            None,
        ),
    };
    Ok(PropResult {
        mode: "equivalent".into(),
        verdict: verdict.into(),
        is_proved: eq,
        variables: vars,
        dpll_steps: steps,
        summary: summary.into(),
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
    if premises_str.len() > 256 {
        return Err("'entails' supports up to 256 premises.".into());
    }
    let mut premises = Vec::with_capacity(premises_str.len());
    let mut vset = BTreeSet::new();
    for ps in premises_str {
        let pf = parse_formula(ps)?;
        collect_vars(&pf, &mut vset);
        premises.push(pf);
    }
    let conc = parse_formula(conclusion_str)?;
    let known = vset.clone();
    collect_vars(&conc, &mut vset);
    check_spelling(&vset, "variables")?;
    let loose: Vec<&str> = vset.difference(&known).map(String::as_str).collect();
    let hint = if loose.is_empty() { String::new() } else { format!(" No premise mentions: {}. Check the names.", loose.join(", ")) };
    let vars: Vec<String> = vset.into_iter().collect();

    // Conjunction of all premises
    let prem_conj = join_all(premises, Formula::And);

    // Guard against Principle of Explosion (Ex Falso Quodlibet):
    // Check whether the premises themselves are mutually consistent!
    let (prem_status, prem_steps) = solve_sat(&prem_conj, &vars);
    let entail_formula = Formula::Implies(Box::new(prem_conj.clone()), Box::new(conc.clone()));
    let (rows, total, sat_cnt) = build_truth_preview(&vars, &entail_formula, Some(&prem_conj), Some(&conc));

    if matches!(prem_status, SatStatus::Unsat) {
        return Ok(PropResult {
            mode: "entails".into(),
            verdict: "VACUOUS_EXPLOSION".into(),
            is_proved: false,
            variables: vars,
            dpll_steps: prem_steps,
            summary: "Premises are MUTUALLY CONTRADICTORY (UNSAT). Any conclusion would follow vacuously by Principle of Explosion — use kind='theory' to extract the minimal contradicting axioms.".into(),
            witness_or_counterexample: None,
            counterexample_detail: Some("Premise set has ZERO satisfying models.".into()),
            truth_table_preview: rows,
            total_rows: total,
            satisfying_rows: sat_cnt,
        });
    }
    if matches!(prem_status, SatStatus::UnknownTimeout) {
        return Ok(PropResult {
            mode: "entails".into(),
            verdict: "UNKNOWN (TIMEOUT)".into(),
            is_proved: false,
            variables: vars,
            dpll_steps: prem_steps,
            summary: "Premise consistency check hit DPLL step budget (result UNKNOWN).".into(),
            witness_or_counterexample: None,
            counterexample_detail: None,
            truth_table_preview: rows,
            total_rows: total,
            satisfying_rows: sat_cnt,
        });
    }

    // Check (P1 & ... & Pn) & !C == UNSAT
    let refutation = Formula::And(Box::new(prem_conj.clone()), Box::new(Formula::Not(Box::new(conc.clone()))));
    let (status, ref_steps) = solve_sat(&refutation, &vars);
    let steps = prem_steps + ref_steps;
    let (verdict, valid, summary, cex, detail) = match status {
        SatStatus::Unsat => (
            "VALID (PROVED)",
            true,
            "Argument is LOGICALLY VALID (premises are consistent and conclusion strictly follows).",
            None,
            None,
        ),
        SatStatus::Sat(m) => (
            "INVALID (FALLACY)",
            false,
            "Argument is LOGICALLY INVALID / FALLACY (exact counterexample found).",
            Some(m),
            Some("All premises are TRUE, yet conclusion is FALSE under this counterexample.".into()),
        ),
        SatStatus::UnknownTimeout => (
            "UNKNOWN (TIMEOUT)",
            false,
            "Solver reached DPLL step budget; entailment NOT proved.",
            None,
            None,
        ),
    };
    Ok(PropResult {
        mode: "entails".into(),
        verdict: verdict.into(),
        is_proved: valid,
        variables: vars,
        dpll_steps: steps,
        summary: if valid { summary.into() } else { format!("{summary}{hint}") },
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

        // Principle of Explosion guard: contradictory premises MUST NOT return VALID (PROVED)!
        let exp = run_entails(&["A".into(), "!A".into()], "moon_is_cheese").unwrap();
        assert!(!exp.is_proved);
        assert_eq!(exp.verdict, "VACUOUS_EXPLOSION");
    }

    #[test]
    fn test_dpll_timeout_is_unknown_never_unsat() {
        // Tiny budget (1 step) on a non-trivial formula MUST report UnknownTimeout, NEVER Unsat!
        let f = parse_formula("(a || b) && (c || d) && (!a || !c) && (!b || !d)").unwrap();
        let vars: Vec<String> = ["a", "b", "c", "d"].iter().map(|s| s.to_string()).collect();
        let (st, _) = solve_sat_with_limit(&f, &vars, 1);
        assert_eq!(st, SatStatus::UnknownTimeout);
    }
}
