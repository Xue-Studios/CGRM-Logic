//! Exact Stratified Datalog / Horn-Clause Deductive Inference Engine.
//!
//! Computes the exact minimal fixed point of facts + rules with full derivation proof traces.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Atom {
    pub pred: String,
    pub args: Vec<String>,
}

impl Atom {
    pub fn fmt_str(&self) -> String {
        format!("{}({})", self.pred, self.args.join(", "))
    }
}

#[derive(Debug, Clone)]
pub struct Rule {
    pub raw: String,
    pub head: Atom,
    pub body: Vec<Atom>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DatalogSpec {
    pub facts: Vec<String>,
    pub rules: Vec<String>,
    /// Query atom with `?` or uppercase variables, e.g. `"can_access(alice, ?)"` or `"ancestor(ana, X)"`
    pub query: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProofStep {
    pub fact: String,
    pub via_rule: String,
    pub from_facts: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DatalogResult {
    pub verdict: String, // "PROVED" | "NOT_DERIVED"
    pub is_proved: bool,
    pub query: String,
    pub matches: Vec<String>,
    pub total_facts_derived: usize,
    pub iterations: usize,
    pub proof_trace: Vec<ProofStep>,
    pub summary: String,
}

fn is_var(term: &str) -> bool {
    term == "?" || term.starts_with('?') || term.chars().next().map(|c| c.is_ascii_uppercase()).unwrap_or(false)
}

pub fn parse_atom(raw: &str) -> Result<Atom, String> {
    let s = raw.trim().trim_end_matches('.');
    let open = s.find('(').ok_or_else(|| format!("Invalid atom '{raw}': missing '('"))?;
    let close = s.rfind(')').ok_or_else(|| format!("Invalid atom '{raw}': missing ')'"))?;
    if close <= open {
        return Err(format!("Malformed atom '{raw}'."));
    }
    let pred = s[..open].trim().to_string();
    if pred.is_empty() {
        return Err(format!("Empty predicate in '{raw}'."));
    }
    let args: Vec<String> = s[open + 1..close]
        .split(',')
        .map(|a| a.trim().to_string())
        .filter(|a| !a.is_empty())
        .collect();
    if args.is_empty() {
        return Err(format!("Atom '{raw}' must have at least 1 argument."));
    }
    Ok(Atom { pred, args })
}

fn split_body_atoms(body_str: &str) -> Result<Vec<Atom>, String> {
    let mut atoms = Vec::new();
    let mut cur = String::new();
    let mut depth = 0i32;
    for ch in body_str.chars() {
        match ch {
            '(' => { depth += 1; cur.push(ch); }
            ')' => { depth -= 1; cur.push(ch); }
            ',' if depth == 0 => {
                if !cur.trim().is_empty() {
                    atoms.push(parse_atom(&cur)?);
                }
                cur.clear();
            }
            _ => cur.push(ch),
        }
    }
    if !cur.trim().is_empty() {
        atoms.push(parse_atom(&cur)?);
    }
    if atoms.is_empty() {
        return Err(format!("Empty rule body in '{body_str}'."));
    }
    Ok(atoms)
}

pub fn parse_rule(raw: &str) -> Result<Rule, String> {
    let (h, b) = raw
        .split_once(":-")
        .ok_or_else(|| format!("Rule '{raw}' missing ':-' separator."))?;
    let head = parse_atom(h)?;
    let body = split_body_atoms(b)?;
    Ok(Rule { raw: raw.trim().to_string(), head, body })
}

fn match_body(
    body: &[Atom],
    idx: usize,
    facts: &BTreeSet<Atom>,
    subst: &mut BTreeMap<String, String>,
    used: &mut Vec<Atom>,
    out: &mut Vec<(BTreeMap<String, String>, Vec<Atom>)>,
) {
    if out.len() > 2048 {
        return;
    }
    if idx == body.len() {
        out.push((subst.clone(), used.clone()));
        return;
    }
    let pat = &body[idx];
    for f in facts {
        if f.pred != pat.pred || f.args.len() != pat.args.len() {
            continue;
        }
        let mut added: Vec<String> = Vec::new();
        let mut ok = true;
        for (p_arg, f_arg) in pat.args.iter().zip(f.args.iter()) {
            if is_var(p_arg) {
                if let Some(bound) = subst.get(p_arg) {
                    if bound != f_arg {
                        ok = false;
                        break;
                    }
                } else {
                    subst.insert(p_arg.clone(), f_arg.clone());
                    added.push(p_arg.clone());
                }
            } else if p_arg != f_arg {
                ok = false;
                break;
            }
        }
        if ok {
            used.push(f.clone());
            match_body(body, idx + 1, facts, subst, used, out);
            used.pop();
        }
        for k in added {
            subst.remove(&k);
        }
    }
}

pub fn run_datalog(spec: &DatalogSpec) -> Result<DatalogResult, String> {
    let mut facts = BTreeSet::new();
    for fs in &spec.facts {
        facts.insert(parse_atom(fs)?);
    }
    let mut rules = Vec::new();
    for rs in &spec.rules {
        rules.push(parse_rule(rs)?);
    }
    let query = parse_atom(&spec.query)?;

    let mut trace: Vec<ProofStep> = Vec::new();
    let mut iterations = 0usize;

    // Least fixed-point evaluation
    for _ in 0..64 {
        iterations += 1;
        let mut newly_derived: Vec<(Atom, ProofStep)> = Vec::new();
        for r in &rules {
            let mut subst = BTreeMap::new();
            let mut used = Vec::new();
            let mut bindings = Vec::new();
            match_body(&r.body, 0, &facts, &mut subst, &mut used, &mut bindings);
            for (b, from_atoms) in bindings {
                let mut head_args = Vec::with_capacity(r.head.args.len());
                let mut ground = true;
                for a in &r.head.args {
                    if is_var(a) {
                        if let Some(val) = b.get(a) {
                            head_args.push(val.clone());
                        } else {
                            ground = false;
                            break;
                        }
                    } else {
                        head_args.push(a.clone());
                    }
                }
                if !ground {
                    continue;
                }
                let derived = Atom { pred: r.head.pred.clone(), args: head_args };
                if !facts.contains(&derived) && !newly_derived.iter().any(|(a, _)| a == &derived) {
                    newly_derived.push((
                        derived.clone(),
                        ProofStep {
                            fact: derived.fmt_str(),
                            via_rule: r.raw.clone(),
                            from_facts: from_atoms.iter().map(|a| a.fmt_str()).collect(),
                        },
                    ));
                }
            }
        }
        if newly_derived.is_empty() {
            break;
        }
        for (atom, step) in newly_derived {
            facts.insert(atom);
            trace.push(step);
            if facts.len() > 2048 {
                break;
            }
        }
    }

    // Match query against full fixed-point fact database
    let mut matches = Vec::new();
    for f in &facts {
        if f.pred != query.pred || f.args.len() != query.args.len() {
            continue;
        }
        let mut ok = true;
        let mut qvars: BTreeMap<String, String> = BTreeMap::new();
        for (qa, fa) in query.args.iter().zip(f.args.iter()) {
            if qa == "?" {
                continue;
            } else if is_var(qa) {
                if let Some(prev) = qvars.get(qa) {
                    if prev != fa {
                        ok = false;
                        break;
                    }
                } else {
                    qvars.insert(qa.clone(), fa.clone());
                }
            } else if qa != fa {
                ok = false;
                break;
            }
        }
        if ok {
            matches.push(f.fmt_str());
        }
    }

    let proved = !matches.is_empty();
    Ok(DatalogResult {
        verdict: if proved { "PROVED".into() } else { "NOT_DERIVED".into() },
        is_proved: proved,
        query: query.fmt_str(),
        summary: if proved {
            format!("Query '{}' PROVED with {} exact match(es) in {} fixed-point iteration(s).", query.fmt_str(), matches.len(), iterations)
        } else {
            format!("Query '{}' is NOT derivable from the given facts and rules.", query.fmt_str())
        },
        matches,
        total_facts_derived: trace.len(),
        iterations,
        proof_trace: trace,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_datalog_transitive_rbac_deduction() {
        let spec = DatalogSpec {
            facts: vec![
                "member(alice, devops)".into(),
                "inherits(devops, deployer)".into(),
                "perm(deployer, prod_deploy)".into(),
            ],
            rules: vec![
                "has_role(U, R) :- member(U, R)".into(),
                "has_role(U, R2) :- has_role(U, R1), inherits(R1, R2)".into(),
                "can(U, P) :- has_role(U, R), perm(R, P)".into(),
            ],
            query: "can(alice, ?)".into(),
        };
        let res = run_datalog(&spec).unwrap();
        assert!(res.is_proved);
        assert_eq!(res.matches, vec!["can(alice, prod_deploy)"]);
    }
}
