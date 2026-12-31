//! Exact Datalog / Horn-Clause Deductive Inference Engine (positive rules, no negation).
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
#[serde(deny_unknown_fields)]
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
    pub verdict: String, // "PROVED" | "NOT_DERIVED" | "UNKNOWN (TIMEOUT)"
    pub is_proved: bool,
    pub query: String,
    pub matches: Vec<String>,
    pub total_facts_derived: usize,
    pub iterations: usize,
    pub proof_trace: Vec<ProofStep>,
    pub summary: String,
}

/// Reads as a variable: `?`, `?x`, `_` or a word that starts with a capital letter.
fn is_var(term: &str) -> bool {
    term == "_" || term.starts_with(|c: char| c == '?' || c.is_uppercase())
}

/// `X`, `Y2`: the usual way to write a variable. `Bob` is far more likely a name.
fn is_short_var(term: &str) -> bool {
    let mut cs = term.chars();
    cs.next().is_some_and(char::is_uppercase) && cs.all(|c| c.is_ascii_digit())
}

fn plain(word: &str, extra: &str) -> bool {
    !word.is_empty() && word.chars().all(|c| c.is_alphanumeric() || c == '_' || extra.contains(c))
}

pub fn parse_atom(raw: &str) -> Result<Atom, String> {
    let s = raw.trim().trim_end_matches('.').trim_end();
    let open = s
        .find('(')
        .ok_or_else(|| format!("'{raw}' is not of the form name(a, b). Comparisons such as X != Y are not supported in rules."))?;
    if !s.ends_with(')') {
        return Err(format!("'{raw}' must end with ')'. Write one fact or one rule per text, and no 'or' (;): use one rule per case."));
    }
    let pred = s[..open].trim();
    if let Some(p) = ["not ", "!", "~", "\\+", "¬"].iter().find(|p| pred.to_lowercase().starts_with(**p)) {
        return Err(format!("'{raw}': negation ('{}') is not supported. Rules can only use facts that hold.", p.trim()));
    }
    if !plain(pred, "-") {
        return Err(format!("'{pred}' in '{raw}' is not a valid relation name. Use letters, digits and _."));
    }
    let args: Vec<String> = s[open + 1..s.len() - 1].split(',').map(|a| a.trim().to_string()).collect();
    if let Some(bad) = args.iter().find(|a| !plain(a, "?-.@/:+# '\"")) {
        return Err(format!("'{bad}' in '{raw}' is not a valid argument. Use names, numbers, variables (X) or ?."));
    }
    Ok(Atom { pred: pred.to_string(), args })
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
    if b.contains(';') {
        return Err(format!("Rule '{raw}': 'or' (;) is not supported. Write one rule for each case."));
    }
    let mut body = split_body_atoms(b)?;
    // Each `?` or `_` stands for "anything", on its own.
    let mut n = 0usize;
    for arg in body.iter_mut().flat_map(|atom| atom.args.iter_mut()) {
        if arg == "?" || arg == "_" {
            n += 1;
            *arg = format!("?any{n}");
        }
    }
    if let Some(free) = head.args.iter().find(|a| is_var(a) && !body.iter().any(|atom| atom.args.contains(a))) {
        return Err(format!("Rule '{raw}': '{free}' is in the conclusion but not in the conditions, so it has no value."));
    }
    Ok(Rule { raw: raw.trim().to_string(), head, body })
}

/// Limits count work, not seconds, so the same request always gets the same answer.
const MAX_FACTS: usize = 20_000;
const MAX_MATCH_STEPS: usize = 5_000_000;

type Facts = BTreeMap<(String, usize), BTreeSet<Vec<String>>>;

struct Join<'a> {
    rule: &'a Rule,
    facts: &'a Facts,
    subst: BTreeMap<String, String>,
    used: Vec<Atom>,
    fresh: BTreeMap<Atom, Vec<Atom>>,
    steps: &'a mut usize,
}

impl Join<'_> {
    /// Tries every way to satisfy the conditions from `idx` on. False when out of budget.
    fn run(&mut self, idx: usize) -> bool {
        let Some(pat) = self.rule.body.get(idx) else {
            let head = &self.rule.head;
            let args = head.args.iter().map(|a| self.subst.get(a).unwrap_or(a).clone()).collect::<Vec<_>>();
            let known = self.facts.get(&(head.pred.clone(), args.len())).is_some_and(|set| set.contains(&args));
            if !known {
                let atom = Atom { pred: head.pred.clone(), args };
                self.fresh.entry(atom).or_insert_with(|| self.used.clone());
            }
            return self.fresh.len() <= MAX_FACTS;
        };
        let facts = self.facts;
        let Some(set) = facts.get(&(pat.pred.clone(), pat.args.len())) else {
            return true;
        };
        // Tuples are sorted, so the known arguments at the front pick where to look.
        let known: Vec<String> = pat
            .args
            .iter()
            .map_while(|a| if is_var(a) { self.subst.get(a).cloned() } else { Some(a.clone()) })
            .collect();
        for tuple in set.range(known.clone()..).take_while(|t| t.starts_with(&known)) {
            *self.steps += 1;
            if *self.steps > MAX_MATCH_STEPS {
                return false;
            }
            let mut added: Vec<String> = Vec::new();
            let mut ok = true;
            for (p_arg, f_arg) in pat.args.iter().zip(tuple) {
                if !is_var(p_arg) {
                    ok = p_arg == f_arg;
                } else if let Some(bound) = self.subst.get(p_arg) {
                    ok = bound == f_arg;
                } else {
                    self.subst.insert(p_arg.clone(), f_arg.clone());
                    added.push(p_arg.clone());
                }
                if !ok {
                    break;
                }
            }
            let mut go_on = true;
            if ok {
                self.used.push(Atom { pred: pat.pred.clone(), args: tuple.clone() });
                go_on = self.run(idx + 1);
                self.used.pop();
            }
            for k in added {
                self.subst.remove(&k);
            }
            if !go_on {
                return false;
            }
        }
        true
    }
}

pub fn run_datalog(spec: &DatalogSpec) -> Result<DatalogResult, String> {
    let given = spec.facts.iter().map(|f| parse_atom(f)).collect::<Result<Vec<_>, _>>()?;
    let mut rules = spec.rules.iter().map(|r| parse_rule(r)).collect::<Result<Vec<_>, _>>()?;
    let mut query = parse_atom(&spec.query)?;

    // A fact is about definite things, so a capital in a fact is a name (Ana), not a
    // variable. The same word can't be both, and a name nobody mentioned can't be a
    // variable either: `can(Bob, delete)` used to be "proved" by `can(Ana, delete)`.
    let mut names = BTreeSet::new();
    for (atom, raw) in given.iter().zip(&spec.facts) {
        if let Some(unknown) = atom.args.iter().find(|a| a.starts_with('?') || *a == "_") {
            return Err(format!("Fact '{raw}' has '{unknown}'. A fact needs a definite name there."));
        }
        names.extend(atom.args.iter().filter(|a| is_var(a)).cloned());
    }
    for r in &rules {
        for arg in r.body.iter().chain([&r.head]).flat_map(|atom| &atom.args) {
            if names.contains(arg) {
                return Err(format!(
                    "'{arg}' is a name in the facts and reads as a variable in the rule '{}'. Write names in lower case and variables as X, Y, Z.",
                    r.raw
                ));
            }
        }
    }
    let shown_query = query.fmt_str();
    for (i, arg) in query.args.iter_mut().enumerate() {
        if arg == "?" || arg == "_" {
            *arg = format!("?any{i}");
        } else if is_var(arg) && !arg.starts_with('?') && !names.contains(arg) && !is_short_var(arg) {
            return Err(format!(
                "'{arg}' in the query is not in any fact. If it is a name, write it in lower case ({}); if it is what you are looking for, write ?.",
                arg.to_lowercase()
            ));
        }
    }

    let mut defined: BTreeSet<(String, usize)> = given.iter().map(|a| (a.pred.clone(), a.args.len())).collect();
    defined.extend(rules.iter().map(|r| (r.head.pred.clone(), r.head.args.len())));
    let missing: BTreeSet<String> = rules
        .iter()
        .flat_map(|r| &r.body)
        .chain([&query])
        .filter(|a| !defined.contains(&(a.pred.clone(), a.args.len())))
        .map(|a| format!("{} with {} argument(s)", a.pred, a.args.len()))
        .collect();

    let mut facts = Facts::new();
    let mut total = 0usize;
    for atom in given {
        total += usize::from(facts.entry((atom.pred, atom.args.len())).or_default().insert(atom.args));
    }
    if total > MAX_FACTS {
        return Err(format!("Datalog supports up to {MAX_FACTS} facts."));
    }

    let mut trace: Vec<ProofStep> = Vec::new();
    let mut iterations = 0usize;
    let mut steps = 0usize;
    let mut complete = true;

    // Least fixed-point evaluation: it ends when a round adds nothing.
    rules.retain(|r| r.body.iter().all(|a| defined.contains(&(a.pred.clone(), a.args.len()))));
    while complete {
        iterations += 1;
        let mut round: BTreeMap<Atom, ProofStep> = BTreeMap::new();
        for r in &rules {
            let mut join = Join { rule: r, facts: &facts, subst: BTreeMap::new(), used: Vec::new(), fresh: BTreeMap::new(), steps: &mut steps };
            complete &= join.run(0);
            for (atom, from) in join.fresh {
                let step = ProofStep {
                    fact: atom.fmt_str(),
                    via_rule: r.raw.clone(),
                    from_facts: from.iter().map(Atom::fmt_str).collect(),
                };
                round.entry(atom).or_insert(step);
            }
            if !complete {
                break;
            }
        }
        if round.is_empty() {
            break;
        }
        for (atom, step) in round {
            facts.entry((atom.pred, atom.args.len())).or_default().insert(atom.args);
            trace.push(step);
            total += 1;
        }
        complete &= total <= MAX_FACTS;
    }

    let mut matches = Vec::new();
    for tuple in facts.get(&(query.pred.clone(), query.args.len())).into_iter().flatten() {
        let mut bound: BTreeMap<&str, &str> = BTreeMap::new();
        let fits = query.args.iter().zip(tuple).all(|(qa, fa)| {
            if is_var(qa) && !names.contains(qa) {
                *bound.entry(qa).or_insert(fa) == fa
            } else {
                qa == fa
            }
        });
        if fits {
            matches.push(Atom { pred: query.pred.clone(), args: tuple.clone() }.fmt_str());
        }
    }

    let proved = !matches.is_empty();
    let hint = if missing.is_empty() {
        String::new()
    } else {
        format!(" No fact or rule gives: {}. Check the names.", missing.into_iter().collect::<Vec<_>>().join(", "))
    };
    let (verdict, summary) = if proved && complete {
        ("PROVED", format!("Query '{shown_query}' PROVED with {} exact match(es) in {iterations} fixed-point iteration(s).", matches.len()))
    } else if proved {
        ("PROVED", format!("Query '{shown_query}' PROVED with {} match(es). The work limit was reached, so there may be more.", matches.len()))
    } else if complete {
        ("NOT_DERIVED", format!("Query '{shown_query}' is NOT derivable from the given facts and rules.{hint}"))
    } else {
        ("UNKNOWN (TIMEOUT)", format!("The work limit was reached before deriving everything, so '{shown_query}' is UNKNOWN, not refuted."))
    };
    Ok(DatalogResult {
        verdict: verdict.into(),
        is_proved: proved,
        query: shown_query,
        summary,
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
