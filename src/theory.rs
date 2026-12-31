//! Exact Axiomatic Theory Structuring, Consistency & Minimal Unsatisfiable Core (MUS) Prover.
//!
//! Validates a structured formal theory (`axioms`, `lemmas`, `theorems`):
//! 1. Verifies global consistency of the axiom set (extracting a witness model if consistent,
//!    or a Minimal Unsatisfiable Subset [MUS] pinning down the exact clashing axioms if inconsistent).
//! 2. Detects redundant axioms implied by the remaining axioms.
//! 3. Proves each lemma and theorem cumulatively (`Axioms + previously proved lemmas |- target`),
//!    returning an exact counterexample model whenever any step fails.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use crate::prop::{check_spelling, collect_vars, join_all, parse_formula, solve_sat, Formula, SatStatus};

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NamedStatement {
    pub id: String,
    pub statement: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TheorySpec {
    pub axioms: Vec<NamedStatement>,
    #[serde(default)]
    pub lemmas: Vec<NamedStatement>,
    #[serde(default)]
    pub theorems: Vec<NamedStatement>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TheoryStepReport {
    pub id: String,
    pub role: String, // "lemma" | "theorem"
    pub statement: String,
    pub status: String, // "PROVED" | "REFUTED" | "UNKNOWN_TIMEOUT"
    pub dpll_steps: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub counterexample: Option<BTreeMap<String, bool>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TheoryResult {
    pub verdict: String, // "THEORY_VERIFIED" | "THEOREM_REFUTED" | "INCONSISTENT_AXIOMS" | "UNKNOWN_TIMEOUT"
    pub is_proved: bool,
    pub axioms_consistent: bool,
    pub axiom_count: usize,
    pub proved_count: usize,
    pub total_goals: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub consistency_model: Option<BTreeMap<String, bool>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub minimal_unsat_core: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub redundant_axioms: Vec<String>,
    pub steps: Vec<TheoryStepReport>,
    pub summary: String,
}

fn conjoin(formulas: &[Formula]) -> Formula {
    if formulas.is_empty() {
        return Formula::Const(true);
    }
    join_all(formulas.to_vec(), Formula::And)
}

fn vars_of(formulas: &[Formula]) -> Vec<String> {
    let mut set = BTreeSet::new();
    for f in formulas {
        collect_vars(f, &mut set);
    }
    set.into_iter().collect()
}

/// Deletion-based Minimal Unsatisfiable Subset (MUS) extractor.
/// Given an unsatisfiable list of `(id, formula)`, removes every non-essential axiom
/// until removing ANY remaining axiom makes the subset satisfiable.
/// The flag is false when a check ran out of budget, so the core may not be minimal.
fn extract_mus(items: &[(String, Formula)]) -> (Vec<String>, bool) {
    let mut minimal = true;
    let mut active: Vec<bool> = vec![true; items.len()];
    for i in 0..items.len() {
        active[i] = false;
        let subset: Vec<Formula> = items
            .iter()
            .enumerate()
            .filter(|(idx, _)| active[*idx])
            .map(|(_, (_, f))| f.clone())
            .collect();
        if subset.is_empty() {
            active[i] = true;
            continue;
        }
        let vars = vars_of(&subset);
        let conj = conjoin(&subset);
        let (st, _) = solve_sat(&conj, &vars);
        minimal &= !matches!(st, SatStatus::UnknownTimeout);
        if !matches!(st, SatStatus::Unsat) {
            // Removing item i broke unsatisfiability (or timed out) -> item i is essential!
            active[i] = true;
        }
    }
    let core = items
        .iter()
        .enumerate()
        .filter(|(idx, _)| active[*idx])
        .map(|(_, (id, _))| id.clone())
        .collect();
    (core, minimal)
}

pub fn verify_theory(spec: &TheorySpec) -> Result<TheoryResult, String> {
    if spec.axioms.is_empty() {
        return Err("Theory requires at least 1 axiom.".into());
    }
    if spec.axioms.len() > 64 {
        return Err("Theory supports up to 64 axioms.".into());
    }
    if spec.lemmas.len() + spec.theorems.len() > 64 {
        return Err("Theory supports up to 64 combined lemmas and theorems.".into());
    }

    let mut parsed_axioms: Vec<(String, Formula)> = Vec::with_capacity(spec.axioms.len());
    for ax in &spec.axioms {
        let f = parse_formula(&ax.statement)
            .map_err(|e| format!("Axiom '{}' parse error: {e}", ax.id))?;
        parsed_axioms.push((ax.id.clone(), f));
    }

    let axiom_formulas: Vec<Formula> = parsed_axioms.iter().map(|(_, f)| f.clone()).collect();
    let ax_vars = vars_of(&axiom_formulas);
    let ax_conj = conjoin(&axiom_formulas);

    // Read the goals now, so that a mistake in them is said before anything is answered.
    let mut all_vars: BTreeSet<String> = ax_vars.iter().cloned().collect();
    for goal in spec.lemmas.iter().chain(&spec.theorems) {
        let f = parse_formula(&goal.statement).map_err(|e| format!("Goal '{}' parse error: {e}", goal.id))?;
        collect_vars(&f, &mut all_vars);
    }
    check_spelling(&all_vars, "variables")?;
    let loose: Vec<&str> = all_vars.iter().filter(|v| !ax_vars.contains(v)).map(String::as_str).collect();
    let hint = if loose.is_empty() { String::new() } else { format!(" No axiom mentions: {}. Check the names.", loose.join(", ")) };

    // Step 1: Global consistency check of axioms
    let (cons_status, _) = solve_sat(&ax_conj, &ax_vars);
    match cons_status {
        SatStatus::Unsat => {
            let (mus, minimal) = extract_mus(&parsed_axioms);
            return Ok(TheoryResult {
                verdict: "INCONSISTENT_AXIOMS".into(),
                is_proved: false,
                axioms_consistent: false,
                axiom_count: parsed_axioms.len(),
                proved_count: 0,
                total_goals: spec.lemmas.len() + spec.theorems.len(),
                consistency_model: None,
                minimal_unsat_core: mus.clone(),
                redundant_axioms: Vec::new(),
                steps: Vec::new(),
                summary: format!(
                    "Axiom set is CONTRADICTORY (UNSAT). {}: [{}].",
                    if minimal { "Minimal Unsatisfiable Core (MUS)" } else { "Unsatisfiable core (NOT proved minimal, work limit reached)" },
                    mus.join(", ")
                ),
            });
        }
        SatStatus::UnknownTimeout => {
            return Ok(TheoryResult {
                verdict: "UNKNOWN_TIMEOUT".into(),
                is_proved: false,
                axioms_consistent: false,
                axiom_count: parsed_axioms.len(),
                proved_count: 0,
                total_goals: spec.lemmas.len() + spec.theorems.len(),
                consistency_model: None,
                minimal_unsat_core: Vec::new(),
                redundant_axioms: Vec::new(),
                steps: Vec::new(),
                summary: "Axiom consistency check hit DPLL step budget (UNKNOWN).".into(),
            });
        }
        SatStatus::Sat(witness_model) => {
            // Detect redundant axioms: A_i is redundant if (A \ {A_i}) && !A_i is UNSAT
            let mut redundant = Vec::new();
            if parsed_axioms.len() > 1 {
                for i in 0..parsed_axioms.len() {
                    let mut others: Vec<Formula> = parsed_axioms
                        .iter()
                        .enumerate()
                        .filter(|(idx, _)| *idx != i)
                        .map(|(_, (_, f))| f.clone())
                        .collect();
                    let neg_i = Formula::Not(Box::new(parsed_axioms[i].1.clone()));
                    others.push(neg_i);
                    let v = vars_of(&others);
                    let (st, _) = solve_sat(&conjoin(&others), &v);
                    if matches!(st, SatStatus::Unsat) {
                        redundant.push(parsed_axioms[i].0.clone());
                    }
                }
            }

            // Step 2: Cumulative proof chain (Axioms + proved lemmas |- next goal)
            let mut knowledge = axiom_formulas;
            let mut steps = Vec::new();
            let mut proved_count = 0usize;
            let mut any_refuted = false;
            let mut any_timeout = false;

            let goals: Vec<(&str, &NamedStatement)> = spec
                .lemmas
                .iter()
                .map(|s| ("lemma", s))
                .chain(spec.theorems.iter().map(|s| ("theorem", s)))
                .collect();

            for (role, item) in &goals {
                let target = parse_formula(&item.statement)
                    .map_err(|e| format!("{role} '{}' parse error: {e}", item.id))?;
                let mut refutation_list = knowledge.clone();
                refutation_list.push(Formula::Not(Box::new(target.clone())));
                let v = vars_of(&refutation_list);
                let (st, dpll_steps) = solve_sat(&conjoin(&refutation_list), &v);
                match st {
                    SatStatus::Unsat => {
                        proved_count += 1;
                        if *role == "lemma" {
                            knowledge.push(target);
                        }
                        steps.push(TheoryStepReport {
                            id: item.id.clone(),
                            role: (*role).into(),
                            statement: item.statement.clone(),
                            status: "PROVED".into(),
                            dpll_steps,
                            counterexample: None,
                        });
                    }
                    SatStatus::Sat(cex) => {
                        any_refuted = true;
                        steps.push(TheoryStepReport {
                            id: item.id.clone(),
                            role: (*role).into(),
                            statement: item.statement.clone(),
                            status: "REFUTED".into(),
                            dpll_steps,
                            counterexample: Some(cex),
                        });
                    }
                    SatStatus::UnknownTimeout => {
                        any_timeout = true;
                        steps.push(TheoryStepReport {
                            id: item.id.clone(),
                            role: (*role).into(),
                            statement: item.statement.clone(),
                            status: "UNKNOWN_TIMEOUT".into(),
                            dpll_steps,
                            counterexample: None,
                        });
                    }
                }
            }

            let total_goals = goals.len();
            let (verdict, is_proved, summary) = if any_refuted {
                (
                    "THEOREM_REFUTED",
                    false,
                    format!(
                        "Axioms are consistent, but {}/{} goals FAILED with exact counterexamples.{hint}",
                        total_goals - proved_count,
                        total_goals
                    ),
                )
            } else if any_timeout {
                (
                    "UNKNOWN_TIMEOUT",
                    false,
                    format!(
                        "Axioms consistent; proved {proved_count}/{total_goals} goals before hitting DPLL step budget."
                    ),
                )
            } else {
                let red_note = if redundant.is_empty() {
                    "0 redundant axioms".into()
                } else {
                    format!("redundant axioms: [{}]", redundant.join(", "))
                };
                (
                    "THEORY_VERIFIED",
                    true,
                    if total_goals == 0 {
                        format!("Axioms are CONSISTENT; no lemma or theorem was given to prove ({red_note}).")
                    } else {
                        format!("Theory CONSISTENT and 100% VERIFIED ({proved_count}/{total_goals} lemmas/theorems proved; {red_note}).")
                    },
                )
            };

            Ok(TheoryResult {
                verdict: verdict.into(),
                is_proved,
                axioms_consistent: true,
                axiom_count: parsed_axioms.len(),
                proved_count,
                total_goals,
                consistency_model: Some(witness_model),
                minimal_unsat_core: Vec::new(),
                redundant_axioms: redundant,
                steps,
                summary,
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_theory_verified_and_redundancy() {
        let spec = TheorySpec {
            axioms: vec![
                NamedStatement { id: "A1".into(), statement: "consensus -> signed".into() },
                NamedStatement { id: "A2".into(), statement: "signed -> audited".into() },
                NamedStatement { id: "A3".into(), statement: "audited -> safe".into() },
                NamedStatement { id: "A4_REDUNDANT".into(), statement: "consensus -> audited".into() },
            ],
            lemmas: vec![
                NamedStatement { id: "L1".into(), statement: "consensus -> audited".into() },
            ],
            theorems: vec![
                NamedStatement { id: "T1".into(), statement: "consensus -> safe".into() },
                NamedStatement { id: "T2".into(), statement: "!safe -> !consensus".into() },
            ],
        };
        let res = verify_theory(&spec).unwrap();
        assert!(res.is_proved);
        assert_eq!(res.verdict, "THEORY_VERIFIED");
        assert!(res.axioms_consistent);
        assert_eq!(res.proved_count, 3);
        assert!(res.redundant_axioms.contains(&"A4_REDUNDANT".to_string()));
    }

    #[test]
    fn test_theory_inconsistent_extracts_exact_mus() {
        let spec = TheorySpec {
            axioms: vec![
                NamedStatement { id: "A1_UNRELATED".into(), statement: "x || y".into() },
                NamedStatement { id: "A2".into(), statement: "p -> q".into() },
                NamedStatement { id: "A3".into(), statement: "q -> r".into() },
                NamedStatement { id: "A4".into(), statement: "p && !r".into() },
                NamedStatement { id: "A5_UNRELATED".into(), statement: "z -> w".into() },
            ],
            lemmas: vec![],
            theorems: vec![NamedStatement { id: "T1".into(), statement: "anything".into() }],
        };
        let res = verify_theory(&spec).unwrap();
        assert!(!res.is_proved);
        assert_eq!(res.verdict, "INCONSISTENT_AXIOMS");
        assert_eq!(res.minimal_unsat_core, vec!["A2", "A3", "A4"]);
    }
}
