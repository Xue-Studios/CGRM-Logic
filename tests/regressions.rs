//! Requests that used to get a wrong answer with full confidence, crash or never end.
//! They go in as JSON because that is what a language model sends.

use cgrm_logic::{solve_logic, LogicOutcome, LogicReport, LogicSpec};
use serde_json::Value;

fn ask(json: &str) -> Result<LogicReport, String> {
    let spec: LogicSpec = serde_json::from_str(json).map_err(|e| e.to_string())?;
    solve_logic(&spec)
}

fn verdict(json: &str) -> String {
    ask(json).unwrap_or_else(|e| panic!("{json}\n{e}")).verdict
}

fn rejects(json: &str, word: &str) {
    let e = ask(json).map(|r| r.verdict).expect_err(json);
    assert!(e.contains(word), "{json}\nerror was: {e}");
}

fn deduce(facts: &[&str], rules: &[&str], query: &str) -> String {
    format!(r#"{{"kind":"deduce","datalog":{{"facts":{facts:?},"rules":{rules:?},"query":{query:?}}}}}"#)
}

fn program(inputs: &str, requires: &str, code: &str, ensures: &str) -> String {
    format!(r#"{{"kind":"hoare","hoare":{{"inputs":[{inputs}],"requires":[{requires}],"program":{code:?},"ensures":[{ensures:?}]}}}}"#)
}

#[test]
fn a_name_in_capitals_is_not_a_wildcard() {
    rejects(&deduce(&["can(Ana, delete)"], &[], "can(Bob, delete)"), "Bob");
    rejects(&deduce(&["can(ana, delete)"], &[], "can(Bob, delete)"), "Bob");
    assert_eq!(verdict(&deduce(&["can(Ana, delete)", "can(Bob, read)"], &[], "can(Bob, delete)")), "NOT_DERIVED");
    let path = ["path(X, Y) :- edge(X, Y)", "path(X, Z) :- path(X, Y), edge(Y, Z)"];
    assert_eq!(verdict(&deduce(&["edge(A, B)", "edge(B, C)"], &path, "path(A, C)")), "PROVED");
    assert_eq!(verdict(&deduce(&["edge(A, B)", "edge(B, C)"], &path, "path(C, A)")), "NOT_DERIVED");
    rejects(&deduce(&["edge(A, B)"], &["path(A, B) :- edge(A, B)"], "path(A, B)"), "lower case");
    assert_eq!(verdict(&deduce(&["edge(a, b)"], &path, "path(a, X)")), "PROVED");
}

#[test]
fn a_long_chain_is_followed_to_the_end() {
    let facts: Vec<String> = (0..100).map(|i| format!("edge(n{i}, n{})", i + 1)).collect();
    let facts: Vec<&str> = facts.iter().map(String::as_str).collect();
    let rules = ["path(X, Y) :- edge(X, Y)", "path(X, Z) :- path(X, Y), edge(Y, Z)"];
    assert_eq!(verdict(&deduce(&facts, &rules, "path(n0, n100)")), "PROVED");
    assert_eq!(verdict(&deduce(&facts, &rules, "path(n100, n0)")), "NOT_DERIVED");
}

#[test]
fn a_datalog_limit_is_unknown_and_never_not_derived() {
    let facts: Vec<String> = (0..200).map(|i| format!("p(a{i})")).collect();
    let facts: Vec<&str> = facts.iter().map(String::as_str).collect();
    let rules = ["q(X, Y, Z) :- p(X), p(Y), p(Z)", "last(X) :- q(X, X, X), q(X, X, X)"];
    assert_eq!(verdict(&deduce(&facts, &rules, "last(a199)")), "UNKNOWN (TIMEOUT)");
}

#[test]
fn datalog_says_what_it_does_not_support() {
    let facts = ["user(ana)", "blocked(luis)"];
    rejects(&deduce(&facts, &["ok(X) :- user(X), not blocked(X)"], "ok(ana)"), "negation");
    rejects(&deduce(&facts, &["ok(X) :- user(X), !blocked(X)"], "ok(ana)"), "negation");
    rejects(&deduce(&facts, &["p(X) :- user(X); blocked(X)"], "p(ana)"), "one rule for each case");
    rejects(&deduce(&facts, &["p(X, Y) :- user(X), blocked(Y), X != Y"], "p(ana, luis)"), "!=");
    rejects(&deduce(&facts, &["likes(X, Y) :- user(X)"], "likes(ana, ?)"), "'Y'");
    let r = ask(&deduce(&facts, &["p(X) :- usr(X)"], "p(ana)")).unwrap();
    let LogicOutcome::Datalog(d) = r.outcome else { panic!() };
    assert!(d.summary.contains("usr"), "{}", d.summary);
}

#[test]
fn each_unknown_in_a_rule_stands_alone() {
    assert_eq!(verdict(&deduce(&["q(a, b)", "r(c, a)"], &["p(X) :- q(X, ?), r(?, X)"], "p(a)")), "PROVED");
    assert_eq!(verdict(&deduce(&["parent(ana, luis)"], &["is_parent(X) :- parent(X, _)"], "is_parent(ana)")), "PROVED");
}

#[test]
fn one_requested_solution_is_not_a_unique_one() {
    let two = r#"{"kind":"csp","csp":{"variables":[{"name":"A","domain":[1,2,3]}],"max_solutions":1}}"#;
    let r = ask(two).unwrap();
    assert_eq!(r.verdict, "SAT");
    let LogicOutcome::Csp(c) = r.outcome else { panic!() };
    assert_eq!(c.solutions_found, 1);
    let one = r#"{"kind":"csp","csp":{"variables":[{"name":"A","domain":[1,2,3]}],"constraints":["A > 2"],"max_solutions":1}}"#;
    assert_eq!(verdict(one), "UNIQUE_SOLUTION");
    let repeated = r#"{"kind":"csp","csp":{"variables":[{"name":"A","domain":[7,7]}]}}"#;
    assert_eq!(verdict(repeated), "UNIQUE_SOLUTION");
}

#[test]
fn csp_numbers_are_exact_or_refused() {
    let v = |d: &str, c: &str| format!(r#"{{"kind":"csp","csp":{{"variables":[{{"name":"A","domain":[{d}]}}],"constraints":["{c}"]}}}}"#);
    assert_eq!(verdict(&v("4000000000", "A * A * A == A * A * A * 2")), "UNSAT");
    assert_eq!(verdict(&v("-9223372036854775808", "abs(A) > 0")), "UNIQUE_SOLUTION");
    rejects(&v("9000000000000000000", "A * A * A * A == 1"), "too large");
    rejects(&v("1", "A < 99999999999999999999"), "too large");
}

#[test]
fn a_misspelt_field_is_an_error() {
    rejects(r#"{"kind":"csp","csp":{"variables":[{"name":"A","domain":[1,2]}],"constraint":["A == 2"]}}"#, "constraint");
    rejects(r#"{"kind":"entails","premise":["a"],"premises":["b"],"conclusion":"b"}"#, "premise");
    rejects(r#"{"kind":"csp","csp":{"variables":[{"name":"A","domain":[1]},{"name":"A","domain":[2]}]}}"#, "twice");
}

#[test]
fn operators_bind_as_in_code() {
    let same = |a: &str, b: &str| verdict(&format!(r#"{{"kind":"equivalent","lhs":"{a}","rhs":"{b}"}}"#));
    for (a, b) in [
        ("a != b || c", "(a != b) || c"),
        ("a == true && b", "a && b"),
        ("a && b == c", "a && (b == c)"),
        ("a ^ b && c", "(a ^ b) && c"),
        ("a ^ b == c", "a ^ (b == c)"),
        ("a <-> b || c", "a <-> (b || c)"),
        ("a -> b -> c", "a -> (b -> c)"),
    ] {
        assert_eq!(same(a, b), "EQUIVALENT", "{a}  /  {b}");
    }
    assert_eq!(same("a != b || c", "a != (b || c)"), "NOT_EQUIVALENT");
}

#[test]
fn a_table_that_was_not_built_has_no_count() {
    let r = ask(r#"{"kind":"sat","formula":"a&&b&&c&&d&&e&&f&&g"}"#).unwrap();
    let v: Value = serde_json::to_value(&r).unwrap();
    assert_eq!(v["verdict"], "SAT");
    assert_eq!(v["outcome"]["data"]["total_rows"], 128);
    assert!(v["outcome"]["data"].get("satisfying_rows").is_none());
}

#[test]
fn the_graph_answers_what_was_asked() {
    let g = |edges: &str, extra: &str| ask(&format!(r#"{{"kind":"graph","graph":{{"nodes":["A","B","C"],"edges":[{edges}]{extra}}}}}"#));
    let e = |a: &str, b: &str, w: f64| format!(r#"{{"from":"{a}","to":"{b}","weight":{w}}}"#);
    let ends = r#","start":"A","end":"C""#;
    let round = [e("A", "B", 1.0), e("B", "A", 1.0), e("B", "C", 1.0)].join(",");
    let r = g(&round, ends).unwrap();
    assert_eq!((r.verdict.as_str(), r.is_proved), ("SHORTEST_PATH", true));
    assert_eq!(g(&round, "").unwrap().verdict, "CYCLE_DETECTED");
    assert_eq!(g(&e("A", "B", 1.0), ends).unwrap().verdict, "NO_PATH");
    assert_eq!(g(&e("A", "B", 1.0), r#","start":"A","end":"C","directed":false"#).unwrap().verdict, "NO_PATH");
    assert!(g(&round, r#","start":"A""#).unwrap_err().contains("end"));
    let LogicOutcome::Graph(d) = g(&[e("A", "B", 0.0001), e("B", "C", 0.0002)].join(","), ends).unwrap().outcome else { panic!() };
    assert_eq!(d.shortest_distance, Some(0.0003));
}

#[test]
fn a_long_loop_is_not_a_bug() {
    let sum = "let i = 0; let s = 0; while (i < n) { i = i + 1; s = s + i; } return s;";
    let n = |max: i64| format!(r#"{{"name":"n","min":0,"max":{max}}}"#);
    assert_eq!(verdict(&program(&n(200), "", sum, "result == n * (n + 1) / 2")), "UNKNOWN_LOOP_LIMIT");
    assert_eq!(verdict(&program(&n(100), "", sum, "result == n * (n + 1) / 2")), "VERIFIED");
    assert_eq!(verdict(&program(&n(200), "", sum, "result < 50")), "BUG_FOUND");
}

#[test]
fn a_loop_that_repeats_its_state_never_ends() {
    let x = r#"{"name":"x","min":0,"max":3}"#;
    let r = ask(&program(x, "", "while (x == 2) { let y = 1; } return x;", "result == x")).unwrap();
    let LogicOutcome::Hoare(h) = r.outcome else { panic!() };
    assert_eq!(h.counterexample.unwrap().kind, "NON_TERMINATION");
}

#[test]
fn a_precondition_is_never_skipped_in_silence() {
    let x = r#"{"name":"x","min":-5,"max":5}"#;
    rejects(&program(x, r#""x <= 0 || y > 3""#, "return x;", "result <= 0"), "'y'");
    rejects(&program(x, r#""10 / x > 1""#, "return x;", "result > 0"), "Precondition".to_lowercase().as_str());
    assert_eq!(verdict(&program(x, r#""x != 0 && 10 / x > 1""#, "return x;", "result > 0")), "VERIFIED");
    let big = r#"{"name":"x","min":0,"max":2000},{"name":"y","min":0,"max":2000}"#;
    assert_eq!(verdict(&program(big, r#""x * y == 77""#, "return x * y;", "result == 77")), "UNKNOWN_SPACE_EXCEEDED");
    assert_eq!(verdict(&program(x, r#""x > 9""#, "return x;", "result == x")), "VACUOUS_PRECONDITION");
}

#[test]
fn heavy_or_huge_requests_end_with_an_answer() {
    let all = r#"{"name":"x","min":-9223372036854775808,"max":9223372036854775807}"#;
    rejects(&program(all, "", "return x;", "result == x"), "2000");
    let nested = "let i=0; let s=0; while (i < 120) { let j=0; while (j < 120) { j=j+1; s=s+1; } i=i+1; } return s;";
    let ab = r#"{"name":"a","min":0,"max":400},{"name":"b","min":0,"max":400}"#;
    assert_eq!(verdict(&program(ab, "", nested, "result == 14400")), "UNKNOWN_SPACE_EXCEEDED");
    let deep = format!("{}A{} == 1", "(".repeat(50_000), ")".repeat(50_000));
    rejects(&format!(r#"{{"kind":"csp","csp":{{"variables":[{{"name":"A","domain":[1]}}],"constraints":["{deep}"]}}}}"#), "too long");
    rejects(&format!(r#"{{"kind":"sat","formula":"{}"}}"#, vec!["a"; 5000].join("^")), "depth");
    rejects(&format!(r#"{{"kind":"sat","formula":"{}"}}"#, vec!["a"; 5000].join("->")), "depth");
    assert_eq!(verdict(&format!(r#"{{"kind":"sat","formula":"{}"}}"#, vec!["a"; 8000].join("&&"))), "SAT");
}

/// Small xorshift, so that the test needs no other library and always repeats.
struct Dice(u64);
impl Dice {
    fn roll(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }
}

#[test]
fn random_csp_agrees_with_trying_everything() {
    let mut dice = Dice(20_261_231);
    for _ in 0..200 {
        let ks: Vec<(i64, usize, i64)> = (0..3).map(|_| (dice.roll(5) as i64 - 2, dice.roll(3), dice.roll(9) as i64 - 4)).collect();
        let ops = ["<=", "!=", "=="];
        let names = ["A", "B", "C"];
        let mut count = 0;
        for a in -3i64..=3 {
            for b in -3i64..=3 {
                for c in -3i64..=3 {
                    let v = [a, b, c];
                    count += usize::from(ks.iter().enumerate().all(|(i, &(k, op, r))| {
                        let l = k * v[i] + v[(i + 1) % 3];
                        [l <= r, l != r, l == r][op]
                    }));
                }
            }
        }
        let cons: Vec<String> = ks
            .iter()
            .enumerate()
            .map(|(i, (k, op, r))| format!("({k}) * {} + {} {} {r}", names[i], names[(i + 1) % 3], ops[*op]))
            .collect();
        let vars: Vec<String> = names.iter().map(|n| format!(r#"{{"name":"{n}","domain":[-3,-2,-1,0,1,2,3]}}"#)).collect();
        let want = match count { 0 => "UNSAT", 1 => "UNIQUE_SOLUTION", _ => "SAT" };
        let json = format!(r#"{{"kind":"csp","csp":{{"variables":[{}],"constraints":{cons:?}}}}}"#, vars.join(","));
        assert_eq!(verdict(&json), want, "{json}");
    }
}

#[test]
fn every_answer_has_one_status() {
    use cgrm_logic::Status::{self, *};
    let graph = |edges: &str, extra: &str| {
        format!(r#"{{"kind":"graph","graph":{{"nodes":["a","b","c"],"edges":[{edges}]{extra}}}}}"#)
    };
    let theory = |axioms: &str, goals: &str| {
        let list = |s: &str| s.split(',').filter(|f| !f.is_empty()).enumerate().map(|(i, f)| format!(r#"{{"id":"S{i}","statement":"{f}"}}"#)).collect::<Vec<_>>().join(",");
        format!(r#"{{"kind":"theory","theory":{{"axioms":[{}],"theorems":[{}]}}}}"#, list(axioms), list(goals))
    };
    let csp = |domain: &str, rule: &str| {
        format!(r#"{{"kind":"csp","csp":{{"variables":[{{"name":"A","domain":[{domain}]}}],"constraints":["{rule}"]}}}}"#)
    };
    let (x, ab) = (r#"{"name":"x","min":0,"max":9}"#, r#"{"from":"a","to":"b"}"#);
    let ba = r#"{"from":"a","to":"b"},{"from":"b","to":"a"}"#;
    let to = |n: &str| format!(r#","start":"a","end":"{n}""#);
    let cases: Vec<(String, &str, Status)> = vec![
        (r#"{"kind":"sat","formula":"p"}"#.into(), "SAT", Yes),
        (r#"{"kind":"sat","formula":"p && !p"}"#.into(), "UNSAT", No),
        (r#"{"kind":"tautology","formula":"p || !p"}"#.into(), "PROVED", Yes),
        (r#"{"kind":"tautology","formula":"p"}"#.into(), "REFUTED", No),
        (r#"{"kind":"equivalent","lhs":"p","rhs":"!!p"}"#.into(), "EQUIVALENT", Yes),
        (r#"{"kind":"equivalent","lhs":"p","rhs":"q"}"#.into(), "NOT_EQUIVALENT", No),
        (r#"{"kind":"entails","premises":["p"],"conclusion":"p"}"#.into(), "VALID", Yes),
        (r#"{"kind":"entails","premises":["p"],"conclusion":"q"}"#.into(), "INVALID", No),
        (r#"{"kind":"entails","premises":["p","!p"],"conclusion":"q"}"#.into(), "VACUOUS_EXPLOSION", Contradictory),
        (csp("1,2", "A > 0"), "SAT", Yes),
        (csp("1,2", "A > 1"), "UNIQUE_SOLUTION", Yes),
        (csp("1,2", "A > 2"), "UNSAT", No),
        (deduce(&["p(a)"], &[], "p(a)"), "PROVED", Yes),
        (deduce(&["p(a)"], &[], "p(b)"), "NOT_DERIVED", No),
        (graph(ab, ""), "ACYCLIC_DAG", Yes),
        (graph(ba, ""), "CYCLE_DETECTED", No),
        (graph(ab, &to("b")), "SHORTEST_PATH", Yes),
        (graph(ab, &to("c")), "NO_PATH", No),
        (graph(ab, r#","directed":false"#), "ANALYZED", Undecided),
        (theory("p", "p"), "THEORY_VERIFIED", Yes),
        (theory("p", "q"), "THEOREM_REFUTED", No),
        (theory("p,!p", "q"), "INCONSISTENT_AXIOMS", Contradictory),
        (program(x, "", "return x;", "result == x"), "VERIFIED", Yes),
        (program(x, "", "return x;", "result > x"), "BUG_FOUND", No),
        (program(x, r#""x > 9""#, "return x;", "result == x"), "VACUOUS_PRECONDITION", Contradictory),
        (program(x, "", "let i = 0; while (i < 500) { i = i + 1; } return i;", "result == 500"), "UNKNOWN_LOOP_LIMIT", Undecided),
    ];
    for (json, verdict, status) in cases {
        let r = ask(&json).unwrap_or_else(|e| panic!("{json}\n{e}"));
        assert!(r.verdict.starts_with(verdict), "{json}\ngave {}", r.verdict);
        assert_eq!(r.status, status, "{json}\ngave {}", r.verdict);
    }
    let sent = serde_json::to_value(ask(r#"{"kind":"sat","formula":"p && !p"}"#).unwrap()).unwrap();
    assert_eq!(sent["status"], "no");
}

#[test]
fn a_theory_with_nothing_to_prove_does_not_say_verified() {
    let r = ask(r#"{"kind":"theory","theory":{"axioms":[{"id":"A1","statement":"p"}]}}"#).unwrap();
    let LogicOutcome::Theory(t) = r.outcome else { panic!() };
    assert!(!t.summary.contains("VERIFIED"), "{}", t.summary);
}

/// Second round: requests written in the dialect of another language, which used to get
/// a confident wrong answer. Each one is now either read as meant or refused.
#[test]
fn a_program_in_another_dialect_is_read_as_meant_or_refused() {
    let x = r#"{"name":"x","min":0,"max":9}"#;
    let xy = r#"{"name":"x","min":0,"max":9},{"name":"y","min":0,"max":9}"#;
    // Rust's assert! was read as a negated assert.
    assert_eq!(verdict(&program(x, "", "assert!(x >= 0); return x;", "result == x")), "VERIFIED");
    // Python's `not` covers the whole comparison.
    assert_eq!(verdict(&program(xy, "", "let r = 0; if (not x == y) { r = 1; } return r;", "(x != y) -> result == 1")), "VERIFIED");
    assert_eq!(verdict(&program(x, "", "let r = 0; if (x > 2) && (x < 5) { r = 1; } return r;", "result <= 1")), "VERIFIED");
    // Python's `//` divides; as a comment it hid the rest of the line.
    rejects(&program(x, "", "let q = x // 2\nreturn q", "result == x"), "//");
    assert_eq!(verdict(&program(x, "", "let q = x; // a comment\nreturn q;", "result == x")), "VERIFIED");
    // In Rust and JS the inner `let` is another variable.
    rejects(&program(x, "", "let r = 0; if (x > 5) { let r = 1; } return r;", "result == 0"), "let");
}

#[test]
fn a_mistake_in_the_request_is_not_a_bug_in_the_program() {
    let x = r#"{"name":"x","min":0,"max":9}"#;
    rejects(&program(x, "", "return x;", "reslt == x"), "reslt");
    rejects(&program(x, "", "return x + y;", "result >= x"), "y");
    rejects(&program(x, "", "return pow(x, 2);", "result >= x"), "pow");
    rejects(&program(x, "", "let old_x = 99; return x;", "old_x == 99"), "old_x");
    rejects(&program(x, "", "return x;", "10 / x >= 0"), "x");
}

#[test]
fn names_that_differ_by_a_slip_are_said_and_not_answered() {
    assert_eq!(verdict(&deduce(&["parent(ana, luis)"], &["is_parent(X) :- parent(X, _Y)"], "is_parent(ana)")), "PROVED");
    assert_eq!(verdict(&deduce(&["likes('ana', 'pizza')"], &[], "likes(ana, pizza)")), "PROVED");
    rejects(&deduce(&["member(Ana, devops)"], &[], "member(ana, devops)"), "Ana");
    rejects(&deduce(&["Parent(ana, luis)"], &["anc(X, Y) :- parent(X, Y)"], "anc(ana, luis)"), "Parent");
    rejects(&deduce(&["child(a, m)", "child(b, m)"], &["sib(X, Y) :- child(X, M), child(Y, M), neq(X, Y)"], "sib(a, b)"), "neq");
    rejects(&deduce(&["parent(ana, luis)"], &["anc(X, Y) :- parnt(X, Y)"], "anc(ana, luis)"), "parnt");
    // Two relations that differ in a digit are two relations.
    assert_eq!(verdict(&deduce(&["edge1(a, b)", "edge2(b, c)"], &["p(X, Z) :- edge1(X, Y), edge2(Y, Z)"], "p(a, c)")), "PROVED");
    rejects(r#"{"kind":"entails","premises":["Rain -> Wet","Rain"],"conclusion":"wet"}"#, "wet");
    let r = ask(r#"{"kind":"entails","premises":["rain -> wet","rain"],"conclusion":"weet"}"#).unwrap();
    let LogicOutcome::Prop(p) = r.outcome else { panic!() };
    assert!(p.summary.contains("weet"), "{}", p.summary);
}

#[test]
fn an_ignored_field_or_a_number_as_a_name_is_an_error() {
    rejects(r#"{"kind":"sat","formula":"p","premises":["!p"]}"#, "premises");
    rejects(r#"{"kind":"entails","premises":["p"],"conclusion":"p","formula":"!p"}"#, "formula");
    let csp = |names: [&str; 2], group: &str| {
        let [a, b] = names;
        format!(r#"{{"kind":"csp","csp":{{"variables":[{{"name":"{a}","domain":[1,2]}},{{"name":"{b}","domain":[1,2]}}],"all_different":[[{group}]],"constraints":[]}}}}"#)
    };
    rejects(&csp(["1", "2"], r#""1","2""#), "letter");
    rejects(&csp(["A", "B"], r#""A","A""#), "twice");
    rejects(r#"{"kind":"graph","graph":{"nodes":["a","b","c"],"edges":[{"from":"a","to":"b","weight":1e308},{"from":"b","to":"c","weight":1e308}],"start":"a","end":"c"}}"#, "weights");
}

#[test]
fn a_sheet_can_be_drawn_with_accents_anywhere() {
    let long = "Comprobación de la extensión según las reglas de Íñigo Núñez y su compañía".repeat(3);
    for skip in 0..4 {
        let name: String = "ñ".repeat(20 + skip);
        for json in [
            format!(r#"{{"title":"{}","kind":"sat","formula":"{name} && !{name}"}}"#, &long.chars().skip(skip).collect::<String>()),
            format!(r#"{{"kind":"deduce","datalog":{{"facts":["{name}({name}, {name})"],"rules":["{name}2(X) :- {name}(X, Y)"],"query":"{name}2(?)"}}}}"#),
            format!(r#"{{"kind":"graph","graph":{{"nodes":["{name}","b"],"edges":[{{"from":"{name}","to":"b"}}]}}}}"#),
        ] {
            let spec = serde_json::from_str(&json).unwrap();
            if let Ok(report) = solve_logic(&spec) {
                cgrm_logic::render_proof_sheet_png(&spec, &report).unwrap();
            }
        }
    }
}
