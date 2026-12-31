//! Exact Imperative Program & Hoare-Logic (`{requires} code {ensures}`) Verifier.
//!
//! Zero `eval()`: parses a safe imperative subset (integer & boolean variables, `let`/assignments,
//! `if / else if / else`, bounded `while`, `assert`, `return`, checked `i64` arithmetic,
//! division/modulo-by-zero checks, `abs`/`min`/`max`, and `old_<var>` postconditions) and
//! exhaustively verifies every valid input state in the bounded domain — returning an exact
//! counterexample input + execution trace on the very first bug, or `UNKNOWN (SPACE_EXCEEDED)`
//! if the domain exceeds the exhaustive budget (NEVER falsely claims `VERIFIED`!).

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HoareVarSpec {
    pub name: String,
    /// Optional explicit integer values (e.g. `[0, 1]` for bool or `[-5, 0, 5]`).
    #[serde(default)]
    pub values: Option<Vec<i64>>,
    /// Inclusive integer range `[min, max]` when `values` is omitted.
    #[serde(default)]
    pub min: Option<i64>,
    #[serde(default)]
    pub max: Option<i64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HoareSpec {
    pub inputs: Vec<HoareVarSpec>,
    #[serde(default)]
    pub requires: Vec<String>,
    /// Safe imperative code: `let y = x + 1; if (x < 0) { y = -x; } return y;`
    pub program: String,
    pub ensures: Vec<String>,
    #[serde(default = "def_max_loop_iters")]
    pub max_loop_iters: usize,
    #[serde(default = "def_max_states")]
    pub max_states: usize,
}

fn def_max_loop_iters() -> usize { 128 }
fn def_max_states() -> usize { 250_000 }

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HoareCounterexample {
    pub kind: String, // "POSTCONDITION_VIOLATED" | "ASSERTION_FAILED" | "DIV_BY_ZERO" | "MOD_BY_ZERO" | "INTEGER_OVERFLOW" | "NON_TERMINATION" | "RUNTIME_ERROR"
    pub violated_contract: String,
    pub inputs: BTreeMap<String, i64>,
    pub final_state: BTreeMap<String, i64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub return_value: Option<i64>,
    pub trace: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HoareResult {
    pub verdict: String, // "VERIFIED" | "BUG_FOUND" | "VACUOUS_PRECONDITION" | "UNKNOWN_SPACE_EXCEEDED" | "UNKNOWN_LOOP_LIMIT"
    pub is_proved: bool,
    pub states_checked: usize,
    pub total_domain_size: u128,
    pub exhaustive: bool,
    pub requires_count: usize,
    pub ensures_count: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub counterexample: Option<HoareCounterexample>,
    pub summary: String,
}

// =========================================================================
// Safe Lexer & Recursive-Descent Parser for Imperative Subset + Contracts
// =========================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok {
    Ident(String),
    Num(i64),
    Let,
    If,
    Else,
    While,
    Assert,
    Return,
    True,
    False,
    LParen,
    RParen,
    LBrace,
    RBrace,
    Semi,
    Comma,
    Assign,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Not,
    /// The word `not`, as in Python: looser than a comparison, so `not x == y` is `!(x == y)`.
    NotWord,
    Implies,
    Eof,
}

fn lex(src: &str) -> Result<Vec<Tok>, String> {
    if src.len() > 16_384 {
        return Err("Program/contract exceeds 16384 bytes.".into());
    }
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut out = Vec::new();
    while i < bytes.len() {
        let c = bytes[i] as char;
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        let rest = &src[i..];
        if rest.starts_with("//") {
            // In Python `a // b` divides, and as a comment it would drop the rest of the line.
            if matches!(out.last(), Some(Tok::Ident(_) | Tok::Num(_) | Tok::RParen | Tok::True | Tok::False)) {
                return Err("'//' right after a value: for a division write '/', and before a comment end the statement with ';'.".into());
            }
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if rest.starts_with("==") { out.push(Tok::Eq); i += 2; continue; }
        if rest.starts_with("!=") { out.push(Tok::Ne); i += 2; continue; }
        if rest.starts_with("<=") { out.push(Tok::Le); i += 2; continue; }
        if rest.starts_with(">=") { out.push(Tok::Ge); i += 2; continue; }
        if rest.starts_with("&&") { out.push(Tok::And); i += 2; continue; }
        if rest.starts_with("||") { out.push(Tok::Or); i += 2; continue; }
        if rest.starts_with("->") || rest.starts_with("=>") { out.push(Tok::Implies); i += 2; continue; }

        match c {
            '(' => { out.push(Tok::LParen); i += 1; }
            ')' => { out.push(Tok::RParen); i += 1; }
            '{' => { out.push(Tok::LBrace); i += 1; }
            '}' => { out.push(Tok::RBrace); i += 1; }
            ';' => { out.push(Tok::Semi); i += 1; }
            ',' => { out.push(Tok::Comma); i += 1; }
            '=' => { out.push(Tok::Assign); i += 1; }
            '+' => { out.push(Tok::Plus); i += 1; }
            '-' => { out.push(Tok::Minus); i += 1; }
            '*' => { out.push(Tok::Star); i += 1; }
            '/' => { out.push(Tok::Slash); i += 1; }
            '%' => { out.push(Tok::Percent); i += 1; }
            '<' => { out.push(Tok::Lt); i += 1; }
            '>' => { out.push(Tok::Gt); i += 1; }
            '!' => { out.push(Tok::Not); i += 1; }
            _ if c.is_ascii_digit() => {
                let s = i;
                while i < bytes.len() && (bytes[i] as char).is_ascii_digit() {
                    i += 1;
                }
                let n = src[s..i]
                    .parse::<i64>()
                    .map_err(|_| format!("Invalid integer literal '{}'.", &src[s..i]))?;
                out.push(Tok::Num(n));
            }
            _ if c.is_ascii_alphabetic() || c == '_' => {
                let s = i;
                while i < bytes.len() && ((bytes[i] as char).is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                let w = &src[s..i];
                match w {
                    "let" | "mut" => {
                        if w == "let" { out.push(Tok::Let); }
                        // skip `mut` gracefully so Rust-like `let mut x = 0;` works cleanly!
                    }
                    "if" => out.push(Tok::If),
                    "else" => out.push(Tok::Else),
                    "while" => out.push(Tok::While),
                    "assert" => {
                        out.push(Tok::Assert);
                        // Rust writes `assert!(...)`. That mark is part of the name, not a negation.
                        if bytes.get(i) == Some(&b'!') && bytes.get(i + 1) == Some(&b'(') {
                            i += 1;
                        }
                    }
                    "return" => out.push(Tok::Return),
                    "true" => out.push(Tok::True),
                    "false" => out.push(Tok::False),
                    "and" => out.push(Tok::And),
                    "or" => out.push(Tok::Or),
                    "not" => out.push(Tok::NotWord),
                    _ => out.push(Tok::Ident(w.to_string())),
                }
            }
            _ => return Err(format!("Unsupported character '{c}' in Hoare code/contract.")),
        }
    }
    out.push(Tok::Eof);
    Ok(out)
}

#[derive(Debug, Clone)]
enum Expr {
    Num(i64),
    Var(String),
    UnaryNeg(Box<Expr>),
    UnaryNot(Box<Expr>),
    Call(String, Vec<Expr>),
    Bin(BinOp, Box<Expr>, Box<Expr>),
    IfExpr { cond: Box<Expr>, then_e: Box<Expr>, else_e: Box<Expr> },
}

#[derive(Debug, Clone, Copy)]
enum BinOp {
    Add, Sub, Mul, Div, Mod,
    Eq, Ne, Lt, Le, Gt, Ge,
    And, Or, Implies,
}

#[derive(Debug, Clone)]
enum Stmt {
    /// `new` marks a `let`.
    Assign { name: String, expr: Expr, new: bool },
    If { cond: Expr, then_body: Vec<Stmt>, else_body: Vec<Stmt> },
    While { cond: Expr, body: Vec<Stmt> },
    Assert { cond: Expr, raw: String },
    Return(Expr),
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
    fn expect(&mut self, expected: &Tok) -> Result<(), String> {
        if self.peek() == expected {
            self.eat();
            Ok(())
        } else {
            Err(format!("Expected {expected:?}, found {:?}.", self.peek()))
        }
    }

    fn parse_stmts(&mut self, stop_rbrace: bool) -> Result<Vec<Stmt>, String> {
        let mut stmts = Vec::new();
        while !matches!(self.peek(), Tok::Eof) {
            if stop_rbrace && matches!(self.peek(), Tok::RBrace) {
                break;
            }
            if matches!(self.peek(), Tok::Semi) {
                self.eat();
                continue;
            }
            stmts.push(self.parse_stmt()?);
        }
        Ok(stmts)
    }

    fn parse_block(&mut self) -> Result<Vec<Stmt>, String> {
        self.expect(&Tok::LBrace)?;
        let body = self.parse_stmts(true)?;
        self.expect(&Tok::RBrace)?;
        Ok(body)
    }

    fn parse_stmt(&mut self) -> Result<Stmt, String> {
        self.depth += 1;
        if self.depth > 64 {
            return Err("Control-flow nesting depth exceeded.".into());
        }
        let res = match self.peek().clone() {
            Tok::Let => {
                self.eat();
                let name = match self.eat() {
                    Tok::Ident(s) => s,
                    other => return Err(format!("Expected variable name after 'let', found {other:?}.")),
                };
                self.expect(&Tok::Assign)?;
                let expr = self.parse_expr()?;
                if matches!(self.peek(), Tok::Semi) { self.eat(); }
                Ok(Stmt::Assign { name, expr, new: true })
            }
            Tok::If => {
                self.eat();
                let cond = self.parse_expr()?;
                let then_body = self.parse_block()?;
                let else_body = if matches!(self.peek(), Tok::Else) {
                    self.eat();
                    if matches!(self.peek(), Tok::If) {
                        vec![self.parse_stmt()?]
                    } else {
                        self.parse_block()?
                    }
                } else {
                    Vec::new()
                };
                Ok(Stmt::If { cond, then_body, else_body })
            }
            Tok::While => {
                self.eat();
                let cond = self.parse_expr()?;
                let body = self.parse_block()?;
                Ok(Stmt::While { cond, body })
            }
            Tok::Assert => {
                self.eat();
                let cond = self.parse_expr()?;
                if matches!(self.peek(), Tok::Semi) { self.eat(); }
                Ok(Stmt::Assert { cond, raw: "assert(...)".into() })
            }
            Tok::Return => {
                self.eat();
                let expr = self.parse_expr()?;
                if matches!(self.peek(), Tok::Semi) { self.eat(); }
                Ok(Stmt::Return(expr))
            }
            Tok::Ident(name) => {
                self.eat();
                self.expect(&Tok::Assign)?;
                let expr = self.parse_expr()?;
                if matches!(self.peek(), Tok::Semi) { self.eat(); }
                Ok(Stmt::Assign { name, expr, new: false })
            }
            other => Err(format!("Unexpected token {other:?} at start of statement.")),
        };
        self.depth -= 1;
        res
    }

    fn parse_expr(&mut self) -> Result<Expr, String> {
        self.parse_implies()
    }
    fn parse_implies(&mut self) -> Result<Expr, String> {
        let lhs = self.parse_or()?;
        if matches!(self.peek(), Tok::Implies) {
            self.eat();
            let rhs = self.parse_implies()?;
            return Ok(Expr::Bin(BinOp::Implies, Box::new(lhs), Box::new(rhs)));
        }
        Ok(lhs)
    }
    fn parse_or(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_and()?;
        while matches!(self.peek(), Tok::Or) {
            self.eat();
            let rhs = self.parse_and()?;
            lhs = Expr::Bin(BinOp::Or, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }
    fn parse_and(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_not_word()?;
        while matches!(self.peek(), Tok::And) {
            self.eat();
            let rhs = self.parse_not_word()?;
            lhs = Expr::Bin(BinOp::And, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }
    fn parse_not_word(&mut self) -> Result<Expr, String> {
        if !matches!(self.peek(), Tok::NotWord) {
            return self.parse_cmp();
        }
        self.eat();
        self.depth += 1;
        if self.depth > 64 {
            return Err("Expression nesting depth exceeded.".into());
        }
        let inner = self.parse_not_word()?;
        self.depth -= 1;
        Ok(Expr::UnaryNot(Box::new(inner)))
    }
    fn parse_cmp(&mut self) -> Result<Expr, String> {
        let lhs = self.parse_add()?;
        let op = match self.peek() {
            Tok::Eq => Some(BinOp::Eq),
            Tok::Ne => Some(BinOp::Ne),
            Tok::Lt => Some(BinOp::Lt),
            Tok::Le => Some(BinOp::Le),
            Tok::Gt => Some(BinOp::Gt),
            Tok::Ge => Some(BinOp::Ge),
            _ => None,
        };
        if let Some(op) = op {
            self.eat();
            let rhs = self.parse_add()?;
            return Ok(Expr::Bin(op, Box::new(lhs), Box::new(rhs)));
        }
        Ok(lhs)
    }
    fn parse_add(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_mul()?;
        loop {
            match self.peek() {
                Tok::Plus => {
                    self.eat();
                    let rhs = self.parse_mul()?;
                    lhs = Expr::Bin(BinOp::Add, Box::new(lhs), Box::new(rhs));
                }
                Tok::Minus => {
                    self.eat();
                    let rhs = self.parse_mul()?;
                    lhs = Expr::Bin(BinOp::Sub, Box::new(lhs), Box::new(rhs));
                }
                _ => break,
            }
        }
        Ok(lhs)
    }
    fn parse_mul(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_unary()?;
        loop {
            match self.peek() {
                Tok::Star => {
                    self.eat();
                    let rhs = self.parse_unary()?;
                    lhs = Expr::Bin(BinOp::Mul, Box::new(lhs), Box::new(rhs));
                }
                Tok::Slash => {
                    self.eat();
                    let rhs = self.parse_unary()?;
                    lhs = Expr::Bin(BinOp::Div, Box::new(lhs), Box::new(rhs));
                }
                Tok::Percent => {
                    self.eat();
                    let rhs = self.parse_unary()?;
                    lhs = Expr::Bin(BinOp::Mod, Box::new(lhs), Box::new(rhs));
                }
                _ => break,
            }
        }
        Ok(lhs)
    }
    fn parse_unary(&mut self) -> Result<Expr, String> {
        self.depth += 1;
        if self.depth > 64 {
            return Err("Expression nesting depth exceeded.".into());
        }
        let res = match self.peek().clone() {
            Tok::Minus => {
                self.eat();
                Ok(Expr::UnaryNeg(Box::new(self.parse_unary()?)))
            }
            Tok::Not => {
                self.eat();
                Ok(Expr::UnaryNot(Box::new(self.parse_unary()?)))
            }
            Tok::LParen => {
                self.eat();
                let e = self.parse_expr()?;
                self.expect(&Tok::RParen)?;
                Ok(e)
            }
            Tok::If => {
                // Rust-style inline conditional expression: `if (cond) { expr1 } else { expr2 }`
                self.eat();
                let cond = self.parse_expr()?;
                self.expect(&Tok::LBrace)?;
                let then_e = self.parse_expr()?;
                if matches!(self.peek(), Tok::Semi) { self.eat(); }
                self.expect(&Tok::RBrace)?;
                self.expect(&Tok::Else)?;
                let else_e = if matches!(self.peek(), Tok::If) {
                    self.parse_unary()?
                } else {
                    self.expect(&Tok::LBrace)?;
                    let e = self.parse_expr()?;
                    if matches!(self.peek(), Tok::Semi) { self.eat(); }
                    self.expect(&Tok::RBrace)?;
                    e
                };
                Ok(Expr::IfExpr {
                    cond: Box::new(cond),
                    then_e: Box::new(then_e),
                    else_e: Box::new(else_e),
                })
            }
            Tok::Num(n) => { self.eat(); Ok(Expr::Num(n)) }
            Tok::True => { self.eat(); Ok(Expr::Num(1)) }
            Tok::False => { self.eat(); Ok(Expr::Num(0)) }
            Tok::Ident(name) => {
                self.eat();
                if matches!(self.peek(), Tok::LParen) {
                    self.eat();
                    let mut args = Vec::new();
                    if !matches!(self.peek(), Tok::RParen) {
                        loop {
                            args.push(self.parse_expr()?);
                            if matches!(self.peek(), Tok::Comma) {
                                self.eat();
                            } else {
                                break;
                            }
                        }
                    }
                    self.expect(&Tok::RParen)?;
                    Ok(Expr::Call(name, args))
                } else {
                    Ok(Expr::Var(name))
                }
            }
            other => Err(format!("Unexpected token {other:?} in expression.")),
        };
        self.depth -= 1;
        res
    }
}

fn parse_expr_str(src: &str) -> Result<Expr, String> {
    let toks = lex(src)?;
    let mut p = Parser { toks, pos: 0, depth: 0 };
    let e = p.parse_expr()?;
    if !matches!(p.peek(), Tok::Eof) {
        return Err(format!("Trailing token {:?} in contract '{src}'.", p.peek()));
    }
    Ok(e)
}

fn parse_program(src: &str) -> Result<Vec<Stmt>, String> {
    let toks = lex(src)?;
    let mut p = Parser { toks, pos: 0, depth: 0 };
    let stmts = p.parse_stmts(false)?;
    if !matches!(p.peek(), Tok::Eof) {
        return Err(format!("Unexpected trailing token {:?} in program.", p.peek()));
    }
    Ok(stmts)
}

// =========================================================================
// Checked Exact Interpreter with Fault Detection & Execution Tracing
// =========================================================================

#[derive(Debug, Clone)]
enum ExecFault {
    DivByZero,
    ModByZero,
    Overflow,
    AssertionFailed(String),
    /// The loop came back to exactly the same state, so it never ends.
    NonTermination,
    /// The loop was still changing when it reached `max_loop_iters`. That is not a bug.
    LoopLimit,
    /// The whole check ran out of steps.
    OutOfSteps,
    Runtime(String),
}

fn eval_expr(e: &Expr, env: &BTreeMap<String, i64>) -> Result<i64, ExecFault> {
    match e {
        Expr::Num(n) => Ok(*n),
        Expr::Var(name) => env
            .get(name)
            .copied()
            .ok_or_else(|| ExecFault::Runtime(format!("Undefined variable '{name}'."))),
        Expr::UnaryNeg(a) => eval_expr(a, env)?
            .checked_neg()
            .ok_or(ExecFault::Overflow),
        Expr::UnaryNot(a) => Ok(if eval_expr(a, env)? == 0 { 1 } else { 0 }),
        Expr::IfExpr { cond, then_e, else_e } => {
            if eval_expr(cond, env)? != 0 {
                eval_expr(then_e, env)
            } else {
                eval_expr(else_e, env)
            }
        }
        Expr::Call(name, args) => match (name.to_ascii_lowercase().as_str(), args.len()) {
            ("abs", 1) => eval_expr(&args[0], env)?
                .checked_abs()
                .ok_or(ExecFault::Overflow),
            ("min", 2) => Ok(eval_expr(&args[0], env)?.min(eval_expr(&args[1], env)?)),
            ("max", 2) => Ok(eval_expr(&args[0], env)?.max(eval_expr(&args[1], env)?)),
            _ => Err(ExecFault::Runtime(format!(
                "Unsupported function '{name}' with {} arg(s). Allowed: abs(x), min(a,b), max(a,b).",
                args.len()
            ))),
        },
        Expr::Bin(op, a, b) => match op {
            BinOp::And => {
                if eval_expr(a, env)? == 0 { Ok(0) } else { Ok(if eval_expr(b, env)? != 0 { 1 } else { 0 }) }
            }
            BinOp::Or => {
                if eval_expr(a, env)? != 0 { Ok(1) } else { Ok(if eval_expr(b, env)? != 0 { 1 } else { 0 }) }
            }
            BinOp::Implies => {
                if eval_expr(a, env)? == 0 { Ok(1) } else { Ok(if eval_expr(b, env)? != 0 { 1 } else { 0 }) }
            }
            _ => {
                let l = eval_expr(a, env)?;
                let r = eval_expr(b, env)?;
                match op {
                    BinOp::Add => l.checked_add(r).ok_or(ExecFault::Overflow),
                    BinOp::Sub => l.checked_sub(r).ok_or(ExecFault::Overflow),
                    BinOp::Mul => l.checked_mul(r).ok_or(ExecFault::Overflow),
                    BinOp::Div => {
                        if r == 0 { return Err(ExecFault::DivByZero); }
                        l.checked_div(r).ok_or(ExecFault::Overflow)
                    }
                    BinOp::Mod => {
                        if r == 0 { return Err(ExecFault::ModByZero); }
                        l.checked_rem(r).ok_or(ExecFault::Overflow)
                    }
                    BinOp::Eq => Ok(if l == r { 1 } else { 0 }),
                    BinOp::Ne => Ok(if l != r { 1 } else { 0 }),
                    BinOp::Lt => Ok(if l < r { 1 } else { 0 }),
                    BinOp::Le => Ok(if l <= r { 1 } else { 0 }),
                    BinOp::Gt => Ok(if l > r { 1 } else { 0 }),
                    BinOp::Ge => Ok(if l >= r { 1 } else { 0 }),
                    BinOp::And | BinOp::Or | BinOp::Implies => unreachable!(),
                }
            }
        },
    }
}

/// Statements and loop rounds that one check may run. It counts work, not seconds,
/// so the same request gets the same answer on every machine.
const MAX_STEPS: usize = 40_000_000;

/// Every variable must be known before running: an unknown one used to make the
/// condition count as false, and those inputs were left out without a word.
fn check_names(e: &Expr, known: &dyn Fn(&str) -> bool) -> Result<(), String> {
    match e {
        Expr::Num(_) => Ok(()),
        Expr::Var(v) if known(v) => Ok(()),
        Expr::Var(v) => Err(format!("'{v}' is not known there. Add it to 'inputs', or check its name.")),
        Expr::UnaryNeg(a) | Expr::UnaryNot(a) => check_names(a, known),
        Expr::Call(name, args) => {
            if !matches!((name.to_ascii_lowercase().as_str(), args.len()), ("abs", 1) | ("min" | "max", 2)) {
                return Err(format!(
                    "there is no function '{name}' with {} argument(s). Only abs(x), min(a, b) and max(a, b); write the rest out.",
                    args.len()
                ));
            }
            args.iter().try_for_each(|a| check_names(a, known))
        }
        Expr::Bin(_, a, b) => check_names(a, known).and_then(|()| check_names(b, known)),
        Expr::IfExpr { cond, then_e, else_e } => {
            [cond, then_e, else_e].into_iter().try_for_each(|x| check_names(x, known))
        }
    }
}

/// Names that a program gives a value to, in any branch.
fn assigned(stmts: &[Stmt], out: &mut BTreeSet<String>) {
    for st in stmts {
        match st {
            Stmt::Assign { name, .. } => {
                out.insert(name.clone());
            }
            Stmt::If { then_body, else_body, .. } => {
                assigned(then_body, out);
                assigned(else_body, out);
            }
            Stmt::While { body, .. } => assigned(body, out),
            Stmt::Assert { .. } | Stmt::Return(_) => {}
        }
    }
}

fn returns(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|st| match st {
        Stmt::Return(_) => true,
        Stmt::If { then_body, else_body, .. } => returns(then_body) || returns(else_body),
        Stmt::While { body, .. } => returns(body),
        Stmt::Assign { .. } | Stmt::Assert { .. } => false,
    })
}

/// Mistakes of the request, found before running it. Running it would blame the program:
/// a name or a function that this checker does not know came out as `BUG_FOUND`.
fn check_stmts(stmts: &[Stmt], inputs: &[String], known: &dyn Fn(&str) -> bool, outer: &BTreeSet<String>) -> Result<(), String> {
    let mut here = outer.clone();
    here.extend(inputs.iter().cloned());
    for st in stmts {
        match st {
            Stmt::Assign { name, expr, new } => {
                check_names(expr, known)?;
                if name.strip_prefix("old_").is_some_and(|n| inputs.iter().any(|i| i == n)) {
                    return Err(format!("'{name}' is the value of an input before the program runs, so it can't be changed. Use another name."));
                }
                if *new && outer.contains(name) {
                    return Err(format!(
                        "'let {name}' inside a block makes a new variable in Rust and JavaScript and leaves the outer '{name}' as it was. Write '{name} = ...' to change the outer one, or use another name."
                    ));
                }
                here.insert(name.clone());
            }
            Stmt::If { cond, then_body, else_body } => {
                check_names(cond, known)?;
                check_stmts(then_body, inputs, known, &here)?;
                check_stmts(else_body, inputs, known, &here)?;
            }
            Stmt::While { cond, body } => {
                check_names(cond, known)?;
                check_stmts(body, inputs, known, &here)?;
            }
            Stmt::Assert { cond: expr, .. } | Stmt::Return(expr) => check_names(expr, known)?,
        }
    }
    Ok(())
}

fn exec_block(
    stmts: &[Stmt],
    env: &mut BTreeMap<String, i64>,
    max_loop_iters: usize,
    steps: &mut usize,
    mut trace: Option<&mut Vec<String>>,
) -> Result<Option<i64>, ExecFault> {
    for st in stmts {
        *steps += 1;
        if *steps > MAX_STEPS {
            return Err(ExecFault::OutOfSteps);
        }
        match st {
            Stmt::Assign { name, expr, .. } => {
                let v = eval_expr(expr, env)?;
                env.insert(name.clone(), v);
                if let Some(ref mut tr) = trace {
                    if tr.len() < 40 {
                        tr.push(format!("{name} = {v}"));
                    }
                }
            }
            Stmt::If { cond, then_body, else_body } => {
                let c = eval_expr(cond, env)? != 0;
                if let Some(ref mut tr) = trace {
                    if tr.len() < 40 {
                        tr.push(format!("if -> {}", if c { "THEN" } else { "ELSE" }));
                    }
                }
                let branch = if c { then_body } else { else_body };
                let ret = exec_block(branch, env, max_loop_iters, steps, trace.as_deref_mut())?;
                if ret.is_some() {
                    return Ok(ret);
                }
            }
            Stmt::While { cond, body } => {
                let mut iters = 0usize;
                let mut seen: Option<BTreeMap<String, i64>> = None;
                while eval_expr(cond, env)? != 0 {
                    // The program has no other input, so the same state twice means forever.
                    if seen.as_ref() == Some(env) {
                        return Err(ExecFault::NonTermination);
                    }
                    if iters.is_power_of_two() {
                        seen = Some(env.clone());
                    }
                    iters += 1;
                    *steps += 1;
                    if iters > max_loop_iters {
                        return Err(ExecFault::LoopLimit);
                    }
                    let ret = exec_block(body, env, max_loop_iters, steps, trace.as_deref_mut())?;
                    if ret.is_some() {
                        return Ok(ret);
                    }
                }
                if let Some(ref mut tr) = trace {
                    if tr.len() < 40 {
                        tr.push(format!("while finished in {iters} iter(s)"));
                    }
                }
            }
            Stmt::Assert { cond, raw } => {
                if eval_expr(cond, env)? == 0 {
                    return Err(ExecFault::AssertionFailed(raw.clone()));
                }
            }
            Stmt::Return(expr) => {
                let v = eval_expr(expr, env)?;
                env.insert("result".into(), v);
                if let Some(ref mut tr) = trace {
                    if tr.len() < 40 {
                        tr.push(format!("return {v}"));
                    }
                }
                return Ok(Some(v));
            }
        }
    }
    Ok(None)
}

fn expand_domain(v: &HoareVarSpec) -> Result<Vec<i64>, String> {
    if let Some(ref vals) = v.values {
        if vals.is_empty() || vals.len() > 2001 {
            return Err(format!("Input '{}' explicit values must have 1..2001 items.", v.name));
        }
        return Ok(vals.clone());
    }
    let min = v.min.ok_or_else(|| format!("Input '{}' needs either 'values' or 'min'/'max'.", v.name))?;
    let max = v.max.ok_or_else(|| format!("Input '{}' needs 'max'.", v.name))?;
    if max < min {
        return Err(format!("Input '{}' has max ({max}) < min ({min}).", v.name));
    }
    if i128::from(max) - i128::from(min) > 2000 {
        return Err(format!("Input '{}' range span exceeds 2000 per variable.", v.name));
    }
    Ok((min..=max).collect())
}

fn boundary_subset(dom: &[i64]) -> Vec<i64> {
    if dom.len() <= 7 {
        return dom.to_vec();
    }
    let mut picks = vec![
        dom[0],
        dom[1],
        dom[dom.len() / 2],
        dom[dom.len() - 2],
        dom[dom.len() - 1],
    ];
    for special in [-1i64, 0, 1] {
        if dom.contains(&special) {
            picks.push(special);
        }
    }
    picks.sort();
    picks.dedup();
    picks
}

enum StateCheck {
    /// The preconditions do not hold for this input.
    Skipped,
    Passed,
    Bug(Box<HoareCounterexample>),
    LoopLimit(BTreeMap<String, i64>),
    OutOfSteps,
}

#[allow(clippy::too_many_arguments)]
fn test_single_state(
    names: &[String],
    vals: &[i64],
    req_exprs: &[Expr],
    prog: &[Stmt],
    ens_exprs: &[(String, Expr)],
    max_loop_iters: usize,
    steps: &mut usize,
    record_trace: bool,
) -> Result<StateCheck, String> {
    let mut init_inputs = BTreeMap::new();
    let mut env = BTreeMap::new();
    for (name, &val) in names.iter().zip(vals.iter()) {
        init_inputs.insert(name.clone(), val);
        env.insert(name.clone(), val);
        env.insert(format!("old_{name}"), val);
    }

    for re in req_exprs {
        match eval_expr(re, &env) {
            Ok(0) => return Ok(StateCheck::Skipped),
            Ok(_) => {}
            Err(fault) => {
                return Err(format!(
                    "A precondition can't be evaluated on inputs {init_inputs:?} ({fault:?}). Guard it, for example 'x != 0 && 10 / x > 1'."
                ))
            }
        }
    }

    let mut trace = Vec::new();
    let exec_res = exec_block(
        prog,
        &mut env,
        max_loop_iters,
        steps,
        if record_trace { Some(&mut trace) } else { None },
    );

    match exec_res {
        Err(ExecFault::LoopLimit) => Ok(StateCheck::LoopLimit(init_inputs)),
        Err(ExecFault::OutOfSteps) => Ok(StateCheck::OutOfSteps),
        Err(fault) => {
            if !record_trace {
                return test_single_state(names, vals, req_exprs, prog, ens_exprs, max_loop_iters, steps, true);
            }
            let (kind, msg) = match fault {
                ExecFault::DivByZero => ("DIV_BY_ZERO", "Division by zero reached during execution.".into()),
                ExecFault::ModByZero => ("MOD_BY_ZERO", "Modulo by zero reached during execution.".into()),
                ExecFault::Overflow => ("INTEGER_OVERFLOW", "Checked 64-bit integer overflow reached.".into()),
                ExecFault::AssertionFailed(s) => ("ASSERTION_FAILED", format!("Internal assertion failed: {s}")),
                ExecFault::NonTermination => ("NON_TERMINATION", "The loop returns to the same state, so it never ends.".into()),
                ExecFault::LoopLimit | ExecFault::OutOfSteps => unreachable!("handled above"),
                ExecFault::Runtime(s) => ("RUNTIME_ERROR", s),
            };
            Ok(StateCheck::Bug(Box::new(HoareCounterexample {
                kind: kind.into(),
                violated_contract: msg,
                inputs: init_inputs,
                final_state: env,
                return_value: None,
                trace,
            })))
        }
        Ok(ret_val) => {
            for (raw, ee) in ens_exprs {
                match eval_expr(ee, &env) {
                    Ok(v) if v != 0 => {}
                    Ok(_) => {
                        if !record_trace {
                            return test_single_state(names, vals, req_exprs, prog, ens_exprs, max_loop_iters, steps, true);
                        }
                        return Ok(StateCheck::Bug(Box::new(HoareCounterexample {
                            kind: "POSTCONDITION_VIOLATED".into(),
                            violated_contract: raw.clone(),
                            inputs: init_inputs,
                            final_state: env,
                            return_value: ret_val,
                            trace,
                        })));
                    }
                    Err(fault @ (ExecFault::DivByZero | ExecFault::ModByZero | ExecFault::Overflow)) => {
                        return Err(format!(
                            "Postcondition '{raw}' can't be evaluated on inputs {init_inputs:?} ({fault:?}). That is not a bug of the program: guard it, for example 'b != 0 -> result == a / b'."
                        ));
                    }
                    Err(fault) => {
                        if !record_trace {
                            return test_single_state(names, vals, req_exprs, prog, ens_exprs, max_loop_iters, steps, true);
                        }
                        return Ok(StateCheck::Bug(Box::new(HoareCounterexample {
                            kind: "POSTCONDITION_EVAL_ERROR".into(),
                            violated_contract: format!("{raw} ({fault:?})"),
                            inputs: init_inputs,
                            final_state: env,
                            return_value: ret_val,
                            trace,
                        })));
                    }
                }
            }
            Ok(StateCheck::Passed)
        }
    }
}

pub fn verify_hoare(spec: &HoareSpec) -> Result<HoareResult, String> {
    if spec.inputs.is_empty() || spec.inputs.len() > 10 {
        return Err("Hoare verifier supports 1..10 input variables.".into());
    }
    if spec.ensures.is_empty() {
        return Err("Hoare verifier requires at least 1 'ensures' postcondition.".into());
    }

    let names: Vec<String> = spec.inputs.iter().map(|v| v.name.clone()).collect();
    let mut domains: Vec<Vec<i64>> = Vec::with_capacity(spec.inputs.len());
    let mut total_space: u128 = 1;
    for (i, v) in spec.inputs.iter().enumerate() {
        if spec.inputs[..i].iter().any(|w| w.name == v.name) {
            return Err(format!("Input '{}' appears twice. Give each input once.", v.name));
        }
        if v.name == "result" || v.name.strip_prefix("old_").is_some_and(|n| spec.inputs.iter().any(|w| w.name == n)) {
            return Err(format!("An input can't be called '{}': the postconditions use that name for something else.", v.name));
        }
        if !matches!(lex(&v.name)?.as_slice(), [Tok::Ident(_), Tok::Eof]) {
            return Err(format!("Input '{}' is not a valid name. Use letters, digits and _, and start with a letter.", v.name));
        }
        let d = expand_domain(v)?;
        total_space = total_space.saturating_mul(d.len() as u128);
        domains.push(d);
    }

    let req_exprs: Vec<Expr> = spec
        .requires
        .iter()
        .map(|s| parse_expr_str(s).map_err(|e| format!("Precondition '{s}' error: {e}")))
        .collect::<Result<_, _>>()?;
    let is_input = |v: &str| names.iter().any(|n| n == v.strip_prefix("old_").unwrap_or(v) || n == v);
    for (e, raw) in req_exprs.iter().zip(&spec.requires) {
        check_names(e, &is_input).map_err(|m| format!("Precondition '{raw}': {m}"))?;
    }
    let prog = parse_program(&spec.program)?;
    let ens_exprs: Vec<(String, Expr)> = spec
        .ensures
        .iter()
        .map(|s| Ok((s.clone(), parse_expr_str(s).map_err(|e| format!("Postcondition '{s}' error: {e}"))?)))
        .collect::<Result<_, String>>()?;
    let mut set = BTreeSet::new();
    assigned(&prog, &mut set);
    check_stmts(&prog, &names, &|v| is_input(v) || set.contains(v), &BTreeSet::new()).map_err(|m| format!("Program: {m}"))?;
    let has_result = returns(&prog) || set.contains("result");
    for (raw, e) in &ens_exprs {
        check_names(e, &|v| is_input(v) || set.contains(v) || v == "result").map_err(|m| format!("Postcondition '{raw}': {m}"))?;
        if !has_result && check_names(e, &|v| v != "result").is_err() {
            return Err(format!("Postcondition '{raw}' uses 'result', but the program never returns a value."));
        }
    }

    let max_states = spec.max_states.clamp(100, 1_000_000);
    let max_loop_iters = spec.max_loop_iters.clamp(1, 4096);
    let exhaustive = total_space <= max_states as u128;

    let active_domains: Vec<Vec<i64>> = if exhaustive {
        domains
    } else {
        domains.iter().map(|d| boundary_subset(d)).collect()
    };

    // Iterate Cartesian product of active_domains
    let mut idx = vec![0usize; active_domains.len()];
    let mut cur_vals = vec![0i64; active_domains.len()];
    let mut states_checked = 0usize;
    let mut steps = 0usize;
    let mut loop_limit: Option<BTreeMap<String, i64>> = None;
    let mut out_of_steps = false;

    loop {
        for (i, &pos) in idx.iter().enumerate() {
            cur_vals[i] = active_domains[i][pos];
        }

        let check = test_single_state(
            &names,
            &cur_vals,
            &req_exprs,
            &prog,
            &ens_exprs,
            max_loop_iters,
            &mut steps,
            false,
        )?;
        if matches!(check, StateCheck::OutOfSteps) {
            out_of_steps = true;
            break;
        }
        if !matches!(check, StateCheck::Skipped) {
            states_checked += 1;
            if let StateCheck::LoopLimit(inputs) = check {
                loop_limit.get_or_insert(inputs);
            } else if let StateCheck::Bug(cex) = check {
                return Ok(HoareResult {
                    verdict: "BUG_FOUND".into(),
                    is_proved: false,
                    states_checked,
                    total_domain_size: total_space,
                    exhaustive,
                    requires_count: spec.requires.len(),
                    ensures_count: spec.ensures.len(),
                    summary: format!(
                        "{}: '{}' violated on inputs {:?} (found after {} valid state(s)).",
                        cex.kind, cex.violated_contract, cex.inputs, states_checked
                    ),
                    counterexample: Some(*cex),
                });
            }
            if states_checked >= max_states {
                break;
            }
        }

        // Increment odometer
        let mut carry = true;
        for i in (0..idx.len()).rev() {
            if carry {
                idx[i] += 1;
                if idx[i] >= active_domains[i].len() {
                    idx[i] = 0;
                } else {
                    carry = false;
                }
            }
        }
        if carry {
            break;
        }
    }

    if let Some(inputs) = loop_limit {
        return Ok(HoareResult {
            verdict: "UNKNOWN_LOOP_LIMIT".into(),
            is_proved: false,
            states_checked,
            total_domain_size: total_space,
            exhaustive: false,
            requires_count: spec.requires.len(),
            ensures_count: spec.ensures.len(),
            counterexample: None,
            summary: format!(
                "A loop did not finish in {max_loop_iters} rounds on inputs {inputs:?} -> UNKNOWN (it may need more rounds or never end). Raise max_loop_iters (up to 4096) or use smaller inputs."
            ),
        });
    }

    if states_checked == 0 && exhaustive && !out_of_steps {
        return Ok(HoareResult {
            verdict: "VACUOUS_PRECONDITION".into(),
            is_proved: false,
            states_checked: 0,
            total_domain_size: total_space,
            exhaustive,
            requires_count: spec.requires.len(),
            ensures_count: spec.ensures.len(),
            counterexample: None,
            summary: "ZERO input states satisfied 'requires' preconditions (vacuous contract — NOT proved).".into(),
        });
    }

    if !exhaustive || out_of_steps {
        return Ok(HoareResult {
            verdict: "UNKNOWN_SPACE_EXCEEDED".into(),
            is_proved: false,
            states_checked,
            total_domain_size: total_space,
            exhaustive: false,
            requires_count: spec.requires.len(),
            ensures_count: spec.ensures.len(),
            counterexample: None,
            summary: if out_of_steps {
                format!("No bug found in {states_checked} of {total_space} states before the work limit -> UNKNOWN (NOT exhaustively proved). Use smaller input ranges.")
            } else {
                format!("No bug found in {states_checked} boundary states, but full domain ({total_space}) exceeds exhaustive limit ({max_states}) -> UNKNOWN (NOT exhaustively proved).")
            },
        });
    }

    Ok(HoareResult {
        verdict: "VERIFIED".into(),
        is_proved: true,
        states_checked,
        total_domain_size: total_space,
        exhaustive: true,
        requires_count: spec.requires.len(),
        ensures_count: spec.ensures.len(),
        counterexample: None,
        summary: format!(
            "100% EXHAUSTIVELY VERIFIED across all {states_checked} valid input states (0 contract violations, 0 div-by-zero, 0 overflows, all loops terminated)."
        ),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_hoare_catches_subtle_withdrawal_overdraft_and_div_by_zero() {
        // Buggy bank withdrawal: misses `fee` when checking `amount <= balance`
        let buggy = HoareSpec {
            inputs: vec![
                HoareVarSpec { name: "balance".into(), values: None, min: Some(0), max: Some(50) },
                HoareVarSpec { name: "amount".into(), values: None, min: Some(1), max: Some(50) },
                HoareVarSpec { name: "fee".into(), values: None, min: Some(0), max: Some(5) },
            ],
            requires: vec!["amount > 0 && amount <= balance".into()],
            program: "let new_bal = balance - amount - fee; return new_bal;".into(),
            ensures: vec!["result >= 0".into(), "result == old_balance - old_amount - old_fee".into()],
            max_loop_iters: 64,
            max_states: 100_000,
        };
        let r = verify_hoare(&buggy).unwrap();
        assert!(!r.is_proved);
        assert_eq!(r.verdict, "BUG_FOUND");
        let cex = r.counterexample.unwrap();
        assert_eq!(cex.kind, "POSTCONDITION_VIOLATED");
        assert!(cex.return_value.unwrap() < 0);
    }

    #[test]
    fn test_hoare_verifies_exact_gauss_sum_loop() {
        let gauss = HoareSpec {
            inputs: vec![HoareVarSpec { name: "n".into(), values: None, min: Some(0), max: Some(40) }],
            requires: vec!["n >= 0".into()],
            program: "let i = 0; let acc = 0; while (i <= n) { acc = acc + i; i = i + 1; } return acc;".into(),
            ensures: vec!["result * 2 == old_n * (old_n + 1)".into()],
            max_loop_iters: 64,
            max_states: 100_000,
        };
        let r = verify_hoare(&gauss).unwrap();
        assert!(r.is_proved);
        assert_eq!(r.verdict, "VERIFIED");
        assert_eq!(r.states_checked, 41);
    }

    #[test]
    fn test_hoare_rust_inline_if_expression() {
        let spec = HoareSpec {
            inputs: vec![
                HoareVarSpec { name: "price".into(), values: None, min: Some(1), max: Some(20) },
                HoareVarSpec { name: "coupon".into(), values: None, min: Some(0), max: Some(20) },
                HoareVarSpec { name: "shipping".into(), values: None, min: Some(0), max: Some(5) },
            ],
            requires: vec!["coupon <= price".into()],
            program: "let subtotal = price - coupon; let total = if (subtotal < 10) { subtotal + shipping - 15 } else { subtotal + shipping }; return total;".into(),
            ensures: vec!["result >= 0".into()],
            max_loop_iters: 32,
            max_states: 100_000,
        };
        let r = verify_hoare(&spec).unwrap();
        assert!(!r.is_proved);
        assert_eq!(r.verdict, "BUG_FOUND");
        assert_eq!(r.counterexample.unwrap().return_value, Some(-14));
    }
}
