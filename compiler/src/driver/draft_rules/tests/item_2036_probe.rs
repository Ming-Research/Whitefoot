#![allow(dead_code)]
//! A probe of item 2036's points 6 and 7: it fails always, with each
//! program's verdict under both rule sets. Removed once the points are fixed.

use super::{MAIN, judge};
use crate::RuleSet;
use crate::semantic::draft_decisions::decisions;

const NEED: &str = "struct Count {
  n: u64;
}

struct Both {
  n: u64;
  most: u64;
}

";

fn need(goal: &str) -> String {
    format!("{NEED}fn need(n: u64, most: u64) -> result: unit pure contract {{\n  requires {goal};\n}} {{\n  return unit;\n}}\n\n")
}

/// What a branch does with a window before it reads the length: nothing, so
/// that the length has a read of its own; or a row, which leaves the length.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Row {
    None,
    Place,
    Take,
    TakeTwice,
}

/// The branch `flag` takes, `then` after the read of the length `m`.
fn arm(flag: &str, window: &str, row: Row, then: &[&str]) -> String {
    let (test, rows) = match row {
        Row::None => (None, vec![]),
        Row::Place => (Some(format!("{window}^.len < {window}^.cap")), vec![format!("place_back(window: {window}, value: 1_u64);")]),
        Row::Take => (Some(format!("0_u64 < {window}^.len")), vec![format!("let gone = take_back(window: {window});")]),
        Row::TakeTwice => (
            Some(format!("1_u64 < {window}^.len")),
            vec![format!("let gone = take_back(window: {window});"), format!("let more = take_back(window: {window});")],
        ),
    };
    let pad = if test.is_some() { "      " } else { "    " };
    let mut out = format!("  if {flag} {{\n");
    if let Some(test) = &test {
        out.push_str(&format!("    if {test} {{\n"));
    }
    for line in rows.iter().map(String::as_str).chain([format!("let m = {window}^.len;").as_str()]).chain(then.iter().copied()) {
        out.push_str(&format!("{pad}{line}\n"));
    }
    if test.is_some() {
        out.push_str("    }\n");
    }
    out.push_str("  }\n");
    out
}

fn probe(goal: &str, row: Row, body: &str) -> String {
    let second = body.contains("b^");
    let effects = match (row != Row::None, second) {
        (true, true) => "writes(a), writes(b)",
        (true, false) => "writes(a)",
        (false, true) => "reads(a.cap), reads(a.len), reads(b.cap), reads(b.len)",
        (false, false) => "reads(a.cap), reads(a.len)",
    };
    format!("{}fn probe(a: &Slots<u64>, b: &Slots<u64>, f1: Bool, f2: Bool, f3: Bool) -> result: unit {effects} {{\n{body}  return unit;\n}}\n", need(goal))
}

const CHOOSE: &str = "  let t = p;\n  if f3 {\n    set t = q;\n  }\n";

/// `v - cap`, over a struct's field two joins chose, or one.
fn relative(goal: &str, row: Row, joins: usize, known: bool) -> String {
    let then = |name: &'static str| {
        let mut then = vec![];
        if known {
            then.push("invariant known: m <= c;");
        }
        then.push(name);
        then
    };
    let one = arm("f1", "a", row, &then("set p = Count(n: m);"));
    let two = arm("f2", "a", row, &then("set q = Count(n: m);"));
    let start = "  let c = a^.cap;\n  let p = Count(n: c);\n";
    if joins == 1 {
        return probe(goal, row, &format!("{start}{one}  need(n: p.n, most: c);\n"));
    }
    probe(goal, row, &format!("{start}{one}  let q = Count(n: c);\n{two}{CHOOSE}  need(n: t.n, most: c);\n"))
}

/// The same with a plain binding in place of a field.
fn plain(goal: &str, row: Row) -> String {
    let one = arm("f1", "a", row, &["set p = m;"]);
    let two = arm("f2", "a", row, &["set q = m;"]);
    probe(goal, row, &format!("  let c = a^.cap;\n  let p = c;\n{one}  let q = c;\n{two}{CHOOSE}  need(n: t, most: c);\n"))
}

/// `v - w`, over two fields of a struct two joins chose, or one.
fn pair(goal: &str, row: Row, joins: usize) -> String {
    let one = arm("f1", "a", row, &["let k = a^.cap;", "set p = Both(n: m, most: k);"]);
    let two = arm("f2", "b", row, &["let k = b^.cap;", "set q = Both(n: m, most: k);"]);
    let start = "  let p = Both(n: 0_u64, most: 0_u64);\n";
    if joins == 1 {
        return probe(goal, row, &format!("{start}{one}  need(n: p.n, most: p.most);\n"));
    }
    probe(goal, row, &format!("{start}{one}  let q = Both(n: 0_u64, most: 0_u64);\n{two}{CHOOSE}  need(n: t.n, most: t.most);\n"))
}

/// A comparison of two values that exist at the fork, which each arm reads:
/// the row runs before the first fork.
fn armed(goal: &str, row: Row, joins: usize) -> String {
    let before = match row {
        Row::None => "",
        Row::Place => "  if a^.len >= a^.cap {\n    return unit;\n  }\n  place_back(window: a, value: 1_u64);\n",
        Row::Take | Row::TakeTwice => "  if a^.len <= 1_u64 {\n    return unit;\n  }\n  let gone = take_back(window: a);\n",
    };
    let one = arm("f1", "a", Row::None, &["set p = m;"]);
    let two = arm("f2", "a", Row::None, &["set q = m;"]);
    let start = format!("{before}  let c = a^.cap;\n  let p = c;\n{one}");
    if joins == 1 {
        return probe(goal, row, &format!("{start}  need(n: p, most: c);\n"));
    }
    probe(goal, row, &format!("{start}  let q = c;\n{two}{CHOOSE}  need(n: t, most: c);\n"))
}

const WINDOWS: &str = "enum Held {
  One(window: Ring<u64, 8>);
  Nothing();
}

enum Outer {
  Full(inner: Held);
  Empty();
}

";

/// A measure below a payload, and below two, of a place three joins chose.
fn payload(below: usize, most: &str) -> String {
    let (ty, open) = if below == 1 {
        ("Held", format!("  match w^ {{\n    One(window: x) => {{\n      invariant last: x^.head <= {most};\n    }}\n    Nothing() => {{\n    }}\n  }}\n"))
    } else {
        ("Outer", format!("  match w^ {{\n    Full(inner: h) => {{\n      match h^ {{\n        One(window: x) => {{\n          invariant last: x^.head <= {most};\n        }}\n        Nothing() => {{\n        }}\n      }}\n    }}\n    Empty() => {{\n    }}\n  }}\n"))
    };
    format!("{WINDOWS}fn probe(a: &{ty}, b: &{ty}, f1: Bool, f2: Bool, f3: Bool) -> result: unit reads(a), reads(b) {{\n  let r = a;\n  if f1 {{\n    set r = b;\n  }}\n  let s = a;\n  if f2 {{\n    set s = b;\n  }}\n  let w = r;\n  if f3 {{\n    set w = s;\n  }}\n{open}  return unit;\n}}\n")
}

/// A routed result: a payload by cases, or with `whole` the result itself,
/// whose maker says of the payload what `said` says.
fn routed(whole: bool, said: &str, most: &str) -> String {
    let (maker, back) = if whole {
        ("perhaps", "move w")
    } else {
        ("make", "Some<Ring<u64, 8>>(value: move w)")
    };
    format!("fn make(n: u64) -> result: Ring<u64, 8> pure {{
  let made = ring_new::<u64, 8>();
  return move made;
}}

fn perhaps(n: u64) -> result: Option<Ring<u64, 8>> pure{said} {{
  let made = make(n: n);
  return Some<Ring<u64, 8>>(value: move made);
}}

fn probe(f1: Bool, f2: Bool, f3: Bool) -> result: Option<Ring<u64, 8>> pure contract {{
  ensures when Some(value: got): got.head <= {most};
}} {{
  let w = if f3 {{
    let r = if f1 {{
      let a = {maker}(n: 1_u64);
      give move a;
    }} else {{
      let b = {maker}(n: 2_u64);
      give move b;
    }}
    give move r;
  }} else {{
    let s = if f2 {{
      let c = {maker}(n: 3_u64);
      give move c;
    }} else {{
      let d = {maker}(n: 4_u64);
      give move d;
    }}
    give move s;
  }}
  return {back};
}}
")
}

#[test]
fn item_2036_verdicts() {
    let said = " contract {\n  ensures when Some(value: got): got.head <= 100_u64;\n}";
    let mut programs = Vec::new();
    for (control, goal) in [("", "n <= most"), (", one less", "n < most")] {
        for row in [Row::None, Row::Place, Row::Take, Row::TakeTwice] {
            programs.extend([
                (format!("relative {row:?}{control}"), relative(goal, row, 3, false)),
                (format!("relative {row:?}, one join{control}"), relative(goal, row, 1, false)),
                (format!("relative {row:?}, stated{control}"), relative(goal, row, 3, true)),
                (format!("plain {row:?}{control}"), plain(goal, row)),
                (format!("pair {row:?}{control}"), pair(goal, row, 3)),
                (format!("pair {row:?}, one join{control}"), pair(goal, row, 1)),
                (format!("arm {row:?}{control}"), armed(goal, row, 3)),
                (format!("arm {row:?}, one join{control}"), armed(goal, row, 1)),
            ]);
        }
    }
    for most in ["8_u64", "7_u64"] {
        programs.extend([
            (format!("7 one payload {most}"), payload(1, most)),
            (format!("7 two payloads {most}"), payload(2, most)),
            (format!("7 routed payload {most}"), routed(false, "", most)),
            (format!("7 routed whole {most}"), routed(true, "", most)),
            (format!("7 routed whole, said {most}"), routed(true, said, most)),
        ]);
    }
    let mut table = String::new();
    for (name, items) in programs {
        let source = format!("{items}{MAIN}");
        for rules in [RuleSet::Active, RuleSet::Draft] {
            let (verdict, made) = decisions(|| judge(&source, rules));
            let text = verdict.err().map_or_else(
                || "accepted".to_owned(),
                |failure| format!("{:?}: {}", failure.rule_id(), failure.to_string().lines().next().unwrap_or_default().chars().take(160).collect::<String>()),
            );
            let made = made.iter().filter(|(function, _)| function.starts_with("probe")).map(|(_, made)| made).collect::<Vec<_>>();
            table.push_str(&format!("== {name} | {rules:?} | {text} | {made:?}\n"));
        }
    }
    panic!("\n{table}");
}
