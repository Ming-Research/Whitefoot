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

/// The branch `flag` takes: with `row`, it appends to `window` first, so that
/// the length read has no read of its own.
fn arm(flag: &str, window: &str, row: bool, then: &str) -> String {
    if row {
        format!("  if {flag} {{\n    if {window}^.len < {window}^.cap {{\n      place_back(window: {window}, value: 1_u64);\n      let m = {window}^.len;\n      {then}\n    }}\n  }}\n")
    } else {
        format!("  if {flag} {{\n    let m = {window}^.len;\n    {then}\n  }}\n")
    }
}

fn probe(goal: &str, row: bool, body: &str) -> String {
    let second = body.contains("b^");
    let effects = match (row, second) {
        (true, true) => "writes(a), writes(b)",
        (true, false) => "writes(a)",
        (false, true) => "reads(a.cap), reads(a.len), reads(b.cap), reads(b.len)",
        (false, false) => "reads(a.cap), reads(a.len)",
    };
    format!("{}fn probe(a: &Slots<u64>, b: &Slots<u64>, f1: Bool, f2: Bool, f3: Bool) -> result: unit {effects} {{\n{body}  return unit;\n}}\n", need(goal))
}

/// `v - cap`, over a struct's field two joins chose.
fn relative(goal: &str, row: bool, known: &str) -> String {
    let one = arm("f1", "a", row, &format!("{known}set p = Count(n: m);"));
    let two = arm("f2", "a", row, &format!("{known}set q = Count(n: m);"));
    probe(goal, row, &format!("  let c = a^.cap;\n  let p = Count(n: c);\n{one}  let q = Count(n: c);\n{two}  let t = p;\n  if f3 {{\n    set t = q;\n  }}\n  need(n: t.n, most: c);\n"))
}

/// The same with one join.
fn relative_once(goal: &str) -> String {
    let one = arm("f1", "a", true, "set p = Count(n: m);");
    probe(goal, true, &format!("  let c = a^.cap;\n  let p = Count(n: c);\n{one}  need(n: p.n, most: c);\n"))
}

/// The same with a plain binding in place of a field.
fn plain(goal: &str) -> String {
    let one = arm("f1", "a", true, "set p = m;");
    let two = arm("f2", "a", true, "set q = m;");
    probe(goal, true, &format!("  let c = a^.cap;\n  let p = c;\n{one}  let q = c;\n{two}  let t = p;\n  if f3 {{\n    set t = q;\n  }}\n  need(n: t, most: c);\n"))
}

/// `v - w`, over two fields of a struct two joins chose.
fn pair(goal: &str, row: bool) -> String {
    let body = |window: &str| format!("let k = {window}^.cap;\n      set NAME = Both(n: m, most: k);");
    let one = arm("f1", "a", row, &body("a").replace("NAME", "p"));
    let two = arm("f2", "b", row, &body("b").replace("NAME", "q"));
    let text = probe(goal, row, &format!("  let p = Both(n: 0_u64, most: 0_u64);\n{one}  let q = Both(n: 0_u64, most: 0_u64);\n{two}  let t = p;\n  if f3 {{\n    set t = q;\n  }}\n  need(n: t.n, most: t.most);\n"));
    if row { text } else { text.replace("\n      set ", "\n    set ") }
}

/// A comparison of two values that exist at the fork, which one arm reads.
fn armed(goal: &str, row: bool, joins: usize) -> String {
    let place = if row { "  if a^.len >= a^.cap {\n    return unit;\n  }\n  place_back(window: a, value: 1_u64);\n" } else { "" };
    let mut body = format!("{place}  let c = a^.cap;\n  let p = c;\n  if f1 {{\n    let m = a^.len;\n    set p = m;\n  }}\n");
    if joins > 1 {
        body.push_str("  let q = c;\n  if f2 {\n    let m = a^.len;\n    set q = m;\n  }\n  let t = p;\n  if f3 {\n    set t = q;\n  }\n  need(n: t, most: c);\n");
    } else {
        body.push_str("  need(n: p, most: c);\n");
    }
    probe(goal, row, &body)
}

const WINDOWS: &str = "enum Held {
  One(window: Ring<u64, 8>);
  Nothing();
}

enum Outer {
  Full(held: Held);
  Empty();
}

";

/// A measure below a payload, and below two, of a place three joins chose.
fn payload(below: usize, most: &str) -> String {
    let (ty, open) = if below == 1 {
        ("Held", format!("  match w^ {{\n    One(window: x) => {{\n      invariant last: x^.head <= {most};\n    }}\n    Nothing() => {{\n    }}\n  }}\n"))
    } else {
        ("Outer", format!("  match w^ {{\n    Full(held: h) => {{\n      match h^ {{\n        One(window: x) => {{\n          invariant last: x^.head <= {most};\n        }}\n        Nothing() => {{\n        }}\n      }}\n    }}\n    Empty() => {{\n    }}\n  }}\n"))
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
    let known = "invariant known: m <= c;\n      ";
    let mut programs = Vec::new();
    for (control, goal) in [("", "n <= most"), (", one less", "n < most")] {
        programs.extend([
            (format!("relative row{control}"), relative(goal, true, "")),
            (format!("relative row, stated{control}"), relative(goal, true, known)),
            (format!("relative row, one join{control}"), relative_once(goal)),
            (format!("relative ordinary{control}"), relative(goal, false, "")),
            (format!("plain row{control}"), plain(goal)),
            (format!("pair row{control}"), pair(goal, true)),
            (format!("pair ordinary{control}"), pair(goal, false)),
            (format!("arm row, one join{control}"), armed(goal, true, 1)),
            (format!("arm row{control}"), armed(goal, true, 3)),
            (format!("arm ordinary, one join{control}"), armed(goal, false, 1)),
            (format!("arm ordinary{control}"), armed(goal, false, 3)),
        ]);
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
                |failure| format!("{:?}: {}", failure.rule_id(), failure.to_string().chars().take(420).collect::<String>()),
            );
            let made = made.iter().filter(|(function, _)| function.starts_with("probe")).map(|(_, made)| made).collect::<Vec<_>>();
            table.push_str(&format!("== {name} | {rules:?} | {text} | {made:?}\n"));
        }
    }
    panic!("\n{table}");
}
