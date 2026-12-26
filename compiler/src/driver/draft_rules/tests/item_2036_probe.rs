#![allow(dead_code)]
//! A probe of item 2036's points 2, 5, 6 and 7: it fails always, with each
//! program's verdict under both rule sets. Removed once the points are fixed.

use super::{MAIN, judge};
use crate::RuleSet;
use crate::semantic::draft_decisions::decisions;

const BOXES: &str = "const names: Array<u8, 2> =[97_u8, 98_u8];

const later: Array<u8, 2> =[7_u8, 8_u8];

fn renew(old: Box<Array<u8, 2>>, seen: &Box<Array<u8, 2>>) -> result: Box<Array<u8, 2>> pure {
  return box_new::<Array<u8, 2>>(value: later);
}

fn num(old: Box<Array<u8, 2>>, seen: u64) -> result: Box<Array<u8, 2>> pure {
  return box_new::<Array<u8, 2>>(value: later);
}

";

fn slot(before: &str, target: &str, after: &str) -> String {
    format!(
        "{BOXES}fn probe(v: &Slots<Box<Array<u8, 2>>, 2>, i: u64, j: u64) -> result: unit writes(v) contract {{
  requires v^.len == 2_u64;
  requires i < 2_u64;
  requires j < 2_u64;
}} {{
  let r = {before};
  set {target} = num(old: move {target}, seen: 1_u64);
  let got = {after};
  return unit;
}}
"
    )
}

fn joined(into: &str, after: &str) -> String {
    format!(
        "{BOXES}fn probe(c: Bool) -> result: unit pure {{
  let x = box_new::<Array<u8, 2>>(value: names);
  let w = box_new::<Array<u8, 2>>(value: names);
  let y = box_new::<Array<u8, 2>>(value: names);
  let ry = &y;
  let inside = {into};
  let r = &x;
  if c {{
    set r = &w;
  }}
  set r^ = renew(old: move r^, seen: ry);
  let got = {after};
  return unit;
}}
"
    )
}

/// Whether the bound of a window's length by its capacity reaches the later
/// joins of what earlier joins chose. `known` states it once more.
fn carried(known: &str, goal: &str) -> String {
    format!(
        "fn need(n: u64, most: u64) -> result: unit pure contract {{
  requires {goal};
}} {{
  return unit;
}}

fn probe(a: &Slots<u64>, f1: Bool, f2: Bool, f3: Bool) -> result: unit reads(a.cap), reads(a.len) {{
  let c = a^.cap;
  let l = a^.len;
{known}  let r = l;
  if f1 {{
    set r = c;
  }}
  let s = l;
  if f2 {{
    set s = c;
  }}
  let t = r;
  if f3 {{
    set t = s;
  }}
  need(n: t, most: c);
  return unit;
}}
"
    )
}

fn payload(relation: &str) -> String {
    format!(
        "enum Held {{
  One(window: Ring<u64, 8>);
  Nothing();
}}

fn probe(a: &Held, b: &Held, f1: Bool, f2: Bool, f3: Bool) -> result: unit reads(a), reads(b) {{
  let r = a;
  if f1 {{
    set r = b;
  }}
  let s = a;
  if f2 {{
    set s = b;
  }}
  let w = r;
  if f3 {{
    set w = s;
  }}
  match w^ {{
    One(window: x) => {{
      invariant last: {relation};
    }}
    Nothing() => {{
    }}
  }}
  return unit;
}}
"
    )
}

const MAKE: &str = "fn make(n: u64) -> result: Ring<u64, 8> pure {
  let made = ring_new::<u64, 8>();
  return move made;
}

fn perhaps(n: u64) -> result: Option<Ring<u64, 8>> pure {
  let made = make(n: n);
  return Some<Ring<u64, 8>>(value: move made);
}

";

/// A result whose payload is one of four windows, by cases.
fn routed(most: &str) -> String {
    format!(
        "{MAKE}fn probe(f1: Bool, f2: Bool, f3: Bool) -> result: Option<Ring<u64, 8>> pure contract {{
  ensures when Some(value: got): got.head <= {most};
}} {{
  let w = if f3 {{
    let r = if f1 {{
      let a = make(n: 1_u64);
      give move a;
    }} else {{
      let b = make(n: 2_u64);
      give move b;
    }}
    give move r;
  }} else {{
    let s = if f2 {{
      let c = make(n: 3_u64);
      give move c;
    }} else {{
      let d = make(n: 4_u64);
      give move d;
    }}
    give move s;
  }}
  return Some<Ring<u64, 8>>(value: move w);
}}
"
    )
}

/// As [`routed`], with the whole result by cases.
fn routed_whole(most: &str) -> String {
    format!(
        "{MAKE}fn probe(f1: Bool, f2: Bool, f3: Bool) -> result: Option<Ring<u64, 8>> pure contract {{
  ensures when Some(value: got): got.head <= {most};
}} {{
  let w = if f3 {{
    let r = if f1 {{
      let a = perhaps(n: 1_u64);
      give move a;
    }} else {{
      let b = perhaps(n: 2_u64);
      give move b;
    }}
    give move r;
  }} else {{
    let s = if f2 {{
      let c = perhaps(n: 3_u64);
      give move c;
    }} else {{
      let d = perhaps(n: 4_u64);
      give move d;
    }}
    give move s;
  }}
  return move w;
}}
"
    )
}

/// A range requirement whose conclusion reads the window through the payload
/// of a place three joins chose.
fn ranged(most: &str) -> String {
    let body = payload("0_u64 <= 0_u64");
    let start = body.find("  match w^ {").expect("the match");
    let source = format!("{}  within(h: w);\n  return unit;\n}}\n", &body[..start]);
    source.replace(
        "fn probe(",
        &format!("fn within(h: &Held) -> result: unit pure contract {{\n  requires forall most(k in 0_u64..1_u64) when h^ is One: h^.One.window.head <= {most};\n}} {{\n  return unit;\n}}\n\nfn probe("),
    )
}

const REPORTED: &str = "fn probe(i: u64) -> result: unit pure contract {
  requires forall same(k in 0_u64..4_u64): i < 2_u64;
} {
  let boxed = box_array_filled::<u64>(count: 2_u64, value: 1_u64);
  invariant small: i < 2_u64 {
    use same(boxed.inner.len);
  }
  return unit;
}
";

#[test]
fn item_2036_verdicts() {
    let programs = [
        ("6 the measure's bound alone", carried("", "n <= most")),
        ("6 one less", carried("", "n < most")),
        ("7 routed payload", routed("8_u64")),
        ("7 routed payload, one less", routed("7_u64")),
        ("7 routed whole", routed_whole("8_u64")),
        ("7 routed whole, one less", routed_whole("7_u64")),
        ("7 ranged payload path", ranged("8_u64")),
        ("7 ranged payload path, one less", ranged("7_u64")),
    ];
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
