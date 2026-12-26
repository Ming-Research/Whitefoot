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

fn routed(most: &str) -> String {
    format!(
        "fn probe(a: Slots<u64, 8>, b: Slots<u64, 8>, c: Slots<u64, 8>, d: Slots<u64, 8>, f1: Bool, f2: Bool, f3: Bool) -> result: Option<Slots<u64, 8>> pure contract {{
  ensures when Some(value: got): got.len <= {most};
}} {{
  let r = if f1 {{
    give move a;
  }} else {{
    give move b;
  }}
  let s = if f2 {{
    give move c;
  }} else {{
    give move d;
  }}
  let w = if f3 {{
    give move r;
  }} else {{
    give move s;
  }}
  return Some<Slots<u64, 8>>(value: move w);
}}

"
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
        ("2 the reported program", REPORTED.to_owned()),
        ("2 a value outside the range", REPORTED.replace("count: 2_u64", "count: 4_u64")),
        ("5 literal slot", slot("&v^[0_u64]", "v^[0_u64]", "r^.inner[0_u64]")),
        ("5 slot i", slot("&v^[i]", "v^[i]", "r^.inner[0_u64]")),
        ("5 slot j, target i", slot("&v^[j]", "v^[i]", "r^.inner[0_u64]")),
        ("5 inside slot i", slot("&v^[i].inner", "v^[i]", "r^[0_u64]")),
        ("5 inside slot j, target i", slot("&v^[j].inner", "v^[i]", "r^[0_u64]")),
        ("5 joined target", joined("&y", "r^.inner[0_u64]")),
        ("5 joined target, x after", joined("&x", "inside^.inner[0_u64]")),
        ("5 joined target, inside x", joined("&x.inner", "inside^[0_u64]")),
        ("6 the measure's bound alone", carried("", "n <= most")),
        ("6 the bound stated too", carried("  invariant known: l <= c;\n", "n <= most")),
        ("6 one less", carried("", "n < most")),
        ("7 payload binder head", payload("x^.head <= 8_u64")),
        ("7 payload binder head, one less", payload("x^.head <= 7_u64")),
        ("7 payload path head", payload("w^.One.window.head <= 8_u64")),
        ("7 payload path head, one less", payload("w^.One.window.head <= 7_u64")),
        ("7 routed payload", routed("8_u64")),
        ("7 routed payload, one less", routed("7_u64")),
        (
            "1 a guard through an ended reference",
            include_str!("../../../../../tests/conformance/cases/ref2-neg-range-guard-after-clear.wf").to_owned(),
        ),
        (
            "1 a conclusion through an ended reference",
            include_str!("../../../../../tests/conformance/cases/ref2-neg-range-conclusion-after-clear.wf").to_owned(),
        ),
    ];
    let mut table = String::new();
    for (name, items) in programs {
        let source = if items.contains("fn main()") { items } else { format!("{items}{MAIN}") };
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
