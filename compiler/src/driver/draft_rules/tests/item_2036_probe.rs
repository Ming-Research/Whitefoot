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

/// Two joins over what each of two branches sets, `start` before the first and
/// `again` between them, or one.
fn chosen(goal: &str, start: &str, (first, again): (&str, &str), arm: &str, wanted: &str, joins: usize) -> String {
    let branch = |flag: &str, name: &str| format!("  if {flag} {{\n{}  }}\n", arm.replace("NAME", name));
    let one = branch("f1", "p");
    let two = branch("f2", "q");
    let body = if joins == 1 {
        format!("{start}{first}{one}  need({});\n", wanted.replace("END", "p"))
    } else {
        format!("{start}{first}{one}{again}{two}{CHOOSE}  need({});\n", wanted.replace("END", "t"))
    };
    let effects = if body.contains("place_back") { "writes(a)" } else { "reads(a.cap), reads(a.len), reads(b.cap), reads(b.len)" };
    format!("{}fn probe(a: &Slots<u64>, b: &Slots<u64>, f0: Bool, f1: Bool, f2: Bool, f3: Bool) -> result: unit {effects} {{\n{body}  return unit;\n}}\n", need(goal))
}

/// The programs whose only statement that the length is at most the capacity
/// is the measure's own bound: the window is one a branch chose.
fn by_cases(goal: &str) -> Vec<(String, String)> {
    let window = "  let w = a;\n  if f0 {\n    set w = b;\n  }\n";
    let outside = format!("{window}  let c = w^.cap;\n");
    let mut out = Vec::new();
    for joins in [1, 3] {
        let mut add = |name: &str, text: String| out.push((format!("chosen {name}, {joins}"), text));
        add("plain", chosen(goal, &outside, ("  let p = c;\n", "  let q = c;\n"), "    let m = w^.len;\n    set NAME = m;\n", "n: END, most: c", joins));
        add("field", chosen(goal, &outside, ("  let p = Count(n: c);\n", "  let q = Count(n: c);\n"), "    let m = w^.len;\n    set NAME = Count(n: m);\n", "n: END.n, most: c", joins));
        add("pair", chosen(goal, window, ("  let p = Both(n: 0_u64, most: 0_u64);\n", "  let q = Both(n: 0_u64, most: 0_u64);\n"), "    let m = w^.len;\n    let k = w^.cap;\n    set NAME = Both(n: m, most: k);\n", "n: END.n, most: END.most", joins));
        add("pair chosen inside", chosen(goal, "", ("  let p = Both(n: 0_u64, most: 0_u64);\n", "  let q = Both(n: 0_u64, most: 0_u64);\n"), "    let w = a;\n    if f0 {\n      set w = b;\n    }\n    let m = w^.len;\n    let k = w^.cap;\n    set NAME = Both(n: m, most: k);\n", "n: END.n, most: END.most", joins));
        add("row inside", chosen(goal, "  let c = a^.cap;\n", ("  let p = Count(n: c);\n", "  let q = Count(n: c);\n"), "    if f0 {\n      if a^.len < a^.cap {\n        place_back(window: a, value: 1_u64);\n      }\n    }\n    let m = a^.len;\n    set NAME = Count(n: m);\n", "n: END.n, most: c", joins));
    }
    let stated = out.iter().filter(|(name, _)| name.contains("pair")).map(|(name, text)| {
        let pad = "    let k = w^.cap;\n";
        assert!(text.contains(pad));
        (format!("{name}, stated"), text.replace(pad, &format!("{pad}    invariant known: m <= k;\n")))
    });
    let stated = stated.collect::<Vec<_>>();
    out.extend(stated);
    out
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
        programs.extend(by_cases(goal).into_iter().map(|(name, text)| (format!("{name}{control}"), text)));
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

/// A loop whose certificate holds without steps, and `step` in it, after
/// `boxed` moved or, with `live`, before.
fn certified(step: &str, live: bool) -> String {
    let release = "  release::<Box<Array<u64>>>(value: move boxed);\n";
    let (before, after) = if live { ("", release) } else { (release, "") };
    format!("fn probe(order: &[u64], out: &[u64]) -> result: unit writes(out) contract {{
  requires forall inv(k in 0_u64..order^.len): 0_u64 <= order^[k];
}} {{
  let boxed = box_array_filled::<u64>(count: 2_u64, value: 1_u64);
  let old = &boxed.inner;
{before}  let count = out^.len;
  for (
    k in 0_u64..count,
    apart(i, j) {{
      use {step};
    }}
  ) {{
    set out^[k] = k;
  }}
{after}  return unit;
}}
")
}

/// The same step in the proof block of an invariant of the body.
fn stepped(step: &str, live: bool) -> String {
    let release = "  release::<Box<Array<u64>>>(value: move boxed);\n";
    let (before, after) = if live { ("", release) } else { (release, "") };
    format!("fn probe(order: &[u64], n: u64) -> result: unit pure contract {{
  requires forall inv(k in 0_u64..order^.len): 0_u64 <= order^[k];
}} {{
  let boxed = box_array_filled::<u64>(count: 2_u64, value: 1_u64);
  let old = &boxed.inner;
{before}  invariant last: n <= n {{
    use {step};
  }}
{after}  return unit;
}}
")
}

#[test]
fn item_2036_certificates() {
    let mut table = String::new();
    for (what, place) in [("moved variable", "boxed.inner"), ("dead reference", "old^")] {
        for (form, step) in [
            ("named", format!("inv({place}[0_u64])")),
            ("named, length", format!("inv({place}.len)")),
            ("comparison", format!("({place}[0_u64] <= {place}[0_u64])")),
            ("comparison, length", format!("({place}.len <= {place}.len)")),
        ] {
            for live in [false, true] {
                for (kind, items) in [("apart", certified(&step, live)), ("invariant", stepped(&step, live))] {
                    let source = format!("{items}{MAIN}");
                    for rules in [RuleSet::Active, RuleSet::Draft] {
                        let (verdict, made) = decisions(|| judge(&source, rules));
                        let text = verdict.err().map_or_else(
                            || "accepted".to_owned(),
                            |failure| failure.to_string().lines().take(3).collect::<Vec<_>>().join(" / ").chars().take(330).collect(),
                        );
                        let made = made.iter().filter(|(function, _)| function.starts_with("probe")).map(|(_, made)| made).collect::<Vec<_>>();
                        table.push_str(&format!("== {kind} | {what} | {form} | {} | {rules:?} | {text} | {made:?}\n", if live { "still valid" } else { "after the move" }));
                    }
                }
            }
        }
    }
    panic!("\n{table}");
}

/// A loop whose certificate needs its first step, with `step` beside it, after
/// `boxed` moved and `w` was cleared or, with `live`, before.
fn needed(step: &str, live: bool) -> String {
    let release = "  release::<Box<Array<u64>>>(value: move boxed);\n  clear(window: w);\n";
    let (before, after) = if live { ("", release) } else { (release, "") };
    let step = if step.is_empty() { String::new() } else { format!("      use {step};\n") };
    format!("fn fill(out: &[u64], value: u64) -> r: unit writes(out) {{
  for (at in 0_u64..out^.len) {{
    set out^[at] = value;
  }}
  return unit;
}}

fn probe(bits: &[u64], order: &[u64], w: &Slots<u64, 4>, words: u64, count: u64) -> r: unit writes(bits), writes(w) contract {{
  requires words <= 65536_u64;
  requires count <= 4294967296_u64;
  requires w^.len == 1_u64;
  requires forall inv(k in 0_u64..order^.len): 0_u64 <= order^[k];
}} {{
  let total = words * count;
  if bits^.len == total {{
  }} else {{
    return unit;
  }}
  let boxed = box_array_filled::<u64>(count: 2_u64, value: 1_u64);
  let old = &boxed.inner;
  let slot = &w^[0_u64];
{before}  for (
    i in 0_u64..count,
    apart(a, b) {{
      use words times (a + 1_u64 <= b);
{step}    }}
  ) {{
    let start = words * i;
    let end = start + words;
    invariant within: end <= total {{
      use words times (i + 1_u64 <= count);
    }}
    fill(out: &bits^[start..end], value: i);
  }}
{after}  return unit;
}}
")
}

#[test]
fn item_2036_needed_certificates() {
    let mut table = String::new();
    let mut steps = vec![String::new()];
    for place in ["boxed.inner", "old^"] {
        steps.extend([
            format!("({place}[0_u64] <= {place}[0_u64])"),
            format!("({place}.len <= {place}.len)"),
            format!("({place}.len == 2_u64)"),
            format!("words times ({place}.len <= {place}.len)"),
            format!("inv({place}[0_u64])"),
        ]);
    }
    steps.extend(["(slot^ <= slot^)".to_owned(), "(w^[0_u64] <= w^[0_u64])".to_owned(), "inv(slot^)".to_owned()]);
    for step in steps {
        for live in [false, true] {
            let source = format!("{}{MAIN}", needed(&step, live));
            for rules in [RuleSet::Active, RuleSet::Draft] {
                let (verdict, made) = decisions(|| judge(&source, rules));
                let text = verdict.err().map_or_else(
                    || "accepted".to_owned(),
                    |failure| failure.to_string().replace('\n', " / ").chars().take(420).collect(),
                );
                let made = made.iter().filter(|(function, _)| function.starts_with("probe")).map(|(_, made)| made).collect::<Vec<_>>();
                table.push_str(&format!("== {step} | {} | {rules:?} | {text} | {made:?}\n", if live { "still valid" } else { "ended" }));
            }
        }
    }
    panic!("\n{table}");
}
