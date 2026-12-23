//! A probe of work 1770, removed after its one run: the verdict of each small
//! program under both rule sets.
use super::{MAIN, judge};
use crate::RuleSet;

fn shown(source: &str, rules: RuleSet) -> String {
    match judge(source, rules) {
        Ok(()) => "ACCEPT".to_owned(),
        Err(failure) => failure.to_string().chars().take(900).collect::<String>().replace('\n', "\n      "),
    }
}

fn sum(terms: usize) -> String {
    vec!["a"; terms].join(" + ")
}

#[test]
fn probe_verdicts() {
    let cases: Vec<(&str, String)> = vec![
        ("2d type range invariant", "struct Span {\n  n: u64;\n  m: u64;\n  invariant(s): forall f(q in 0_u64..s.n): q <= s.m;\n}\n\nfn inner(s: Span, v: u64) -> r: u64 pure contract {\n  requires v < s.n;\n} {\n  let m = s.m;\n  invariant small: v <= m {\n    use f(s, v);\n  }\n  return m;\n}\n".to_owned()),
        ("6c two writes out of order", "fn f(y: &u64, x: &u64) -> r: u64 writes(x), writes(y) {\n  set y^ = 1_u64;\n  set x^ = 1_u64;\n  return 0_u64;\n}\n".to_owned()),
        ("6d two reads out of order", "fn f(y: &u64, x: &u64) -> r: u64 reads(x), reads(y) {\n  let a = y^;\n  let b = x^;\n  return a;\n}\n".to_owned()),
        ("6e fields out of order", "struct Two {\n  a: u64;\n  b: u64;\n}\n\nfn f(t: &Two) -> r: u64 writes(t.b), writes(t.a) {\n  set t^.a = 1_u64;\n  set t^.b = 1_u64;\n  return 0_u64;\n}\n".to_owned()),
        ("6f repeated and order", "fn f(y: &u64, x: &u64) -> r: u64 writes(y), reads(x), reads(x) {\n  set y^ = 1_u64;\n  return x^;\n}\n".to_owned()),
        ("8c entry subscript by result", "fn probe(rows: &Slots<Slots<u8, 8>, 4>) -> r: u64 writes(rows.next), writes(rows.len) contract {\n  requires rows^.len < rows^.cap;\n  requires rows^.len > 0_u64;\n  ensures 0_u64 <= entry(rows)^[r].len;\n} {\n  let fresh = slots_new::<u8, 8>();\n  place_back(window: rows, value: move fresh);\n  return 0_u64;\n}\n".to_owned()),
        ("8d entry around subscript", "fn probe(rows: &Slots<Slots<u8, 8>, 4>) -> r: u64 writes(rows.next), writes(rows.len) contract {\n  requires rows^.len < rows^.cap;\n  requires rows^.len > 0_u64;\n  ensures 0_u64 <= entry(rows^[r].len);\n} {\n  let fresh = slots_new::<u8, 8>();\n  place_back(window: rows, value: move fresh);\n  return 0_u64;\n}\n".to_owned()),
        ("9c two undefined left and right", "fn probe(a: &[Slots<u8, 8>], b: &[Slots<u8, 8>], i: u64, j: u64) -> r: u64 pure contract {\n  requires a^[i].len <= b^[j].len;\n} {\n  return 0_u64;\n}\n".to_owned()),
        ("9d two undefined nested", "fn probe(a: &[Slots<Slots<u8, 8>, 4>], i: u64, j: u64) -> r: u64 pure contract {\n  requires a^[i][j].len <= 3_u64;\n} {\n  return 0_u64;\n}\n".to_owned()),
        ("9e subscript is a read", "fn probe(a: &[Slots<u8, 8>], b: &[Slots<u8, 8>], i: u64) -> r: u64 pure contract {\n  requires a^[b^[i].len].len <= 3_u64;\n} {\n  return 0_u64;\n}\n".to_owned()),
        ("13c the type itself", "fn f(x: Array<Slots<u64>, 2>) -> r: u64 pure {\n  return 0_u64;\n}\n".to_owned()),
        ("13d below an argument", "struct Pair<A, B> {\n  a: A;\n  b: B;\n}\n\nfn f(x: Pair<Array<Slots<u64>, 2>, Ring<u64>>) -> r: u64 pure {\n  return 0_u64;\n}\n".to_owned()),
        ("13e order of parameters and fields", "struct Pair<A, B> {\n  first: B;\n  second: A;\n}\n\nfn f(x: Pair<Slots<u64>, Ring<u64>>) -> r: u64 pure {\n  return 0_u64;\n}\n".to_owned()),
    ];
    report(cases);
}

fn report(cases: Vec<(&str, String)>) {
    let mut out = String::new();
    for (name, items) in cases {
        let source = format!("{items}{MAIN}");
        for rules in [RuleSet::Active, RuleSet::Draft] {
            let line = format!("## {name} [{rules:?}]\n      {}\n", shown(&source, rules));
            out.push_str(&line);
        }
    }
    panic!("{out}");
}
