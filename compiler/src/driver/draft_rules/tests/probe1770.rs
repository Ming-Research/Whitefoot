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
    let float = |clauses: &str| format!("fn f(v: f64, x: u64, y: u64, flag: Bool, xs: &[f64]) -> r: u64 pure contract {{\n{clauses}}} {{\n  return 0_u64;\n}}\n");
    let list = "enum List {\n  Cons(next: Box<List>);\n  Nil();\n}\n\n";
    let cases: Vec<(&str, String)> = vec![
        ("1a fge bare", float("  requires fge(v, 0.0_f64);\n")),
        ("1b fge is True", float("  requires fge(v, 0.0_f64) is True;\n")),
        ("1c bnot fge", float("  requires bnot(fge(v, 0.0_f64));\n")),
        ("1d define bare", float("  define ok = fge(v, 0.0_f64);\n  requires ok;\n")),
        ("1e define is True", float("  define ok = fge(v, 0.0_f64);\n  requires ok is True;\n")),
        ("1f fge == flag", float("  requires fge(v, 0.0_f64) == flag;\n")),
        ("1g guard fge", float("  requires forall g(k in 0_u64..xs^.len) when fge(xs^[k], 0.0_f64): k <= x;\n")),
        ("1h guard fge is True", float("  requires forall g(k in 0_u64..xs^.len) when fge(xs^[k], 0.0_f64) is True: k <= x;\n")),
        ("1i call proves", "fn need(v: f64) -> r: u64 pure contract {\n  requires fge(v, 0.0_f64);\n} {\n  return 0_u64;\n}\n\nfn give_it(v: f64) -> r: u64 pure {\n  let ok = fge(v, 0.0_f64);\n  if ok {\n    return need(v: v);\n  }\n  return 1_u64;\n}\n".to_owned()),
        ("4a define == flag", float("  define below = x < y;\n  requires below == flag;\n")),
        ("4b define != flag", float("  define below = x < y;\n  requires below != flag;\n")),
        ("4c bnot bxor is True", float("  define below = x < y;\n  requires bnot(bxor(below, flag is True));\n")),
        ("4d bnot bxor bare", float("  define below = x < y;\n  requires bnot(bxor(below, flag));\n")),
        ("4e two defines", float("  define below = x < y;\n  define above = y < x;\n  requires below == above;\n")),
        ("5a recursive drop", format!("{list}fn f(list: List) -> r: u64 pure {{\n  return 0_u64;\n}}\n")),
        ("5b recursive drop bound", format!("{list}fn g(list: List) -> r: unit pure {{\n  release::<List>(value: move list);\n  return unit;\n}}\n")),
        ("5c recursive nodrop", "nodrop struct Token {\n  id: u64;\n}\n\nenum List {\n  Cons(next: Box<List>, token: Token);\n  Nil();\n}\n\nfn f(list: List) -> r: u64 pure {\n  return 0_u64;\n}\n".to_owned()),
        ("8a entry result subscript", "fn f(buf: &Array<u64, 4>) -> r: u64 writes(buf) contract {\n  ensures r < 4_u64;\n  ensures buf^[0_u64] == entry(buf^[r]);\n} {\n  let first = buf^[0_u64];\n  set buf^[0_u64] = first;\n  return 0_u64;\n}\n".to_owned()),
        ("8b entry referent subscript", "fn f(buf: &Array<u64, 4>, cur: &u64) -> r: u64 writes(buf), writes(cur) contract {\n  requires cur^ < 4_u64;\n  ensures cur^ == 0_u64;\n  ensures r == entry(buf^[cur^]);\n} {\n  let first = buf^[0_u64];\n  set buf^[0_u64] = 7_u64;\n  set cur^ = 0_u64;\n  return first;\n}\n".to_owned()),
        ("9a two undefined reads", "fn f(a: &[u64], b: &[u64], i: u64, j: u64) -> r: u64 pure contract {\n  requires a^[i] <= b^[j];\n} {\n  return 0_u64;\n}\n".to_owned()),
        ("9b nested undefined reads", "fn f(a: &[u64], b: &[u64], i: u64) -> r: u64 pure contract {\n  requires a^[b^[i]] <= 3_u64;\n} {\n  return 0_u64;\n}\n".to_owned()),
        ("10a relation over 4096", format!("fn f(a: u64, b: u64) -> r: u64 pure contract {{\n  requires {} <= b;\n}} {{\n  return 0_u64;\n}}\n", sum(4200))),
        ("10b conclusions together over", format!("fn f(a: u64, b: u64) -> r: u64 pure contract {{\n  requires forall g(k in 0_u64..b): k + {} <= b, k + {} <= b + 1_u64;\n}} {{\n  return 0_u64;\n}}\n", sum(1200), sum(1200))),
        ("10c range end over", format!("fn f(a: u64, b: u64) -> r: u64 pure contract {{\n  requires forall g(k in 0_u64..{}): k <= b;\n}} {{\n  return 0_u64;\n}}\n", sum(4200))),
        ("11 own loop", include_str!("../../../../../tests/conformance/cases/range4-neg-own-loop-invariant.wf").split("\nfn main()").next().expect("items").to_owned()),
        ("12a const literal type", "const a: u16 = 5_u8;\n".to_owned()),
        ("12b const name type", "const a: u8 = 5_u8;\n\nconst b: u16 = a;\n".to_owned()),
        ("13a two refused", "struct Pair<A, B> {\n  a: A;\n  b: B;\n}\n\nfn f(p: &Pair<Slots<u64>, Ring<u64>>) -> r: u64 pure {\n  return 0_u64;\n}\n".to_owned()),
        ("13b refused below declaration", "struct Hold<A> {\n  first: Array<A, 2>;\n  second: Option<A>;\n}\n\nfn f(p: &Hold<Slots<u64>>) -> r: u64 pure {\n  return 0_u64;\n}\n".to_owned()),
        ("15 minus unsigned", "fn value() -> x: u8 pure {\n  return -1_u8;\n}\n".to_owned()),
        ("6 order", "fn f(y: &u64, x: &u64) -> r: u64 writes(y), reads(x) {\n  set y^ = 1_u64;\n  return x^;\n}\n".to_owned()),
        ("6b root and order", "fn f(y: &u64, x: u64) -> r: u64 writes(y), reads(x) {\n  set y^ = 1_u64;\n  return x;\n}\n".to_owned()),
    ];
    let mut out = String::new();
    for (name, items) in cases {
        let source = format!("{items}{MAIN}");
        for rules in [RuleSet::Active, RuleSet::Draft] {
            out.push_str(&format!("## {name} [{rules:?}]\n      {}\n", shown(&source, rules)));
        }
    }
    panic!("{out}");
}
