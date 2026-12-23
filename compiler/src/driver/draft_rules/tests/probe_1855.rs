//! Temporary (#1855): prints what each rule set says of each reported form.

use super::{MAIN, judge, span};
use crate::RuleSet;
use crate::semantic::draft_decisions::decisions;


fn f(params: &str, result: &str, contract: &str, body: &str) -> String {
    format!("fn probe({params}) -> {result} pure contract {{\n{contract}}} {{\n{body}}}\n")
}

#[test]
fn probe_1855() {
    let slots = "source: &[Slots<u8, 8>], i: u64";
    let four = |define: &str, contract: &str, body: &str| f(slots, "r: u64", &format!("{define}{contract}"), body);
    let zero = "  return 0_u64;\n";
    let bound = "  requires at < source^.len;\n  requires source^[at].len == 1_u64;\n";
    let next = "  let n = i + 1_u64;\n  return n;\n";
    let twice = "  let n = i * 2_u64;\n  return n;\n";
    let span_type = "struct Span {\n  start: u64;\n  end: u64;\n  invariant ordered(span): span.start <= span.end;\n}\n\n";
    let member = |head: &str, contract: &str| format!("{span_type}interface Gauge {{\n  fn apply({head} pure contract {{\n{contract}  }};\n}}\n");
    let programs: Vec<(&str, String)> = vec![
        ("A1 ten minus i", four("  define at = 10_u64 - i;\n", bound, zero)),
        ("A2 masked i+1", four("  define t = i + 1_u64;\n  define at = iand(t, 7_u64);\n", bound, zero)),
        ("A3 masked i*2", four("  define t = i * 2_u64;\n  define at = iand(t, 7_u64);\n", bound, zero)),
        ("A4 masked i+1, body owes i+1 (must reject)", four("  define t = i + 1_u64;\n  define at = iand(t, 7_u64);\n", bound, next)),
        ("A5 no contract, body owes i+1 (must reject)", format!("fn probe(i: u64) -> r: u64 pure {{\n{next}}}\n")),
        ("A6 i+1 compared only, body owes i+1 (must reject)", f("i: u64, m: u64", "r: u64", "  define t = i + 1_u64;\n  requires m <= t;\n", next)),
        ("A7 i+1 subscript, body owes i+1", four("  define at = i + 1_u64;\n", bound, next)),
        ("A8 i*2 compared only, body owes i*2 (must reject)", f("i: u64, m: u64", "r: u64", "  define t = i * 2_u64;\n  requires m <= t;\n", twice)),
        ("A9 ten minus i in a range clause", four("  define at = 10_u64 - i;\n", "  requires at < source^.len;\n  requires forall small(k in 0_u64..source^[at].len): k < 9_u64;\n", zero)),
        ("A10 i*2 in a range clause", four("  define at = i * 2_u64;\n", "  requires at < source^.len;\n  requires forall small(k in 0_u64..source^[at].len): k < 9_u64;\n", zero)),
        ("A11 ten minus i, bounded", four("  define at = 10_u64 - i;\n  requires i <= 10_u64;\n", bound, zero)),
        ("A12 ten minus i in a range clause, bounded", four("  define at = 10_u64 - i;\n  requires i <= 10_u64;\n", "  requires at < source^.len;\n  requires forall small(k in 0_u64..source^[at].len): k < 9_u64;\n", zero)),
        ("A13 range clause at i + 1_u64 used by the body", four("  define at = i + 1_u64;\n", "  requires i < 3_u64;\n  requires at < source^.len;\n  requires forall small(k in 0_u64..source^[at].len): k <= 3_u64;\n", "  let spot = i + 1_u64;\n  let last = 0_u64;\n  let n = source^[spot].len;\n  for (k in 0_u64..n) {\n    let z = 3_u64 - k;\n    set last = z;\n  }\n  return last;\n").replace(" pure contract", " reads(source) contract")),
        ("A13b the same without the clause (must reject)", four("", "  requires i < 3_u64;\n  requires 6_u64 <= source^.len;\n", "  let spot = i + 1_u64;\n  let last = 0_u64;\n  let n = source^[spot].len;\n  for (k in 0_u64..n) {\n    let z = 3_u64 - k;\n    set last = z;\n  }\n  return last;\n").replace(" pure contract", " reads(source) contract")),
        ("A14 range clause at i * 2_u64 used by the body", four("  define at = i * 2_u64;\n", "  requires i < 3_u64;\n  requires at < source^.len;\n  requires forall small(k in 0_u64..source^[at].len): k <= 3_u64;\n", "  let spot = i * 2_u64;\n  let last = 0_u64;\n  let n = source^[spot].len;\n  for (k in 0_u64..n) {\n    let z = 3_u64 - k;\n    set last = z;\n  }\n  return last;\n").replace(" pure contract", " reads(source) contract")),
        ("A14b the same without the clause (must reject)", four("", "  requires i < 3_u64;\n  requires 6_u64 <= source^.len;\n", "  let spot = i * 2_u64;\n  let last = 0_u64;\n  let n = source^[spot].len;\n  for (k in 0_u64..n) {\n    let z = 3_u64 - k;\n    set last = z;\n  }\n  return last;\n").replace(" pure contract", " reads(source) contract")),
        ("B1 readonly field endpoint", "public struct Node {\n  public readonly count: u64;\n  tag: u64;\n}\n\nfn probe(nodes: &[Node], b: &[u8]) -> r: u64 reads(nodes) contract {\n  requires b^.len < nodes^.len;\n} {\n  let n = 0_u64;\n  for (k in 0_u64..nodes^[b^.len].count) {\n    set n = n +wrap 1_u64;\n  }\n  return n;\n}\n".to_owned()),
        ("B2 readonly field endpoint, plain", "public struct Node {\n  public readonly count: u64;\n  tag: u64;\n}\n\nfn probe(nodes: &[Node], i: u64) -> r: u64 reads(nodes) contract {\n  requires i < nodes^.len;\n} {\n  let n = 0_u64;\n  for (k in 0_u64..nodes^[i].count) {\n    set n = n +wrap 1_u64;\n  }\n  return n;\n}\n".to_owned()),
        ("C1 result against its type", member("x: u64) -> s: Span", "    ensures s.end < s.start;\n")),
        ("C2 requirement against its type", member("s: Span) -> r: u64", "    requires s.end < s.start;\n    ensures r < 1_u64;\n    ensures 2_u64 <= r;\n")),
    ];
    for (name, items) in programs {
        let source = format!("{items}{MAIN}");
        for rules in [RuleSet::Active, RuleSet::Draft] {
            let (verdict, made) = decisions(|| judge(&source, rules));
            let text = match verdict {
                Ok(()) => "ACCEPTED".to_owned(),
                Err(failure) => {
                    let at = if failure.source_coordinate().is_some() { span(&failure) } else { 0..0 };
                    format!("{:?} {:?} at `{}` :: {}", failure.kind(), failure.rule_id(), source.get(at).unwrap_or("?").replace('\n', " ").chars().take(70).collect::<String>(), failure.to_string().replace('\n', " | ").chars().take(300).collect::<String>())
                }
            };
            let made = made.iter().filter(|(function, _)| function.starts_with("probe")).map(|(_, made)| format!("{made:?}")).collect::<Vec<_>>().join(",").chars().take(160).collect::<String>();
            println!("PROBE {name} [{rules:?}] {text} {{{made}}}");
        }
    }
}
