//! Temporary (#1855): prints what each rule set says of each reported form.

use super::{MAIN, judge, span};
use crate::RuleSet;
use crate::semantic::draft_decisions::decisions;

const RUNS: &str = "a: &[Slots<u8, 8>], b: &[Slots<u8, 8>], i: u64";
const BOUNDS: &str = "  requires i < b^.len;\n  requires b^[i].len < a^.len;\n";

fn f(params: &str, result: &str, contract: &str, body: &str) -> String {
    format!("fn probe({params}) -> {result} pure contract {{\n{contract}}} {{\n{body}}}\n")
}

#[test]
fn probe_1855() {
    let zero = "  return 0_u64;\n";
    let nest = |contract: &str, body: &str| f(RUNS, "r: u64", &format!("{BOUNDS}{contract}"), &format!("{body}{zero}"));
    let forever = "  loop @l {\n    continue @l;\n  }\n";
    let words = |contract: &str| f("source: &[u64], i: u64", "r: u64", contract, zero);
    let interface = |contract: &str| format!("interface Gauge {{\n  fn apply(x: u64) -> r: u64 pure contract {{\n{contract}  }};\n}}\n");
    let endpoint = |upper: &str, bound: &str| f(RUNS, "r: u64", &format!("{BOUNDS}{bound}"), &format!("  let n = 0_u64;\n  for (k in 0_u64..{upper}) {{\n    set n = n +wrap 1_u64;\n  }}\n  return n;\n"));
    let split = "  requires 5_u64 <= x;\n  ensures r <= 3_u64;\n  ensures x <= r;\n";
    let programs: Vec<(&str, String)> = vec![
        ("1a local invariant nested", nest("", "  invariant low: 0_u64 <= a^[b^[i].len].len;\n")),
        ("1b step nested", nest("", "  invariant low: 0_u64 <= i {\n    use (0_u64 <= a^[b^[i].len].len);\n  }\n")),
        ("1c local invariant nested unprovable", nest("", "  invariant low: 4_u64 <= a^[b^[i].len].len;\n")),
        ("1d define nested in requires", nest("  define w = a^[b^[i].len].len;\n  requires w <= 3_u64;\n", "")),
        ("1e define nested in ensures", nest("  define w = a^[b^[i].len].len;\n  ensures r <= w;\n", "")),
        ("1f define used as offset, itself a read", nest("  define at = b^[i].len;\n  requires a^[at].len <= 3_u64;\n", "")),
        ("1g range requires nested", nest("  requires forall small(k in 0_u64..a^[b^[i].len].len): a^[b^[i].len][k] < 4_u8;\n", "")),
        ("1h range requires nested unbounded", f(RUNS, "r: u64", "  requires forall small(k in 0_u64..a^[b^[i].len].len): a^[b^[i].len][k] < 4_u8;\n", zero)),
        ("1i range requires nested end only", nest("  requires forall small(k in 0_u64..a^[b^[i].len].len): k < 9_u64;\n", "")),
        ("2a split contradiction, diverging", f("x: u64", "r: u64", split, forever)),
        ("2b split contradiction, returning", f("x: u64", "r: u64", split, zero)),
        ("2c post only contradiction, diverging", f("x: u64", "r: u64", "  ensures r < x;\n  ensures x <= r;\n", forever)),
        ("2d requirements contradictory", f("x: u64", "r: u64", "  requires x < 3_u64;\n  requires 5_u64 <= x;\n  ensures r <= 3_u64;\n", forever)),
        ("2e legal control, diverging", f("x: u64", "r: u64", "  requires 5_u64 <= x;\n  ensures r <= 3_u64;\n", forever)),
        ("2f range with requirement, diverging", f("v: &[u64]", "r: u64", "  requires 2_u64 < v^.len;\n  requires v^[0_u64] == 9_u64;\n  ensures forall small(k in 0_u64..v^.len): v^[k] < 4_u64;\n", forever)),
        ("2g two ranges, diverging", f("v: &[u64]", "r: u64", "  requires 2_u64 < v^.len;\n  ensures forall small(k in 0_u64..v^.len): v^[k] < 4_u64;\n  ensures forall big(k in 0_u64..v^.len): 5_u64 <= v^[k];\n", forever)),
        ("2h interface split", interface(&split.replace("  ", "    "))),
        ("2i interface post only", interface("    ensures r < x;\n    ensures x <= r;\n")),
        ("2j routed split, diverging", f("x: u64", "r: Option<u64>", "  requires 5_u64 <= x;\n  ensures when Some(value: v): v <= 3_u64;\n  ensures when Some(value: v): x <= v;\n", forever)),
        ("2k routed one of each route, diverging", f("x: u64", "r: Result<u64, u64>", "  requires 5_u64 <= x;\n  ensures when Ok(value: v): v <= 3_u64;\n  ensures when Err(error: e): x <= e;\n", forever)),
        ("2l nested clauses contradict", nest("  ensures a^[b^[i].len].len < r;\n  ensures r < a^[b^[i].len].len;\n", "").replace(zero, forever)),
        ("3a endpoint a[b.len].len", endpoint("a^[b^.len].len", "  requires b^.len < a^.len;\n")),
        ("3b endpoint a[b[i].len].len", endpoint("a^[b^[i].len].len", "")),
        ("3c endpoint a[i].len", endpoint("a^[i].len", "  requires i < a^.len;\n")),
        ("3d endpoint a[b.len].len unbounded", endpoint("a^[b^.len].len", "")),
        ("4a define sum", words("  define at = i + 1_u64;\n  requires i < 9_u64;\n  requires at < source^.len;\n  requires source^[at] == 1_u64;\n")),
        ("4b define iand", words("  define at = iand(i, 1_u64);\n  requires at < source^.len;\n  requires source^[at] == 1_u64;\n")),
        ("4c define wrap", words("  define at = i +wrap 1_u64;\n  requires at < source^.len;\n  requires source^[at] == 1_u64;\n")),
        ("4d define sum in ensures", words("  define at = i + 1_u64;\n  requires i < 9_u64;\n  requires at < source^.len;\n  requires source^[at] == 0_u64;\n  ensures r == source^[at];\n")),
        ("4e define sum unbounded", words("  define at = i + 1_u64;\n  requires i < 9_u64;\n  requires source^[at] == 1_u64;\n")),
        ("4f define sum may overflow", words("  define at = i + 1_u64;\n  requires at < source^.len;\n  requires source^[at] == 1_u64;\n")),
        ("4g define sum measured", nest("  define at = i + 1_u64;\n  requires at < a^.len;\n  requires a^[at].len == 1_u64;\n", "")),
        ("4h define sum in range", words("  define at = i + 1_u64;\n  requires i < 9_u64;\n  requires at < source^.len;\n  requires forall small(k in 0_u64..source^[at]): k < 9_u64;\n")),
        ("4i define division", words("  define at = i / 2_u64;\n  requires at < source^.len;\n  requires source^[at] == 1_u64;\n")),
        ("4j field sum", f("source: &[u64], i: u64", "r: u64", "  define at = i + 0_u64;\n  requires at < source^.len;\n  requires source^[at] == 1_u64;\n", zero)),
        ("5a no ensures", f("d: u64", "d3: u64", "  define d3 = d + 0_u64;\n  requires d3 < 9_u64;\n", zero)),
        ("5b plain ensures", f("d: u64", "d3: u64", "  define d3 = d + 0_u64;\n  requires d3 < 9_u64;\n  ensures d <= 9_u64;\n", zero)),
        ("5c only routed", f("d: u64", "d3: Option<u64>", "  define d3 = d + 0_u64;\n  requires d3 < 9_u64;\n  ensures when Some(value: v): v <= 9_u64;\n", "  return Some<u64>(value: 0_u64);\n")),
        ("5d other name", f("d: u64", "r: u64", "  define d3 = d + 0_u64;\n  requires d3 < 9_u64;\n", zero)),
        ("5e result named as parameter", "fn probe(d: u64) -> d: u64 pure {\n  return 0_u64;\n}\n".to_owned()),
        ("5f two results of one name", "fn probe(d: u64) -> (r: u64, r: u64) pure {\n  return 0_u64, 0_u64;\n}\n".to_owned()),
        ("5g list, define clash", f("d: u64", "(r: u64, d3: u64)", "  define d3 = d + 0_u64;\n  requires d3 < 9_u64;\n", "  return 0_u64, 0_u64;\n")),
        ("5h interface define clash", interface("    define r = x + 0_u64;\n    requires r < 9_u64;\n")),
        ("5i interface parameter clash", interface("").replace("-> r", "-> x").replace(" contract {\n  }", "")),
        ("5j result named as body let", "fn probe(d: u64) -> r: u64 pure {\n  let r = 0_u64;\n  return r;\n}\n".to_owned()),
    ];
    for (name, items) in programs {
        let source = format!("{items}{MAIN}");
        for rules in [RuleSet::Active, RuleSet::Draft] {
            let (verdict, made) = decisions(|| judge(&source, rules));
            let text = match verdict {
                Ok(()) => "ACCEPTED".to_owned(),
                Err(failure) => {
                    let at = if failure.source_coordinate().is_some() { span(&failure) } else { 0..0 };
                    format!("{:?} {:?} at `{}` :: {}", failure.kind(), failure.rule_id(), source.get(at).unwrap_or("?").replace('\n', " ").chars().take(70).collect::<String>(), failure.to_string().replace('\n', " | ").chars().take(330).collect::<String>())
                }
            };
            let made = made.iter().filter(|(function, _)| function.starts_with("probe")).map(|(_, made)| format!("{made:?}")).collect::<Vec<_>>().join(",").chars().take(160).collect::<String>();
            println!("PROBE {name} [{rules:?}] {text} {{{made}}}");
        }
    }
}
