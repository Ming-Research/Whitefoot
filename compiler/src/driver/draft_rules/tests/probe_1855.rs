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
    let _words = |contract: &str| f("source: &[u64], i: u64", "r: u64", contract, zero);
    let interface = |contract: &str| format!("interface Gauge {{\n  fn apply(x: u64) -> r: u64 pure contract {{\n{contract}  }};\n}}\n");
    let endpoint = |upper: &str, bound: &str| f(RUNS, "r: u64", &format!("{BOUNDS}{bound}"), &format!("  let n = 0_u64;\n  for (k in 0_u64..{upper}) {{\n    set n = n +wrap 1_u64;\n  }}\n  return n;\n"));
    let split = "  requires 5_u64 <= x;\n  ensures r <= 3_u64;\n  ensures x <= r;\n";
    let _ = (&zero, &interface, &split);
    let dnest = |define: &str, contract: &str| f(RUNS, "r: u64", &format!("{define}{BOUNDS}{contract}"), zero);
    let reads = |source: String| source.replace(" pure contract", " reads(a), reads(b) contract");
    let guarded = "  if x < 3_u64 {\n    return 0_u64;\n  }\n  loop @l {\n    continue @l;\n  }\n";
    let slots = "source: &[Slots<u8, 8>], i: u64";
    let four = |define: &str, contract: &str| f(slots, "r: u64", &format!("{define}{contract}"), zero);
    let caller = |body: &str, contract: &str| format!("{}\nfn probe_call(source: &[Slots<u8, 8>]) -> r: u64 reads(source) {{\n  if 1_u64 < source^.len {{\n    if source^[1_u64].len == 1_u64 {{\n      return probe(source: source, i: 0_u64);\n    }}\n  }}\n  return 0_u64;\n}}\n", four(body, contract));
    let sum = "  define at = i + 1_u64;\n";
    let bound = "  requires at < source^.len;\n";
    let one = "  requires source^[at].len == 1_u64;\n";
    let programs: Vec<(&str, String)> = vec![
        ("1d define nested in requires", dnest("  define w = a^[b^[i].len].len;\n", "  requires w <= 3_u64;\n")),
        ("1e define nested in ensures", dnest("  define w = a^[b^[i].len].len;\n", "  ensures r <= w;\n")),
        ("1f define read as offset", dnest("  define at = b^[i].len;\n", "  requires a^[at].len <= 3_u64;\n")),
        ("1f2 define read as offset in ensures", dnest("  define at = b^[i].len;\n", "  ensures r <= a^[at].len;\n")),
        ("1g define nested unbounded", f(RUNS, "r: u64", "  define w = a^[b^[i].len].len;\n  requires w <= 3_u64;\n", zero)),
        ("1h define nested unused", dnest("  define w = a^[b^[i].len].len;\n", "")),
        ("1i define nested in range", dnest("  define w = a^[b^[i].len].len;\n", "  requires forall small(k in 0_u64..w): k < 9_u64;\n")),
        ("1j define offset in range", dnest("  define at = b^[i].len;\n", "  requires forall small(k in 0_u64..a^[at].len): a^[at][k] < 9_u8;\n")),
        ("1k range element nested two", dnest("", "  requires forall small(k in 0_u64..a^.len): a^[b^[i].len].len < 9_u64;\n")),
        ("1l range three deep", dnest("", "  requires a^[b^[i].len].len < b^.len;\n  requires forall small(k in 0_u64..b^[a^[b^[i].len].len].len): k < 9_u64;\n")),
        ("1m range sum offset", dnest("", "  requires forall small(k in 0_u64..a^.len): a^[b^[i].len + 0_u64].len < 9_u64;\n")),
        ("1n range binder nested", dnest("", "  requires forall low(k in 0_u64..b^.len): b^[k].len < a^.len;\n  requires forall small(k in 0_u64..b^.len): a^[b^[k].len].len < 9_u64;\n")),
        ("1o range ensures nested", dnest("", "  ensures forall small(k in 0_u64..a^[b^[i].len].len): k < 9_u64;\n")),
        ("1p range binder element nested in value", f("p: &[u64], q: &[u64]", "r: u64", "  requires forall low(k in 0_u64..p^.len): p^[k] < q^.len;\n  requires forall small(k in 0_u64..p^.len): q^[p^[k]] < 9_u64;\n", zero)),
        ("2a guarded return, split", f("x: u64", "r: u64", split, guarded)),
        ("2a2 guarded return, control", f("x: u64", "r: u64", "  requires 5_u64 <= x;\n  ensures r <= 3_u64;\n", guarded)),
        ("2a3 guarded return, post only with range", f("v: &[u64], x: u64", "r: u64", "  requires 2_u64 < v^.len;\n  requires 5_u64 <= x;\n  ensures forall small(k in 0_u64..v^.len): v^[k] < 4_u64;\n  ensures forall big(k in 0_u64..v^.len): 5_u64 <= v^[k];\n", guarded)),
        ("2a4 guarded, nested clauses", f(&format!("{RUNS}, x: u64"), "r: u64", &format!("{BOUNDS}  requires 5_u64 <= x;\n  ensures a^[b^[i].len].len < r;\n  ensures r < a^[b^[i].len].len;\n"), guarded)),
        ("2a5 guarded, disequality", f("x: u64", "r: u64", "  requires 5_u64 <= x;\n  ensures r <= 0_u64;\n  ensures r != 0_u64;\n", guarded)),
        ("2a6 guarded, three terms", f("x: u64, y: u64", "r: u64", "  requires 5_u64 <= x;\n  ensures r + y <= 3_u64;\n  ensures 4_u64 <= y;\n", guarded)),
        ("2j guarded, routed split", f("x: u64", "r: Option<u64>", "  requires 5_u64 <= x;\n  ensures when Some(value: v): v <= 3_u64;\n  ensures when Some(value: v): x <= v;\n", &guarded.replace("return 0_u64", "return Some<u64>(value: 0_u64)"))),
        ("2k caller of a split contradiction derives anything", format!("{}\nfn probe_call(v: &[u64]) -> r: u64 reads(v) {{\n  let q = probe(x: 7_u64);\n  return v^[9_u64];\n}}\n", f("x: u64", "r: u64", split, guarded))),
        ("2l interface nested", format!("interface Gauge {{\n  fn apply({RUNS}) -> r: u64 pure contract {{\n{BOUNDS}    ensures a^[b^[i].len].len < r;\n    ensures r < a^[b^[i].len].len;\n  }};\n}}\n")),
        ("2m interface range contradiction", "interface Gauge {\n  fn apply(v: &[u64]) -> r: u64 pure contract {\n    requires 2_u64 < v^.len;\n    ensures forall small(k in 0_u64..v^.len): v^[k] < 4_u64;\n    ensures forall big(k in 0_u64..v^.len): 5_u64 <= v^[k];\n  };\n}\n".to_owned()),
        ("3a endpoint a[b.len].len", reads(endpoint("a^[b^.len].len", "  requires b^.len < a^.len;\n"))),
        ("3b endpoint a[b[i].len].len", reads(endpoint("a^[b^[i].len].len", ""))),
        ("3c endpoint a[i].len", endpoint("a^[i].len", "  requires i < a^.len;\n").replace(" pure contract", " reads(a) contract")),
        ("4a define sum", four(sum, &format!("  requires i < 9_u64;\n{bound}{one}"))),
        ("4a2 inline sum", four("", "  requires i + 1_u64 < source^.len;\n  requires source^[i + 1_u64].len == 1_u64;\n")),
        ("4a3 define sum called", caller(sum, &format!("  requires i < 9_u64;\n{bound}{one}"))),
        ("4b define iand", four("  define at = iand(i, 1_u64);\n", &format!("{bound}{one}"))),
        ("4b2 iand inline", four("", "  requires source^[iand(i, 1_u64)].len == 1_u64;\n")),
        ("4c define wrap", four("  define at = i +wrap 1_u64;\n", &format!("{bound}{one}"))),
        ("4d define sum in ensures", four(sum, &format!("  requires i < 9_u64;\n{bound}{one}  ensures r <= source^[at].len;\n"))),
        ("4e define sum unbounded", four(sum, one)),
        ("4f define minus", four("  define at = i - 1_u64;\n", &format!("  requires 0_u64 < i;\n{bound}{one}"))),
        ("4g define times", four("  define at = i * 2_u64;\n", &format!("{bound}{one}"))),
        ("4h define product", f("source: &[Slots<u8, 8>], i: u64, j: u64", "r: u64", "  define at = i * j;\n  requires at < source^.len;\n  requires source^[at].len == 1_u64;\n", zero)),
        ("4i element read, plain subscript", f("source: &[u64], i: u64", "r: u64", "  requires i < source^.len;\n  requires source^[i] == 1_u64;\n", zero)),
        ("4j element read as offset", f("source: &[Slots<u8, 8>], o: &[u64]", "r: u64", "  requires 0_u64 < o^.len;\n  requires source^[o^[0_u64]].len == 1_u64;\n", zero)),
        ("4k define plain name as offset", four("  define at = i;\n", &format!("{bound}{one}"))),
        ("4l define comparison", four("  define at = i < 9_u64;\n", "  requires at;\n")),
        ("4m define conversion", f("source: &[Slots<u8, 8>], i: u8", "r: u64", "  define at = cvt::<u8, u64>(i);\n  requires at < source^.len;\n  requires source^[at].len == 1_u64;\n", zero)),
        ("5a result named as a const", "const top: u64 = 3_u64;\n\nfn probe(d: u64) -> top: u64 pure {\n  return 0_u64;\n}\n".to_owned()),
        ("5b result named as a const, ensures", "const top: u64 = 3_u64;\n\nfn probe(d: u64) -> top: u64 pure contract {\n  ensures top <= 9_u64;\n} {\n  return 0_u64;\n}\n".to_owned()),
        ("5c result named as a parameter, ensures", f("d: u64", "d: u64", "  ensures 0_u64 <= d;\n", zero)),
        ("5d two results, ensures", f("d: u64", "(r: u64, r: u64)", "  ensures 0_u64 <= r;\n", "  return 0_u64, 0_u64;\n")),
        ("5e result named as a const generic", "fn probe<const n: u64>(d: u64) -> n: u64 pure {\n  return 0_u64;\n}\n".to_owned()),
        ("5f result named as a function", "fn other() -> r: u64 pure {\n  return 0_u64;\n}\n\nfn probe(d: u64) -> other: u64 pure {\n  return 0_u64;\n}\n".to_owned()),
        ("5g reserved name", "fn probe(d: u64) -> checked: u64 pure {\n  return 0_u64;\n}\n".to_owned()),
        ("5h interface, ensures clash", "interface Gauge {\n  fn apply(x: u64) -> r: u64 pure contract {\n    define r = x + 0_u64;\n    ensures r < 9_u64;\n  };\n}\n".to_owned()),
    ];
    for (name, items) in programs {
        let source = format!("{items}{MAIN}");
        for rules in [RuleSet::Active, RuleSet::Draft] {
            let (verdict, made) = decisions(|| judge(&source, rules));
            let text = match verdict {
                Ok(()) => "ACCEPTED".to_owned(),
                Err(failure) => {
                    let at = if failure.source_coordinate().is_some() { span(&failure) } else { 0..0 };
                    format!("{:?} {:?} at `{}` :: {}", failure.kind(), failure.rule_id(), source.get(at).unwrap_or("?").replace('\n', " ").chars().take(70).collect::<String>(), failure.to_string().replace('\n', " | ").chars().take(170).collect::<String>())
                }
            };
            let made = made.iter().filter(|(function, _)| function.starts_with("probe")).map(|(_, made)| format!("{made:?}")).collect::<Vec<_>>().join(",").chars().take(160).collect::<String>();
            println!("PROBE {name} [{rules:?}] {text} {{{made}}}");
        }
    }
}
