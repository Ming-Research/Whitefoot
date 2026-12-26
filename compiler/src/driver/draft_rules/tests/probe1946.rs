//! Temporary (#1946): prints each form's verdict under both rule sets.

use super::{MAIN, judge};
use crate::semantic::draft_decisions::decisions;
use crate::{CompilerLimits, RuleSet, SourceInput};

const TABLE: &str = "const table: Array<u64, 4> =[9_u64, 5_u64, 2_u64, 7_u64];\n\n";

fn show(name: &str, items: &str) {
    let written = format!("{items}{MAIN}");
    let source = match crate::canonical_format(&[SourceInput::new("draft.wf", written.as_bytes())], crate::FormatGrammar::Program, CompilerLimits::default()) {
        Ok(rendered) => String::from_utf8(rendered[0].bytes.to_vec()).expect("text"),
        Err(failure) => {
            println!("PROBE {name} not formatted: {failure}");
            return;
        }
    };
    for rules in [RuleSet::Active, RuleSet::Draft] {
        let (verdict, made) = decisions(|| judge(&source, rules));
        let said = match verdict {
            Ok(()) => "accepted".to_owned(),
            Err(failure) => format!("{:?} {:?} {:?} {}", failure.kind(), failure.rule_id(), failure.kind_name(), failure.to_string().replace('\n', " | ")),
        };
        println!("PROBE {name} {rules:?}: {}", said.chars().take(420).collect::<String>());
        for (function, decision) in made {
            println!("PROBE   {function}: {}", format!("{decision:?}").chars().take(200).collect::<String>());
        }
    }
}

fn unit_fn(name: &str, parameters: &str, clauses: &str, body: &str) -> String {
    format!("fn {name}({parameters}) -> r: unit pure contract {{\n{clauses}}} {{\n{body}  return unit;\n}}\n\n")
}

#[test]
#[ignore = "temporary"]
fn forms() {
    let need = |clauses: &str| unit_fn("need", "n: u64", clauses, "");
    let call = |n: &str| format!("fn probe() -> r: unit pure {{\n  need(n: {n}_u64);\n  return unit;\n}}\n");
    let rows = "rows: &Array<u64, 4>";
    let cases: Vec<(&str, String)> = vec![
        ("11 const element holds", format!("{TABLE}{}{}", need("  requires n <= table[1_u64];\n"), call("5"))),
        ("11 const element fails", format!("{TABLE}{}{}", need("  requires n <= table[1_u64];\n"), call("6"))),
        ("11 const element out of range", format!("{TABLE}{}", need("  requires n <= table[4_u64];\n"))),
        ("11 const element at a parameter", format!("{TABLE}{}", unit_fn("probe", "i: u64, n: u64", "  requires i < 4_u64;\n  requires n <= table[i];\n", ""))),
        ("11 const element in ensures", format!("{TABLE}fn probe() -> r: u64 pure contract {{\n  ensures r <= table[0_u64];\n}} {{\n  return 9_u64;\n}}\n")),
        ("11 const element in define", format!("{TABLE}{}", need("  define top = table[1_u64];\n  requires n <= top;\n"))),
        ("11 const element in local invariant", format!("{TABLE}fn probe() -> r: unit pure {{\n  let x = 5_u64;\n  invariant low: x <= table[1_u64];\n  return unit;\n}}\n")),
        ("11 const element in header invariant", format!("{TABLE}fn probe() -> r: unit pure {{\n  let x = 5_u64;\n  for (i in 0_u64..3_u64, invariant low: x <= table[1_u64]) {{\n    set x = 4_u64;\n  }}\n  return unit;\n}}\n")),
        ("11 const element in type invariant", format!("{TABLE}struct Low {{\n  value: u64;\n  invariant low(v): v.value <= table[1_u64];\n}}\n\nfn probe() -> r: Low pure {{\n  return Low(value: 6_u64);\n}}\n")),
        ("11 const field", format!("struct Row {{\n  small: u64;\n}}\n\nconst row: Row = Row(small: 4_u64);\n\n{}{}", need("  requires n <= row.small;\n"), call("5"))),
        ("11 const in range clause holds", format!("{TABLE}{}", unit_fn("probe", rows, "  requires forall low(j in 0_u64..4_u64): rows^[j] <= table[j];\n", "").replace("pure", "reads(rows)"))),
        ("11 const in range ensures", format!("{TABLE}fn fill({rows}) -> r: unit writes(rows) contract {{\n  ensures forall low(j in 0_u64..4_u64): rows^[j] <= table[j];\n}} {{\n  set rows^ = [9_u64, 5_u64, 2_u64, 7_u64];\n  return unit;\n}}\n")),
        ("11 const as range end", format!("{TABLE}{}", unit_fn("probe", rows, "  requires forall low(j in 0_u64..table[2_u64]): rows^[j] <= 3_u64;\n", ""))),
        ("11 const field in range clause", format!("struct Row {{\n  small: u64;\n}}\n\nconst row: Row = Row(small: 4_u64);\n\n{}", unit_fn("probe", rows, "  requires forall low(j in 0_u64..4_u64): rows^[j] <= row.small;\n", ""))),
        ("11 const in range local invariant", format!("{TABLE}fn probe({rows}) -> r: unit reads(rows) contract {{\n  requires forall z(j in 0_u64..4_u64): rows^[j] <= 2_u64;\n}} {{\n  for (i in 0_u64..4_u64, invariant forall low(j in 0_u64..i): rows^[j] <= table[j]) {{\n  }}\n  return unit;\n}}\n")),
        ("11a element of range reference", format!("{}fn probe({rows}, i: u64) -> r: unit reads(rows) contract {{\n  requires i < 4_u64;\n}} {{\n  if rows^[i] == 1_u64 {{\n    need(source: rows, i: i);\n  }}\n  return unit;\n}}\n", unit_fn("need", "source: &Array<u64, 4>, i: u64", "  requires i < 4_u64;\n  requires source^[i] == 1_u64;\n", ""))),
        ("11a element fails", format!("{}fn probe({rows}, i: u64) -> r: unit reads(rows) contract {{\n  requires i < 4_u64;\n}} {{\n  need(source: rows, i: i);\n  return unit;\n}}\n", unit_fn("need", "source: &Array<u64, 4>, i: u64", "  requires i < 4_u64;\n  requires source^[i] == 1_u64;\n", ""))),
        ("11a element without a bound", unit_fn("probe", "source: &Array<u64, 4>, i: u64", "  requires source^[i] == 1_u64;\n", "")),
        ("11a element in ensures", format!("fn probe({rows}) -> r: unit writes(rows) contract {{\n  ensures rows^[0_u64] == 1_u64;\n}} {{\n  set rows^[0_u64] = 1_u64;\n  return unit;\n}}\n")),
        ("11a element in local invariant", format!("fn probe({rows}) -> r: unit writes(rows) {{\n  set rows^[0_u64] = 1_u64;\n  invariant one: rows^[0_u64] == 1_u64;\n  return unit;\n}}\n")),
        ("11a element of by-value array", unit_fn("probe", "source: Array<u64, 4>", "  requires source[0_u64] == 1_u64;\n", "")),
        ("11a range clause in interface member", "interface Fill<T: copy> {\n  fn run(a: &Array<u64, 4>, seed: T) -> r: unit writes(a) contract {\n    ensures forall zero(j in 0_u64..4_u64): a^[j] == 0_u64;\n  };\n}\n\nfn clear(a: &Array<u64, 4>, seed: u8) -> r: unit writes(a) contract {\n  ensures forall zero(j in 0_u64..4_u64): a^[j] == 0_u64;\n} {\n  set a^ = [0_u64, 0_u64, 0_u64, 0_u64];\n  return unit;\n}\n\n".to_owned()),
        ("11a range requirement in interface member", "interface Scan<T: copy> {\n  fn run(a: &Array<u64, 4>, seed: T) -> r: u64 reads(a) contract {\n    requires forall small(j in 0_u64..4_u64): a^[j] <= 9_u64;\n    ensures r <= 9_u64;\n  };\n}\n\nfn go<interface Scan<T>>(a: &Array<u64, 4>, seed: T) -> r: u64 reads(a) contract {\n  requires forall small(j in 0_u64..4_u64): a^[j] <= 9_u64;\n} {\n  let got = Scan::run(a: a, seed: seed);\n  return got;\n}\n\n".to_owned()),
        ("function parameter plain contract", "fn drive<fn build(n: u64) -> r: u64 pure contract {\n  requires n <= 10_u64;\n  ensures r <= 20_u64;\n}>(n: u64) -> r: u64 pure contract {\n  requires n <= 10_u64;\n  ensures r <= 20_u64;\n} {\n  let built = build(n: n);\n  return built;\n}\n\nfn twice(n: u64) -> r: u64 pure contract {\n  requires n <= 10_u64;\n  ensures r <= 20_u64;\n} {\n  return n;\n}\n\nfn probe() -> r: u64 pure {\n  let got = drive::<fn twice>(n: 3_u64);\n  return got;\n}\n".to_owned()),
        ("function parameter requirement fails", "fn drive<fn build(n: u64) -> r: u64 pure contract {\n  requires n <= 10_u64;\n}>(n: u64) -> r: u64 pure {\n  let built = build(n: n);\n  return built;\n}\n\nfn twice(n: u64) -> r: u64 pure contract {\n  requires n <= 10_u64;\n} {\n  return n;\n}\n\nfn probe() -> r: u64 pure {\n  let got = drive::<fn twice>(n: 3_u64);\n  return got;\n}\n".to_owned()),
        ("19 constant of a generic struct holds", "struct Pair<T: copy> {\n  low: u64;\n  high: u64;\n  tag: T;\n  invariant ordered(v): v.low <= v.high;\n}\n\nconst pair: Pair<u8> = Pair<u8>(low: 1_u64, high: 2_u64, tag: 0_u8);\n\n".to_owned()),
        ("19 constant of a generic struct fails", "struct Pair<T: copy> {\n  low: u64;\n  high: u64;\n  tag: T;\n  invariant ordered(v): v.low <= v.high;\n}\n\nconst pair: Pair<u8> = Pair<u8>(low: 3_u64, high: 2_u64, tag: 0_u8);\n\n".to_owned()),
        ("19 constant of a wide relation", "struct Pair {\n  low: u64;\n  high: u64;\n  invariant ordered(v): v.low + v.high <= 9_u64;\n}\n\nconst pair: Pair = Pair(low: 1_u64, high: 2_u64);\n\n".to_owned()),
        ("19 plain constant fails", "struct Pair {\n  low: u64;\n  high: u64;\n  invariant ordered(v): v.low <= v.high;\n}\n\nconst pair: Pair = Pair(low: 3_u64, high: 2_u64);\n\n".to_owned()),
        ("20 Bool field", "struct Pair<T> {\n  first: T;\n  second: T;\n}\n\nconst turned: Pair<Bool> = Pair<Bool>(first: True(), second: False());\n\n".to_owned()),
        ("20 Bool const", "const yes: Bool = True();\n\n".to_owned()),
        ("23 range step on a scalar", unit_fn("probe", "a: u64", "  requires a[0_u64..1_u64].len == 1_u64;\n", "")),
        ("23 range step on a struct", format!("struct Row {{\n  small: u64;\n}}\n\n{}", unit_fn("probe", "a: Row", "  requires a[0_u64..1_u64].len == 1_u64;\n", ""))),
        ("23 range step on an array", unit_fn("probe", "a: Array<u64, 4>", "  requires a[0_u64..1_u64].len == 1_u64;\n", "")),
        ("24 template with three binders", "fn many<T: copy>(a: T) -> r: unit pure contract {\n  requires forall z(i in 0_u64..1_u64, j in 0_u64..1_u64, k in 0_u64..1_u64): i <= j;\n} {\n  return unit;\n}\n\nfn probe() -> r: unit pure {\n  many::<Bool>(a: True());\n  return unit;\n}\n".to_owned()),
        ("24 generic invariant ill-formed at one instance", "struct Bound<T: copy> {\n  low: T;\n  high: T;\n  invariant ordered(v): v.low <= v.high;\n}\n\nfn probe(a: Bound<Bool>) -> r: unit pure {\n  return unit;\n}\n\nfn other(a: Bound<u8>) -> r: unit pure {\n  return unit;\n}\n".to_owned()),
        ("24 generic function ordering at Bool", "fn less<T: copy>(a: T, b: T) -> r: unit pure contract {\n  requires a <= b;\n} {\n  return unit;\n}\n\nfn probe() -> r: unit pure {\n  less::<Bool>(a: True(), b: False());\n  return unit;\n}\n".to_owned()),
        ("11b iand of a plain read in ensures", "fn probe(a: &Array<Slots<u8, 8>, 4>, i: u64) -> r: u64 pure contract {\n  requires i < 4_u64;\n  ensures r <= iand(a^[i].len, 1_u64);\n} {\n  return 0_u64;\n}\n".to_owned()),
        ("11b const element in a define of an operation", format!("{TABLE}{}", unit_fn("probe", "i: u64, n: u64", "  define low = iand(i, table[0_u64]);\n  requires n <= low;\n", ""))),
        ("1b private read after a constant element", format!("{TABLE}fn probe(n: u64) -> r: unit pure {{\n  let b = box_new::<u64>(value: 1_u64);\n  let c = move b;\n  invariant low: b.inner <= table[1_u64];\n  return unit;\n}}\n")),
        ("1b moved read alone", "fn probe(n: u64) -> r: unit pure {\n  let b = box_new::<u64>(value: 1_u64);\n  let c = move b;\n  invariant low: b.inner <= n;\n  return unit;\n}\n".to_owned()),
        ("19 constant invariant with a constant element", format!("{TABLE}struct Low {{\n  value: u64;\n  invariant low(v): v.value <= table[1_u64];\n}}\n\nconst low: Low = Low(value: 6_u64);\n\n")),
        ("20 enum const", "enum Mode {\n  Fast();\n  Slow(level: u8);\n}\n\nconst mode: Mode = Mode::Slow(level: 7_u8);\n\n".to_owned()),
        ("REL-2 product with a const generic", "fn probe<const n: u64>(x: u64) -> r: unit pure {\n  invariant k: n * x <= n * x;\n  return unit;\n}\n\nfn use_it() -> r: unit pure {\n  probe::<2>(x: 1_u64);\n  return unit;\n}\n".to_owned()),
        ("9 step subscript with a kept function", "struct Span {\n  start: u64;\n  end: u64;\n  invariant ordered(v): v.start <= v.end;\n}\n\nfn probe(rows: &Array<Slots<u8, 8>, 4>, s: Span, i: u64, a: u64, b: u64, c: u64) -> r: unit pure contract {\n  requires i < 5_u64;\n  requires a <= b;\n  requires b <= c;\n} {\n  invariant far: a <= c {\n    use (a <= b);\n    use (b <= c);\n    use (0_u64 <= rows^[i].len);\n  }\n  return unit;\n}\n".to_owned()),
        ("1e member const requirement", format!("{TABLE}interface Scan<T: copy> {{\n  fn run(i: u64, seed: T) -> r: u64 pure contract {{\n    requires i <= table[1_u64];\n    ensures r <= iand(i, 1_u64);\n  }};\n}}\n\n")),
        ("1e member unbounded subscript", format!("{TABLE}interface Scan<T: copy> {{\n  fn run(i: u64, seed: T) -> r: u64 pure contract {{\n    requires table[i] <= 3_u64;\n  }};\n}}\n\n")),
        ("1e member bound by a new form", format!("{TABLE}interface Scan<T: copy> {{\n  fn run(i: u64, a: &Array<u64, 10>, seed: T) -> r: u64 reads(a) contract {{\n    requires i <= table[0_u64];\n    requires a^[i] <= 3_u64;\n  }};\n}}\n\n")),
        ("1e member contradictory", format!("{TABLE}interface Scan<T: copy> {{\n  fn run(i: u64, seed: T) -> r: u64 pure contract {{\n    requires i <= table[2_u64];\n    ensures table[1_u64] <= i;\n  }};\n}}\n\n")),
        ("1e function formal const requirement", format!("{TABLE}fn drive<fn build(n: u64) -> r: u64 pure contract {{\n  requires n <= table[1_u64];\n}}>(n: u64) -> r: u64 pure {{\n  return n;\n}}\n\nfn twice(n: u64) -> r: u64 pure contract {{\n  requires n <= table[1_u64];\n}} {{\n  return n;\n}}\n\nfn probe() -> r: u64 pure {{\n  let got = drive::<fn twice>(n: 3_u64);\n  return got;\n}}\n")),
        ("1e function formal unbound", format!("{TABLE}fn drive<fn build(n: u64) -> r: u64 pure contract {{\n  requires n <= table[1_u64];\n}}>(n: u64) -> r: u64 pure {{\n  return n;\n}}\n\n")),
        ("1a product limit used", format!("{TABLE}fn probe<const n: u64>(x: u64) -> r: unit pure contract {{\n  define p = n * table[0_u64];\n  requires x <= p;\n}} {{\n  return unit;\n}}\n\nfn use_it() -> r: unit pure {{\n  probe::<2>(x: 1_u64);\n  return unit;\n}}\n")),
        ("1a product limit unused", format!("{TABLE}fn probe<const n: u64>(x: u64) -> r: unit pure contract {{\n  define p = n * table[0_u64];\n}} {{\n  return unit;\n}}\n\nfn use_it() -> r: unit pure {{\n  probe::<2>(x: 1_u64);\n  return unit;\n}}\n")),
        ("1c moved clause in a kept function", format!("{TABLE}{}", unit_fn("probe", "n: u64", "  requires n <= table[1_u64];\n", "  let left = array_filled::<u8, 4097>(value: 0_u8);\n  let right = array_filled::<u8, 4097>(value: 1_u8);\n  let same = left == right;\n"))),
        ("24 O3033 box content factor", include_str!("../../../../../tests/conformance/cases/prf1-neg-box-content-field-factor.wf").split("fn main").next().unwrap_or_default().to_owned()),
    ];
    for (name, items) in cases {
        show(name, &items);
    }
}

/// Every module of the graph `TMP_GRAPH` names, with what decided each function.
#[test]
#[ignore = "temporary"]
fn library() {
    let path = std::path::PathBuf::from(std::env::var("TMP_GRAPH").expect("a graph"));
    let limits = CompilerLimits::default();
    let graph = crate::form_module_program_graph(&path, limits).expect("the graph forms");
    let sources = crate::discover_module_sources(path.parent().expect("a directory"), &graph).expect("its sources");
    let inputs = sources
        .iter()
        .map(|source| SourceInput::new(&source.logical_path, &source.bytes).in_module(source.module, source.role))
        .collect::<Vec<_>>();
    let (verdict, made) = decisions(|| crate::check_module_program_under(&graph, &inputs, limits, RuleSet::Draft));
    println!("PROBE library {:?}", verdict.map_err(|failure| failure.to_string()));
    let mut lines = made.into_iter().map(|(function, decision)| format!("PROBE {function}: {decision:?}")).collect::<Vec<_>>();
    lines.sort();
    lines.dedup();
    for line in lines {
        println!("{}", line.chars().take(260).collect::<String>());
    }
}
