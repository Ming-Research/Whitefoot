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
            if matches!(&decision, crate::semantic::draft_decisions::Decision::Kept { why: crate::semantic::DraftKept::NoRun, .. }) || function == "main" || function.starts_with("release") {
                continue;
            }
            println!("PROBE   {function}: {}", format!("{decision:?}").chars().take(200).collect::<String>());
        }
    }
}

fn unit_fn(name: &str, parameters: &str, clauses: &str, body: &str) -> String {
    format!("fn {name}({parameters}) -> r: unit pure contract {{\n{clauses}}} {{\n{body}  return unit;\n}}\n\n")
}

fn kept_step(parameter: &str, _unused: &str) -> String {
    format!("struct Span {{\n  start: u64;\n  end: u64;\n  invariant ordered(v): v.start <= v.end;\n}}\n\nfn probe(rows: &Array<Slots<u8, 8>, 4>, {parameter}i: u64, p: u64, k: u64, j: u64, n: u64) -> at: u64 pure contract {{\n  requires i < 5_u64;\n  requires n <= 1000_u64;\n  requires k <= 1000_u64;\n  requires p < k;\n  requires j < n;\n}} {{\n  let span = n * k;\n  let base = n * p;\n  let at = base + j;\n  invariant fits: base + j < span {{\n    use n times (p < k);\n    use (j < n);\n    use (0_u64 <= rows^[i].len);\n  }}\n  return at;\n}}\n")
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
        ("11 const in range ensures", format!("{TABLE}fn fill({rows}) -> r: unit writes(rows) contract {{\n  ensures forall low(j in 0_u64..4_u64): rows^[j] <= table[j];\n}} {{\n  let made = [9_u64, 5_u64, 2_u64, 7_u64];\n  set rows^ = made;\n  return unit;\n}}\n")),
        ("11 const as range end", format!("{TABLE}{}", unit_fn("probe", rows, "  requires forall low(j in 0_u64..table[2_u64]): rows^[j] <= 3_u64;\n", ""))),
        ("11 const field in range clause", format!("struct Row {{\n  small: u64;\n}}\n\nconst row: Row = Row(small: 4_u64);\n\n{}", unit_fn("probe", rows, "  requires forall low(j in 0_u64..4_u64): rows^[j] <= row.small;\n", ""))),
        ("11 const in range local invariant", format!("{TABLE}fn probe({rows}) -> r: unit reads(rows) contract {{\n  requires forall z(j in 0_u64..4_u64): rows^[j] <= 2_u64;\n}} {{\n  for (i in 0_u64..4_u64, invariant forall low(j in 0_u64..i): rows^[j] <= table[j]) {{\n  }}\n  return unit;\n}}\n")),
        ("11a element of range reference", format!("{}fn probe({rows}, i: u64) -> r: unit reads(rows) contract {{\n  requires i < 4_u64;\n}} {{\n  if rows^[i] == 1_u64 {{\n    need(source: rows, i: i);\n  }}\n  return unit;\n}}\n", unit_fn("need", "source: &Array<u64, 4>, i: u64", "  requires i < 4_u64;\n  requires source^[i] == 1_u64;\n", ""))),
        ("11a element fails", format!("{}fn probe({rows}, i: u64) -> r: unit reads(rows) contract {{\n  requires i < 4_u64;\n}} {{\n  need(source: rows, i: i);\n  return unit;\n}}\n", unit_fn("need", "source: &Array<u64, 4>, i: u64", "  requires i < 4_u64;\n  requires source^[i] == 1_u64;\n", ""))),
        ("11a element without a bound", unit_fn("probe", "source: &Array<u64, 4>, i: u64", "  requires source^[i] == 1_u64;\n", "")),
        ("11a element in ensures", format!("fn probe({rows}) -> r: unit writes(rows) contract {{\n  ensures rows^[0_u64] == 1_u64;\n}} {{\n  set rows^[0_u64] = 1_u64;\n  return unit;\n}}\n")),
        ("11a element in local invariant", format!("fn probe({rows}) -> r: unit writes(rows) {{\n  set rows^[0_u64] = 1_u64;\n  invariant one: rows^[0_u64] == 1_u64;\n  return unit;\n}}\n")),
        ("11a element of by-value array", unit_fn("probe", "source: Array<u64, 4>", "  requires source[0_u64] == 1_u64;\n", "")),
        ("11a range clause in interface member", "interface Fill<T: copy> {\n  fn run(a: &Array<u64, 4>, seed: T) -> r: unit writes(a) contract {\n    ensures forall zero(j in 0_u64..4_u64): a^[j] == 0_u64;\n  };\n}\n\nfn clear(a: &Array<u64, 4>, seed: u8) -> r: unit writes(a) contract {\n  ensures forall zero(j in 0_u64..4_u64): a^[j] == 0_u64;\n} {\n  let made = [0_u64, 0_u64, 0_u64, 0_u64];\n  set a^ = made;\n  return unit;\n}\n\n".to_owned()),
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
        ("24 template with three binders", "fn many<T: copy>(a: T) -> r: unit pure contract {\n  requires forall z(i in 0_u64..1_u64, j in 0_u64..1_u64, k in 0_u64..1_u64): i <= j;\n} {\n  return unit;\n}\n\nfn probe() -> r: unit pure {\n  let yes = True();\n  many::<Bool>(a: yes);\n  return unit;\n}\n".to_owned()),
        ("24 generic invariant ill-formed at one instance", "struct Bound<T: copy> {\n  low: T;\n  high: T;\n  invariant ordered(v): v.low <= v.high;\n}\n\nfn probe(a: Bound<Bool>) -> r: unit pure {\n  return unit;\n}\n\nfn other(a: Bound<u8>) -> r: unit pure {\n  return unit;\n}\n".to_owned()),
        ("24 generic function ordering at Bool", "fn less<T: copy>(a: T, b: T) -> r: unit pure contract {\n  requires a <= b;\n} {\n  return unit;\n}\n\nfn probe() -> r: unit pure {\n  let yes = True();\n  less::<Bool>(a: yes, b: yes);\n  return unit;\n}\n".to_owned()),
        ("9 step subscript with a kept function", kept_step("s: Span, ", "")),
        ("9 step subscript with a decided function", kept_step("", "")),
        ("24 redundant condition in a function the active checker refuses", "fn probe(a: Array<u64, 4>, i: u64) -> r: u64 pure contract {\n  requires i < 4_u64;\n} {\n  invariant one: a[i] <= a[i];\n  if i < 4_u64 {\n    return 1_u64;\n  }\n  return 2_u64;\n}\n".to_owned()),
        ("24 formal in a body with a range fact", "fn drive<fn read(a: &Array<u64, 4>) -> r: u64 reads(a)>(a: &Array<u64, 4>) -> r: u64 reads(a) contract {\n  requires forall small(j in 0_u64..4_u64): a^[j] <= 9_u64;\n  ensures r <= 9_u64;\n} {\n  let got = read(a: a);\n  let first = a^[0_u64];\n  return first;\n}\n\nfn head(a: &Array<u64, 4>) -> r: u64 reads(a) {\n  let first = a^[0_u64];\n  return first;\n}\n\nfn probe(a: &Array<u64, 4>) -> r: u64 reads(a) contract {\n  requires forall small(j in 0_u64..4_u64): a^[j] <= 9_u64;\n} {\n  let got = drive::<fn head>(a: a);\n  return got;\n}\n".to_owned()),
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
    let mut why = std::collections::BTreeMap::<String, std::collections::BTreeSet<String>>::new();
    for (function, decision) in made {
        let said = match &decision {
            crate::semantic::draft_decisions::Decision::Decided { accepted } => format!("decided {accepted}"),
            crate::semantic::draft_decisions::Decision::Kept { why, .. } => format!("kept {}", format!("{why:?}").split('(').next().unwrap_or_default()),
        };
        why.entry(said).or_default().insert(function);
    }
    for (said, functions) in why {
        println!("PROBE library {said}: {}", functions.len());
        if said.starts_with("kept") && !said.contains("NoRun") {
            println!("PROBE library {said} {}", functions.into_iter().take(60).collect::<Vec<_>>().join(", "));
        }
    }
}
