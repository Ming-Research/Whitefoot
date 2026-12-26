//! Temporary (#1955): prints each form's verdict under both rule sets.

use super::{MAIN, judge};
use crate::semantic::draft_decisions::decisions;
use crate::{CompilerLimits, RuleSet, SourceInput};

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
        println!("PROBE {name} {rules:?}: {}", said.chars().take(900).collect::<String>());
        for (function, decision) in made {
            if matches!(&decision, crate::semantic::draft_decisions::Decision::Kept { why: crate::semantic::DraftKept::NoRun, .. }) || function == "main" || function.starts_with("release") {
                continue;
            }
            println!("PROBE   {function}: {}", format!("{decision:?}").chars().take(200).collect::<String>());
        }
    }
}

#[test]
#[ignore = "temporary"]
fn forms() {
    let drive = |formal: &str, before: &str, after: &str, actual: &str| format!("fn drive<fn build(n: u64) -> r: u64 pure contract {{\n{formal}}}>(n: u64) -> r: u64 pure contract {{\n{before}}} {{\n  let built = build(n: n);\n{after}  return built;\n}}\n\n{actual}\n\nfn probe() -> r: u64 pure {{\n  let got = drive::<fn twice>(n: 3_u64);\n  return got;\n}}\n");
    let twice = |clauses: &str, body: &str| format!("fn twice(n: u64) -> r: u64 pure contract {{\n{clauses}}} {{\n{body}}}\n");
    let plain = twice("  requires n <= 10_u64;\n  ensures r <= 20_u64;\n", "  return n;\n");
    let both = "  requires n <= 10_u64;\n  ensures r <= 20_u64;\n";
    let cases: Vec<(&str, String)> = vec![
        ("plain holds", drive(both, both, "", &plain)),
        ("requirement not proved", drive(both, "  ensures r <= 20_u64;\n", "", &plain)),
        ("formal promises less than used", drive("  requires n <= 10_u64;\n", both, "", &plain)),
        // The actual has no requirement; the formal's must not reach its body.
        ("formal requirement leaks into the actual", drive(both, both, "", &twice("  ensures r <= 20_u64;\n", "  if 20_u64 < n {\n    return 0_u64;\n  }\n  let more = n + 1_u64;\n  let less = 30_u64 - n;\n  let bad = 10_u64 - n;\n  return bad;\n"))),
        ("formal requirement leaks, alone", drive("  requires n <= 10_u64;\n", "  requires n <= 10_u64;\n", "", &"fn twice(n: u64) -> r: u64 pure {\n  let bad = 10_u64 - n;\n  return bad;\n}\n".to_owned())),
        ("two bounds of one actual", "fn drive<const m: u64, fn build(n: u64) -> r: u64 pure contract {\n  requires n <= m;\n}>(n: u64) -> r: u64 pure contract {\n  requires n <= m;\n} {\n  let built = build(n: n);\n  return built;\n}\n\nfn twice(n: u64) -> r: u64 pure contract {\n  requires n <= 10_u64;\n} {\n  return n;\n}\n\nfn probe() -> r: u64 pure {\n  let got = drive::<4, fn twice>(n: 3_u64);\n  let more = drive::<9, fn twice>(n: 8_u64);\n  return more;\n}\n".to_owned()),
        ("row frame at a call", "struct Two {\n  low: u64;\n  high: u64;\n}\n\nfn drive<fn build(a: &Two) -> r: unit writes(a.high) contract {\n  ensures a^.high <= 5_u64;\n}>(a: &Two) -> r: unit writes(a) contract {\n  requires a^.low <= 9_u64;\n} {\n  build(a: a);\n  invariant kept: a^.low <= 9_u64;\n  invariant made: a^.high <= 5_u64;\n  return unit;\n}\n\nfn put(a: &Two) -> r: unit writes(a.high) contract {\n  ensures a^.high <= 5_u64;\n} {\n  set a^.high = 3_u64;\n  return unit;\n}\n\nfn probe(a: &Two) -> r: unit writes(a) contract {\n  requires a^.low <= 9_u64;\n} {\n  drive::<fn put>(a: a);\n  return unit;\n}\n".to_owned()),
        ("actual writes less than the formal", "struct Two {\n  low: u64;\n  high: u64;\n}\n\nfn drive<fn build(a: &Two) -> r: unit writes(a)>(a: &Two) -> r: unit writes(a) contract {\n  requires a^.low <= 9_u64;\n} {\n  build(a: a);\n  invariant kept: a^.low <= 9_u64;\n  return unit;\n}\n\nfn put(a: &Two) -> r: unit pure {\n  return unit;\n}\n\nfn probe(a: &Two) -> r: unit writes(a) contract {\n  requires a^.low <= 9_u64;\n} {\n  drive::<fn put>(a: a);\n  return unit;\n}\n".to_owned()),
        ("unchanged promised by a function parameter", "struct Two {\n  low: u64;\n  high: u64;\n}\n\ninterface Keep {\n  fn keep(a: &Two) -> r: unit writes(a) contract {\n    ensures a^ unchanged;\n  };\n}\n\nfn stay(a: &Two) -> r: unit pure {\n  return unit;\n}\n\nbinding Stay : Keep {\n  keep = stay;\n}\n".to_owned()),
        // The formal's requirement is a premise only together with the actual's promise.
        ("postcondition needs the formal requirement", drive("  requires n <= 10_u64;\n  ensures r <= 10_u64;\n", "  requires n <= 10_u64;\n  ensures r <= 10_u64;\n", "", &twice("  ensures r == n;\n", "  return n;\n"))),
        ("uncalled formal with an unproved subscript", "fn drive<fn build(a: &Array<u64, 4>, i: u64) -> r: unit reads(a) contract {\n  requires a^[i] <= 5_u64;\n}>(a: &Array<u64, 4>) -> r: unit pure {\n  return unit;\n}\n\nfn probe() -> r: unit pure {\n  return unit;\n}\n".to_owned()),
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
        if said == "decided false" || said.starts_with("kept") && !said.contains("NoRun") {
            println!("PROBE library {said} {}", functions.into_iter().take(90).collect::<Vec<_>>().join(", "));
        }
    }
}

/// Each case of the function parameters' rules, under the draft.
#[test]
#[ignore = "temporary"]
fn cases() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/conformance");
    for directory in ["cases", "next/cases"] {
        let mut paths = std::fs::read_dir(root.join(directory))
            .expect("the cases")
            .map(|entry| entry.expect("an entry").path())
            .filter(|path| {
                let name = path.file_name().unwrap_or_default().to_string_lossy().into_owned();
                (name.starts_with("fn4-") || name.starts_with("fn5-") || name.contains("formal")) && name.ends_with(".wf")
            })
            .collect::<Vec<_>>();
        paths.sort();
        for path in paths {
            let source = std::fs::read_to_string(&path).expect("a case");
            let verdict = std::panic::catch_unwind(|| judge(&source, RuleSet::Draft));
            let said = match verdict {
                Ok(Ok(())) => "accepted".to_owned(),
                Ok(Err(failure)) => format!("{:?} {} ", failure.rule_id(), failure.to_string().replace('\n', " / ")),
                Err(_) => "panicked".to_owned(),
            };
            println!("PROBE case {}: {}", path.file_stem().unwrap_or_default().to_string_lossy(), said.chars().take(900).collect::<String>());
        }
    }
}
