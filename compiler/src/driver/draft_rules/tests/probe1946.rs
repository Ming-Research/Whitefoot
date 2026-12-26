//! Temporary (#1946): prints each form's verdict under both rule sets.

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
        let verdict = judge(&source, rules);
        let said = match verdict {
            Ok(()) => "accepted".to_owned(),
            Err(failure) => format!("{:?} {:?} {:?} {}", failure.kind(), failure.rule_id(), failure.kind_name(), failure.to_string().replace('\n', " | ")),
        };
        println!("PROBE {name} {rules:?}: {}", said.chars().take(420).collect::<String>());
    }
}

#[test]
#[ignore = "temporary"]
fn forms() {
    let pair = |inv: &str, low: u64, high: u64| format!("struct Pair {{\n  low: u64;\n  high: u64;\n  invariant bound(v): {inv};\n}}\n\nconst pair: Pair = Pair(low: {low}_u64, high: {high}_u64);\n");
    let cases: Vec<(&str, String)> = vec![
        ("iand decided", pair("iand(v.low, 1_u64) == 0_u64", 2, 3)),
        ("iand refuted", pair("iand(v.low, 1_u64) == 0_u64", 3, 3)),
        ("idiv", pair("idiv(v.low, 3_u64) == v.high", 6, 2)),
        ("ishr", pair("ishr.wrap(v.low, 1_u32) == v.high", 6, 3)),
        ("ishr refuted", pair("ishr.wrap(v.low, 1_u32) == v.high", 6, 2)),
        ("ixor", pair("ixor(v.low, v.high) == 5_u64", 6, 3)),
        ("subscript fails", "struct Pick {\n  at: u64;\n  cells: Array<u64, 4>;\n  invariant bound(v): v.cells[v.at] <= 3_u64;\n}\n\nconst pick: Pick = Pick(at: 4_u64, cells: [1_u64, 2_u64, 3_u64, 0_u64]);\n".to_owned()),
        ("subscript holds", "struct Pick {\n  at: u64;\n  cells: Array<u64, 4>;\n  invariant bound(v): v.cells[v.at] <= 3_u64;\n}\n\nconst pick: Pick = Pick(at: 3_u64, cells: [1_u64, 2_u64, 3_u64, 0_u64]);\n".to_owned()),
    ];
    for (name, items) in cases {
        show(name, &items);
    }
    for (name, source) in [
        ("unchanged", include_str!("../../../../../tests/conformance/cases/range1-neg-unchanged-ordinary-relation.wf")),
        ("product", include_str!("../../../../../tests/conformance/cases/range2-neg-ordinary-variable-product.wf")),
    ] {
        let (verdict, mut made) = decisions(|| judge(source, RuleSet::Draft));
        made.retain(|(function, _)| matches!(function.as_str(), "invalid" | "main" | "probe"));
        println!("PROBE {name} {:?} {made:?}", verdict.map_err(|failure| failure.to_string().replace('\n', " | ")));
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
