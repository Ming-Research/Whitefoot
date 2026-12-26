//! Temporary (#1955): what decided each function of a program.

use crate::semantic::draft_decisions::decisions;
use crate::{CompilerLimits, RuleSet, SourceInput};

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
