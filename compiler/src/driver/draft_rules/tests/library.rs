//! The standard library under the draft's rules: the new checker decides and
//! accepts every function of it that has a body.

use crate::driver::tests::module_inputs;
use crate::semantic::DraftKept;
use crate::semantic::draft_decisions::{Decision, decisions};
use crate::{CompilerLimits, RuleSet, SourceInput, form_module_graph};

/// `std::snapshot` is left out, since the draft's library has no such module
/// [PRE-2].
#[test]
fn the_new_checker_decides_every_library_function() {
    let limits = CompilerLimits::default();
    let rows = crate::library::GRAPH.replace("pkg::snapshot: [pkg::time];\n", "");
    assert_ne!(rows, crate::library::GRAPH, "the active library's graph has the snapshot module");
    let graph = form_module_graph(SourceInput::new("modules.wfg", rows.as_bytes()), limits)
        .expect("the library's graph forms");
    let records = crate::library::draft_records().collect::<Vec<_>>();
    let records = records.iter().map(|(path, text)| (*path, text.as_bytes())).collect::<Vec<_>>();
    let inputs = module_inputs(&graph, &records);
    let (verdict, made) = decisions(|| crate::check_module_program_under(&graph, &inputs, limits, RuleSet::Draft));
    let kept = made
        .iter()
        .filter(|(_, decision)| match decision {
            Decision::Decided { accepted } => !accepted,
            // A host function has no body.
            Decision::Kept { why, .. } => *why != DraftKept::NoRun,
        })
        .map(|(function, decision)| format!("{function}: {decision:?}"))
        .collect::<Vec<_>>();
    assert!(kept.is_empty(), "{}", kept.join("\n"));
    if let Err(failure) = verdict {
        panic!("{failure}");
    }
    // One that calls a function parameter, one that passes it on, and two that
    // prove one local invariant from another.
    for name in ["hash_map_find", "grow_vector_drain", "priority_queue_sift_sink_indexed", "grow_vector_truncate"] {
        assert!(
            made.iter().any(|(function, decision)| function.contains(name) && *decision == Decision::Decided { accepted: true }),
            "{name} is decided"
        );
    }
}
