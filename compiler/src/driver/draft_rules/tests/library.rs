//! The standard library under the draft's rules: the new checker decides and
//! accepts every function of it that has a body.

use crate::driver::tests::module_inputs;
use crate::semantic::DraftKept;
use crate::semantic::draft_decisions::{Decision, decisions};
use crate::{CompilerLimits, RuleSet, SourceInput, form_module_graph};

/// Two local invariants whose certificates name a multiple in a form the
/// draft's grammar drops, each with the certificate the draft needs in its
/// place: none. The switch to the draft (#480) writes them so in `lib/std`,
/// where the active rules still need the steps, and removes this table.
const DROPPED_STEPS: [(&str, &str); 2] = [
    (
        "invariant children: 2_u64 * at + 2_u64 <= count {
      use (2_u64 * parents <= count);
      use 2 times (at < parents);
    }",
        "invariant children: 2_u64 * at + 2_u64 <= count;",
    ),
    (
        "invariant pair: values^.storage.inner.len >= retained + offset + 2_u64 {
      use length_lo;
      use (2_u64 * half <= removed);
      use 2 times (offset < half);
    }",
        "invariant pair: values^.storage.inner.len >= retained + offset + 2_u64;",
    ),
];

#[test]
fn the_new_checker_decides_every_library_function() {
    let limits = CompilerLimits::default();
    let mut found = [0; DROPPED_STEPS.len()];
    let records = crate::library::draft_records()
        .map(|(path, text)| {
            let text = DROPPED_STEPS.iter().zip(&mut found).fold(text.to_owned(), |text, ((steps, bare), found)| {
                *found += text.matches(steps).count();
                text.replace(steps, bare)
            });
            (path, text)
        })
        .collect::<Vec<_>>();
    assert_eq!(found, [1; DROPPED_STEPS.len()], "each certificate is written once");
    let graph = form_module_graph(SourceInput::new("modules.wfg", crate::library::GRAPH.as_bytes()), limits)
        .expect("the library's graph forms");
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
    // One that calls a function parameter, one that passes it on, and the two
    // whose certificates are gone.
    for name in ["hash_map_find", "grow_vector_drain", "priority_queue_sift_sink_indexed", "grow_vector_truncate"] {
        assert!(
            made.iter().any(|(function, decision)| function.contains(name) && *decision == Decision::Decided { accepted: true }),
            "{name} is decided"
        );
    }
}
