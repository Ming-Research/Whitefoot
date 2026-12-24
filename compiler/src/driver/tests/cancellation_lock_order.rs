//! [SHARE-3] a statement's locks are taken in the order of its states' types,
//! and a type's place follows the module that declares it. In a program of one
//! file every state comes before `std::time`'s cancellation state; in a module
//! whose path follows `std.time` the cancellation comes first, so its lock is
//! taken before those of the parts of the object beside it.

use super::module_inputs;
use crate::driver::{
    ModuleEntry, compile_selected, composition_inputs, draft_rules::FrontEnd, entry_selection,
    require_module_verdicts, with_library_records_under,
};
use crate::{CompilerLimits, LOCK_LEDGER_PREFIX, OverlapLowering, RuleSet, SourceInput};

/// `source`, a program of one file, compiled under the draft's rules as the
/// module `pkg::zoo`, whose interface is `interface`.
fn compile_in_a_late_module(source: &str, interface: &str, overlap: OverlapLowering) -> String {
    let limits = CompilerLimits::default();
    let graph = crate::form_module_graph(
        SourceInput::new(
            "modules.wfg",
            b"pkg::zoo: [std::fs, std::io, std::process, std::time];\n\nentry app = pkg::zoo::main;\n",
        ),
        limits,
    )
    .expect("the graph forms");
    let records = [
        ("zoo/module.wfm", interface.as_bytes()),
        ("zoo/main.wf", source.as_bytes()),
    ];
    let inputs = module_inputs(&graph, &records);
    let inputs = with_library_records_under(&graph, &inputs, RuleSet::Draft);
    let selection = entry_selection(&graph, ModuleEntry::Named("app")).expect("the entry exists");
    let (modules, selected) = composition_inputs(&graph, &inputs, selection.module);
    let front = FrontEnd::under(RuleSet::Draft);
    require_module_verdicts(&graph, &inputs, &modules, limits, front)
        .unwrap_or_else(|failure| panic!("the draft accepts each module: {failure}"));
    compile_selected(&selected, Some(graph.modules()), limits, overlap, &selection, front)
        .unwrap_or_else(|failure| panic!("the draft's program compiles: {failure}"))
        .module
        .into_string()
}

/// The names of the locks of the statement in `function`, in the order taken,
/// each with when it is taken.
fn locks<'text>(text: &'text str, function: &str) -> Vec<&'text str> {
    text.lines()
        .filter_map(|line| line.strip_prefix(LOCK_LEDGER_PREFIX))
        .filter(|line| line.contains(&format!("{function}  ")))
        .filter_map(|line| line.split_once("targets(")?.1.split("; ").next())
        .collect()
}

fn runs(source: &str, interface: &str, function: &str) {
    for overlap in [OverlapLowering::Off, OverlapLowering::On] {
        let text = compile_in_a_late_module(source, interface, overlap);
        let locks = locks(&text, function);
        assert!(
            locks.len() > 1 && locks[0].starts_with("state)"),
            "the cancellation's lock comes first: {locks:?}"
        );
        let output = crate::backend::tests::compile_and_run_with(&text, &[]);
        assert_eq!(output.status.code(), Some(0), "{overlap:?}: {output:?}");
        assert!(output.stderr.is_empty(), "{overlap:?}: {output:?}");
    }
}

/// [SHARE-3, WAIT-2] the program of the ledger's order between a flag and the
/// updates around its firing, with the locks in the other order.
#[test]
fn a_cancellation_locked_before_maps_is_held_with_them() {
    runs(
        include_str!("../../../../tests/programs/next/cancellation_beside_maps.wf"),
        "public fn main() -> status: std::process::ExitStatus pure waits doc \"Runs the program.\";\n",
        "look_inside",
    );
}

/// [SHARE-3, WAIT-2] the wakes, the ways out and the loops beside a
/// cancellation, with the locks in the other order.
#[test]
fn a_cancellation_locked_before_an_objects_parts_keeps_them_on_every_way_out() {
    runs(
        include_str!("../../../../tests/programs/next/cancellation_beside_parts.wf"),
        "public fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits doc \"Runs the program.\";\n",
        "leave",
    );
}
