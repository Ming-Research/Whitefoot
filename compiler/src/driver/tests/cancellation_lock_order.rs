//! [SHARE-3] a statement's locks are taken in the order of its states' types,
//! and a type's place follows the module that declares it. In a program of one
//! file every state comes before `std::time`'s cancellation state; in a module
//! whose path follows `std.time` the cancellation comes first, so its lock is
//! taken before those of the parts of the object beside it.

use super::module_inputs;
use crate::driver::{
    ModuleEntry, compile_selected, composition_inputs, entry_selection, require_module_verdicts,
    with_library_records,
};
use crate::{CompilerLimits, LOCK_LEDGER_PREFIX, OverlapLowering, SourceInput};

/// `source`, a program of one file, compiled as the module `pkg::zoo`, whose interface is
/// `interface`.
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
    let inputs = with_library_records(&graph, &inputs);
    let selection = entry_selection(&graph, ModuleEntry::Named("app")).expect("the entry exists");
    let (modules, selected) = composition_inputs(&graph, &inputs, selection.module);
    let front = None;
    require_module_verdicts(&graph, &inputs, &modules, limits, front)
        .unwrap_or_else(|failure| panic!("each module is accepted: {failure}"));
    compile_selected(
        &selected,
        Some(graph.modules()),
        limits,
        overlap,
        &selection,
        front,
    )
    .unwrap_or_else(|failure| panic!("the program compiles: {failure}"))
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

/// Follow a handle parameter to its backing slot, then to the actual read
/// of that slot. State address calculations can occur in a different order.
fn handle_load<'a>(before: &'a str, parameter: &str) -> (usize, &'a str) {
    let store = format!("store ptr {parameter}, ptr ");
    let slot = before
        .lines()
        .find_map(|line| line.trim().strip_prefix(&store))
        .expect("the handle has a backing slot")
        .split(',')
        .next()
        .unwrap();
    before
        .lines()
        .enumerate()
        .find_map(|(position, line)| {
            let (value, address) = line.trim().split_once(" = load ptr, ptr ")?;
            (address.split(',').next() == Some(slot)).then_some((position, value))
        })
        .unwrap_or_else(|| panic!("no handle read from {slot} in {before}"))
}

fn check_handle_order(text: &str) {
    let body = text
        .split("\ndefine ")
        .find(|body| {
            let header = body.lines().next();
            header.is_some_and(|header| header.contains("wait_for_field("))
        })
        .expect("wait_for_field definition");
    let (before, acquire) = body
        .split_once("@wf__shared_acquire(ptr ")
        .expect("first lock");
    // The waiting entry receives the result and parent before the source parameters.
    let header = before.lines().next().unwrap();
    let (_, parameters) = header.split_once("wait_for_field(").unwrap();
    let mut parameters = parameters
        .split(',')
        .skip(2)
        .map(|arg| arg.split_whitespace().last().unwrap());
    let (board_at, _) = handle_load(before, parameters.next().expect("board"));
    let (stop_at, stop) = handle_load(before, parameters.next().expect("stop"));
    assert!(
        board_at < stop_at,
        "board must be read before stop: {before}"
    );
    assert_eq!(
        acquire.split_once(',').unwrap().0,
        stop,
        "stop must be acquired first: {before}"
    );
}

/// [SHARE-3, WAIT-2] the wakes, the ways out and the loops beside a
/// cancellation, with the locks in the other order. The program reads the flag
/// before it reaches each part, and an update made without its part's lock is
/// lost from a count.
#[test]
fn a_cancellation_locked_before_an_objects_parts_keeps_them_on_every_way_out() {
    let source = include_str!("../../../../tests/programs/cancellation_beside_parts.wf");
    let interface = "public fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits doc \"Runs the program.\";\n";
    for overlap in [OverlapLowering::Off, OverlapLowering::On] {
        let text = compile_in_a_late_module(source, interface, overlap);
        check_handle_order(&text);
        let locks = locks(&text, "leave");
        assert!(
            locks.len() > 1 && locks[0].starts_with("state)"),
            "the cancellation's lock comes first: {locks:?}"
        );
        let output = crate::backend::tests::compile_and_run_with(&text, &[]);
        assert_eq!(output.status.code(), Some(0), "{overlap:?}: {output:?}");
        assert!(output.stderr.is_empty(), "{overlap:?}: {output:?}");
    }
}

/// [SHARE-2, SHARE-3] the same with several cancellations, which are then the
/// first locks of a statement: a statement that waits among them asks again,
/// and one whose guard is false starts its next attempt from the first.
#[test]
fn several_cancellations_locked_before_an_object_are_held_at_one_point() {
    let source = include_str!("../../../../tests/programs/cancellation_groups.wf");
    let interface = "public fn main() -> status: std::process::ExitStatus pure waits doc \"Runs the program.\";\n";
    for overlap in [OverlapLowering::Off, OverlapLowering::On] {
        let text = compile_in_a_late_module(source, interface, overlap);
        let locks = locks(&text, "wait_direct");
        assert!(
            locks.len() == 2
                && locks[0].starts_with("first, second)")
                && locks[1].starts_with("t)"),
            "the cancellations' locks come first: {locks:?}"
        );
        let output = crate::backend::tests::compile_and_run_with(&text, &[]);
        assert_eq!(output.status.code(), Some(0), "{overlap:?}: {output:?}");
        assert!(output.stderr.is_empty(), "{overlap:?}: {output:?}");
    }
}
