//! The type inventory that release helpers are decided from is collected once
//! for each emission, so the work of emitting a module does not grow with the
//! number of releases in it.
//!
//! Every case counts how often the emitter collected the program's types
//! while it did one thing, for a program with one release site and for a
//! program with twenty, and requires the same count.

use crate::backend::emitter::{emit_prepared_llvm, prepare_dispatch_layout, type_collections};
use crate::target::TargetLayout;

use super::{compile, match_dispatch::HANDLER_CELLS, system::with_ir};

const MANY: usize = 20;

/// A program whose one function drops `sites` owned runs, each a
/// `Box<Slots<Box<u64>>>` whose release calls the run's release helper.
fn releasing_main(sites: usize) -> String {
    let mut source = String::from("fn main() -> status: std::process::ExitStatus pure {\n");
    for index in 0..sites {
        source.push_str(&format!(
            "  let slots{index} = box_slots_new::<Box<u64>>(capacity: 2_u64);\n  let boxed{index} = box_new::<u64>(value: 7_u64);\n  place_back(window: &slots{index}.inner, value: move boxed{index});\n"
        ));
    }
    source.push_str("  return std::process::exit_status(code: 0_u8);\n}\n");
    source
}

fn compile_collections(sites: usize) -> usize {
    let source = releasing_main(sites);
    let before = type_collections();
    compile(source.as_bytes());
    type_collections() - before
}

#[test]
fn a_compilation_collects_the_program_types_the_same_number_of_times_for_any_number_of_releases() {
    let one = compile_collections(1);
    let many = compile_collections(MANY);
    assert!(one > 0, "the compilation must be observed collecting types");
    assert_eq!(
        one, many,
        "collections for 1 release site: {one}, for {MANY}: {many}"
    );
}

/// `run` of the dispatch-loop program, with `sites` owned runs created before
/// its loop and released at each of its returns.
fn dispatch_source_with_releases(sites: usize) -> Vec<u8> {
    let source = String::from_utf8(HANDLER_CELLS.to_vec()).expect("the fixture is text");
    let anchor = "  let n = code^.inner.len;\n";
    assert!(source.contains(anchor), "the fixture's `run` begins as expected");
    let mut locals = String::from(anchor);
    for index in 0..sites {
        locals.push_str(&format!(
            "  let held{index} = box_slots_new::<Box<u64>>(capacity: 1_u64);\n"
        ));
    }
    source.replacen(anchor, &locals, 1).into_bytes()
}

/// Planning the dispatch layout and emitting the planned module each collect
/// the types of the program they run on a fixed number of times, whatever its
/// number of releases; emitting collects them once.
#[test]
fn dispatch_planning_and_emission_collect_the_program_types_a_fixed_number_of_times() {
    let measure = |sites: usize| {
        with_ir(&dispatch_source_with_releases(sites), |program| {
            let target = TargetLayout::host().expect("host target");
            let start = type_collections();
            let prepared =
                prepare_dispatch_layout(program, target, false).expect("composition plan");
            let planned = type_collections();
            emit_prepared_llvm(&prepared, target).expect("emission");
            (planned - start, type_collections() - planned)
        })
    };
    let (plan_one, emit_one) = measure(1);
    let (plan_many, emit_many) = measure(MANY);
    assert_eq!(
        emit_one, 1,
        "emission collects the program's types once, not {emit_one} times"
    );
    assert_eq!(
        emit_many, 1,
        "emission of {MANY} release sites collects {emit_many} times"
    );
    assert!(plan_one > 0, "planning must be observed collecting types");
    assert_eq!(
        plan_one, plan_many,
        "planning collected {plan_one} times for 1 release site and {plan_many} for {MANY}"
    );
}
