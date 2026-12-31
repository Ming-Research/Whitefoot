//! The type inventory that release helpers are decided from is collected once
//! for each emission, so the work of emitting a module does not grow with the
//! number of releases in it.
//!
//! Every case counts how often the emitter collected the program's types
//! while it emitted, for a program with one release site and for a program
//! with twenty.

use crate::backend::emitter::{emit_prepared_llvm, prepare_dispatch_layout, type_collections};
use crate::target::TargetLayout;

use super::{compile, match_dispatch::handler_words::HANDLER_CELLS, system::with_ir};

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
    assert!(
        source.contains(anchor),
        "the fixture's `run` begins as expected"
    );
    let mut locals = String::from(anchor);
    for index in 0..sites {
        locals.push_str(&format!(
            "  let held{index} = box_slots_new::<Box<u64>>(capacity: 1_u64);\n"
        ));
    }
    source.replacen(anchor, &locals, 1).into_bytes()
}

/// Emitting a planned dispatch module collects the types of its program once,
/// whatever the number of releases it holds. Planning the layout of this
/// program reaches no release lookup, so only emission is counted.
#[test]
fn emitting_a_planned_dispatch_module_collects_the_program_types_once() {
    let emission = |sites: usize| {
        with_ir(&dispatch_source_with_releases(sites), |program| {
            let target = TargetLayout::host().expect("host target");
            let prepared =
                prepare_dispatch_layout(program, target, false).expect("composition plan");
            let before = type_collections();
            emit_prepared_llvm(&prepared, target).expect("emission");
            type_collections() - before
        })
    };
    let one = emission(1);
    let many = emission(MANY);
    assert_eq!(one, 1, "emission with 1 release site: {one} collections");
    assert_eq!(
        many, 1,
        "emission with {MANY} release sites: {many} collections"
    );
}
