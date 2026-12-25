//! Every kind of step the new checker's paths have is a step kind of
//! `tests/conformance/reference-table.jsonl`, the table of the cases that show
//! which events end which references [REF-2], or is no way to form a reference.
//! The draft names a selector such as `all` only in its prose, which the
//! table's own check (`.github/check-reference-table.py`) does not read, so a
//! selector is noticed here, when the checker gains its step.

use crate::semantic::kernel::state::values::Step;

const TABLE: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../tests/conformance/reference-table.jsonl"
));

/// Where the table has a kind of step.
#[derive(Clone, Copy)]
enum Place {
    /// The step kind of its `step` cells.
    Kind(&'static str),
    /// No reference is formed by it, for this reason.
    NoReference(&'static str),
}

/// The arms are the match and the list the test reads, so a step kind cannot
/// have an arm the test does not read.
macro_rules! places {
    ($($step:pat => $place:expr,)*) => {
        fn place(step: &Step) -> Place {
            match step {
                $($step => $place,)*
            }
        }
        const PLACES: &[Place] = &[$($place),*];
    };
}

places! {
    Step::Field(_) => Place::Kind("field"),
    Step::Payload { .. } => Place::Kind("payload"),
    Step::Deref => Place::Kind("content"),
    Step::Index(_) => Place::Kind("index"),
    Step::Key(_) => Place::Kind("key"),
    Step::Entries(_) => Place::Kind("entries"),
    Step::Page(_) => Place::Kind("page"),
    Step::Range { .. } => Place::Kind("range"),
    Step::All => Place::Kind("all"),
    Step::Tail(_) => Place::Kind("loop-carried"),
    Step::Measure(_) => Place::NoReference("no source write replaces a measure's prefix alone, and its events are its window's"),
    Step::Part { .. } => Place::NoReference("only an effect row names a part of a window"),
    Step::Tag => Place::NoReference("only a relation reads which variant a value holds"),
}

#[test]
fn every_step_kind_has_its_cells_in_the_reference_table() {
    let _: fn(&Step) -> Place = place;
    let missing: Vec<_> = PLACES
        .iter()
        .filter_map(|place| match place {
            Place::Kind(kind) => {
                let cell = format!("{{\"cell\": \"step/{kind}/");
                (!TABLE.lines().any(|line| line.starts_with(&cell))).then_some(*kind)
            }
            Place::NoReference(why) => why.is_empty().then_some("a step kind without a reason"),
        })
        .collect();
    assert!(
        missing.is_empty(),
        "the reference table has no cells for the step kinds {missing:?}"
    );
}
