//! [OP-10, OP-13, OP-17] The values the storage rows leave, each asserted by
//! a function the new checker decides: an element a row placed, moved or
//! removed, read at an integer literal, and the length and the capacity that
//! follow. Every verdict follows from the row's Result cells.

use super::MAIN;
use super::requirement_subscripts::decided;

/// `probe` over `parameters`, with `contract`, `body` and the invariant
/// `last`.
fn probe(parameters: &str, writes: &str, contract: &str, body: &str, last: &str) -> String {
    let contract = if contract.is_empty() { String::new() } else { format!("contract {{\n{contract}}} ") };
    format!("fn probe({parameters}) -> result: unit {writes} {contract}{{\n{body}  invariant last: {last};\n  return unit;\n}}\n{MAIN}")
}

const ROWS: &str = "window: &Slots<Slots<u64, 4>, 8>, row: Slots<u64, 4>";

/// [OP-17, STATE-3] a subscript the program writes as a literal names the
/// slot the row names by its own integer, in a body that names no other
/// `u64`; the slot next to it is another.
#[test]
fn a_literal_subscript_names_the_slot_a_storage_row_does() {
    let place = "  place_back(window: window, value: move row);\n";
    let clear = "  clear(window: window);\n  place_back(window: window, value: move row);\n";
    for (contract, body) in [
        ("  requires window^.len == 0_u64;\n  requires row.len == 1_u64;\n", place),
        ("  requires window^.len == 2_u64;\n  requires row.len == 1_u64;\n", clear),
    ] {
        let source = |last: &str| probe(ROWS, "writes(window)", contract, body, last);
        decided(&source("window^[0_u64].len == 1_u64")).expect("the placed row is row 0");
        decided(&source("window^.len == 1_u64")).expect("one row is placed");
        decided(&source("window^[0_u64].len == 2_u64")).expect_err("the placed row holds one element");
    }
    let windows = "destination: &Slots<Slots<u64, 4>, 8>, source: &Slots<Slots<u64, 4>, 8>";
    let contract = "  requires destination^.len == 3_u64;\n  requires source^.len == 2_u64;\n  requires source^[1_u64].len == 1_u64;\n";
    let append = "  append(destination: destination, source: source);\n";
    let source = |last: &str| probe(windows, "writes(destination), writes(source)", contract, append, last);
    decided(&source("destination^[4_u64].len == 1_u64")).expect("row 1 of the source is row 4");
    decided(&source("destination^[3_u64].len == 1_u64")).expect_err("row 0 of the source is row 3");
}

/// [REL-1, OP-17] a relation applies a row at an integer type the body does
/// not name: what the requirement says of the application holds of the one the
/// callee requires.
#[test]
fn a_relation_may_apply_a_row_at_a_type_its_body_does_not_name() {
    let source = |most: u8| {
        let callee = format!("fn bounded(small: u8) -> result: unit pure contract {{\n  requires cvt::<u8, u32>(small) <= {most}_u32;\n}} {{\n  return unit;\n}}\n\n");
        let caller = probe("small: u8", "pure", "  requires cvt::<u8, u32>(small) <= 9_u32;\n", "  bounded(small: small);\n", "small <= 255_u8");
        format!("{callee}{caller}")
    };
    decided(&source(9)).expect("the requirement says so");
    decided(&source(8)).expect_err("the requirement admits 9");
}

/// [OP-13, OP-17] a grown cell has the capacity its call names and the length
/// it had.
#[test]
fn a_grown_cell_has_the_capacity_its_call_names() {
    for (window, row) in [("Slots", "grow"), ("Paged", "grow_paged")] {
        let parameters = format!("cell: &Box<{window}<u64>>, capacity: u64");
        let contract = "  requires capacity >= cell^.inner.cap;\n  requires cell^.inner.len == 2_u64;\n";
        let body = format!("  {row}(cell: cell, capacity: capacity);\n");
        let source = |last: &str| probe(&parameters, "writes(cell)", contract, &body, last);
        decided(&source("cell^.inner.cap == capacity")).expect("the capacity is the one named");
        decided(&source("cell^.inner.len == 2_u64")).expect("the length is kept");
        decided(&source("cell^.inner.cap <= 8_u64")).expect_err("nothing bounds the capacity");
    }
}

/// [STATE-2, STATE-4] after a branch that takes an element where there is one
/// and another that leaves the window, the length keeps its capacity's bound,
/// and nothing says an element is there.
#[test]
fn a_length_one_branch_changes_keeps_its_bounds_after_the_join() {
    let body = "  let entered = window^.len;\n  if 0_u64 < entered {\n    let gone = take_back(window: window);\n  }\n  let left = window^.len;\n";
    let source = |last: &str| probe("window: &Slots<u64, 8>", "writes(window)", "", body, last);
    decided(&source("left <= 8_u64")).expect("a length is at most the capacity");
    decided(&source("left <= 7_u64")).expect("a full window lost an element");
    decided(&source("entered >= 1_u64")).expect_err("the window may have been empty");
}
