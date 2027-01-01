//! The code of a split that reads nothing the permission has not compared:
//! what a leaf's copy takes from the original, and what the sequential clone
//! of a splitting function leaves out.

use super::{emit_with_overlap, emitted_body};

const PROGRAM: &[u8] = include_bytes!("../../../../tests/programs/parallel/added_reads.wf");

/// The text of `body` from each block whose label holds `label` up to the
/// next block that belongs to no such one.
fn blocks<'b>(body: &'b str, label: &str) -> Vec<&'b str> {
    let mut found = Vec::new();
    let mut within = false;
    for line in body.lines() {
        if !line.starts_with(' ') && line.ends_with(':') {
            within = line.contains(label);
        } else if within {
            found.push(line);
        }
    }
    found
}

/// A leaf's copy of a window of records takes the window's own length and
/// nothing of a record: the helper's row names one number of it.
#[test]
fn a_leaf_copies_no_word_the_helper_does_not_read() {
    let module = emit_with_overlap(PROGRAM);
    let chunk = module
        .split("\ndefine ")
        .find(|function| {
            function.contains("@wf__par_chunk_records.") && function.contains(".zero.done:")
        })
        .expect("the outer loop's chunk prepares the inner loop's blocks");
    let prepared = blocks(chunk, ".zero.done");
    let loads = prepared
        .iter()
        .filter(|line| line.contains(" = load "))
        .collect::<Vec<_>>();
    assert_eq!(loads.len(), 1, "{prepared:#?}");
    assert!(loads[0].contains(".measures.word.0 = load i64"), "{loads:?}");
    assert!(
        !chunk.contains(".measures.element"),
        "no record's own window is looked at:\n{chunk}"
    );
}

/// A helper that reads a length beside the cells it updates has it in the
/// copy, and the box it goes through keeps no scalar around it.
#[test]
fn a_leaf_copies_what_the_helper_s_row_names() {
    let module = emit_with_overlap(PROGRAM);
    let body = emitted_body(&module, "ancestor_scalar");
    assert!(!body.is_empty());
    for function in module.split("\ndefine ").filter(|function| {
        function.contains("@wf__par_chunk_ancestor_scalar.")
    }) {
        // The struct that holds the tag and the box is rebuilt in a slot: the
        // pointer alone is stored into it.
        for line in function.lines().filter(|line| line.contains("indexed.reference")) {
            assert!(!line.contains(" = load i64"), "{line}\n{function}");
        }
    }
}
