//! [PAR-4] what a helper that reads a measure of what it accumulates into may and may not do beside
//! it. The reference is the specification's PAR-4: the helper's body writes the referent only by
//! accumulations with one row or one mark and reads it only as their old values or in a measure no
//! such write reaches, and every pair of iterations of a granted loop gives the sequential result.

use super::{concrete, kind, only_loop, report};

/// The verdict of the one loop of `loops`, which runs `body` over `cells`, a
/// reference of type `ty`, beside `helpers`, with the report.
fn verdict(helpers: &str, ty: &str, body: &str) -> (String, String) {
    let functions = concrete(&format!(
        "{helpers}\nfn loops(cells: &{ty}, n: u64) -> result: unit writes(cells) {{\n  for (i in 0_u64..n) {{\n{body}  }}\n  return unit;\n}}\n"
    ));
    (
        kind(&only_loop(&functions, "loops").verdict),
        report(&functions, "loops"),
    )
}

fn granted(helpers: &str, ty: &str, body: &str) {
    let (verdict, report) = verdict(helpers, ty, body);
    assert_eq!(verdict, "granted", "{report}");
}

fn refused(helpers: &str, ty: &str, body: &str) {
    let (verdict, report) = verdict(helpers, ty, body);
    assert_ne!(verdict, "granted", "{report}");
}

/// A helper of `[u64]` that runs `body` once the length is above 1.
fn guarded(name: &str, parameters: &str, body: &str) -> String {
    format!(
        "fn {name}(cells: &[u64]{parameters}) -> result: unit writes(cells) {{\n  if 1_u64 < cells^.len {{\n{body}  }}\n  return unit;\n}}\n"
    )
}

/// The last iteration decides the cell: one helper writes two constants, or
/// its caller's value, or each instance of a generic helper its own constant.
#[test]
fn a_mark_that_is_not_one_constant_in_every_iteration_is_refused() {
    let two = guarded(
        "mark",
        ", low: Bool",
        "    if low {\n      set cells^[0_u64] = 1_u64;\n    } else {\n      set cells^[0_u64] = 2_u64;\n    }\n",
    );
    refused(
        &two,
        "[u64]",
        "    let low = i < 3_u64;\n    mark(cells: cells, low: low);\n",
    );
    let passed = guarded("mark", ", value: u64", "    set cells^[0_u64] = value;\n");
    refused(&passed, "[u64]", "    mark(cells: cells, value: i);\n");
    let generic = "fn mark<const n: u64>(cells: &[u64]) -> result: unit writes(cells) {\n  if 1_u64 < cells^.len {\n    set cells^[0_u64] = n;\n  }\n  return unit;\n}\n";
    refused(
        generic,
        "[u64]",
        "    mark::<1>(cells: cells);\n    mark::<2>(cells: cells);\n",
    );
}

/// One helper with two rows, and two helpers with one row each, on one cell:
/// `(c + i) * 2` depends on the order of the iterations.
#[test]
fn two_rows_on_one_cell_are_refused_in_one_helper_and_across_two() {
    let add = "    set cells^[0_u64] = cells^[0_u64] +wrap value;\n";
    let double = "    set cells^[0_u64] = cells^[0_u64] *wrap value;\n";
    let both = guarded("both", ", value: u64", &format!("{add}{double}"));
    refused(&both, "[u64]", "    both(cells: cells, value: i);\n");
    let apart = format!(
        "{}\n{}",
        guarded("add", ", value: u64", add),
        guarded("scale", ", value: u64", double)
    );
    refused(
        &apart,
        "[u64]",
        "    add(cells: cells, value: i);\n    scale(cells: cells, value: i);\n",
    );
    granted(&apart, "[u64]", "    add(cells: cells, value: i);\n");
}

/// The old value of a cell, or another cell of the array, that decides where
/// or whether the helper writes, or leaves it as a result, shows how many
/// iterations ran before.
#[test]
fn an_element_that_reaches_a_subscript_a_test_or_the_result_is_refused() {
    let subscript = guarded(
        "add",
        ", value: u64",
        "    let at = cells^[1_u64];\n    if at < cells^.len {\n      set cells^[at] = cells^[at] +wrap value;\n    }\n",
    );
    refused(&subscript, "[u64]", "    add(cells: cells, value: i);\n");
    let test = guarded(
        "add",
        ", value: u64",
        "    let old = cells^[0_u64];\n    if old < 9_u64 {\n      set cells^[0_u64] = old +wrap value;\n    }\n",
    );
    refused(&test, "[u64]", "    add(cells: cells, value: i);\n");
    let result = "fn add(cells: &[u64], value: u64) -> result: u64 writes(cells) {\n  if 1_u64 < cells^.len {\n    let old = cells^[0_u64];\n    set cells^[0_u64] = old +wrap value;\n    return old;\n  }\n  return 0_u64;\n}\n";
    refused(
        result,
        "[u64]",
        "    let old = add(cells: cells, value: i);\n    if old == 3_u64 {\n      return unit;\n    }\n",
    );
    refused(
        result,
        "[u64]",
        "    let old = add(cells: cells, value: i);\n",
    );
}

/// [TYPE-12] whether a mark's value has a measure is asked over the whole
/// chain of calls: the length may be read above the call that marks, or below
/// a caller that marks, and the array may lie inside a struct.
#[test]
fn a_mark_with_a_measure_and_a_length_read_in_two_functions_of_one_chain_is_refused() {
    let items = "struct Row {\n  values: Array<u64, 2>;\n  tag: u64;\n}\n\nconst blank: Row = Row(values:[0_u64, 0_u64], tag: 0_u64);\n\nfn wipe(cells: &Array<Row, 2>) -> result: unit writes(cells) {\n  set cells^[0_u64] = blank;\n  return unit;\n}\n";
    granted(items, "Array<Row, 2>", "    wipe(cells: cells);\n");
    let above = format!(
        "{items}\nfn outer(cells: &Array<Row, 2>) -> result: unit writes(cells) {{\n  let width = cells^[0_u64].values.len;\n  wipe(cells: cells);\n  return unit;\n}}\n"
    );
    refused(&above, "Array<Row, 2>", "    outer(cells: cells);\n");
}

/// [PAR-4] "a measure of the referent or of a part of it": an outer window's
/// element's length, which an accumulation into that element's slots leaves.
#[test]
fn the_length_of_a_part_admits_an_accumulation_into_that_part() {
    let add = "fn add(cells: &Slots<Slots<u64, 4>, 4>, value: u64) -> result: unit writes(cells) {\n  if 0_u64 < cells^.len {\n    if 0_u64 < cells^[0_u64].len {\n      set cells^[0_u64][0_u64] = cells^[0_u64][0_u64] +wrap value;\n    }\n  }\n  return unit;\n}\n";
    granted(
        add,
        "Slots<Slots<u64, 4>, 4>",
        "    add(cells: cells, value: i);\n",
    );
    refused(
        add,
        "Slots<Slots<u64, 4>, 4>",
        "    add(cells: cells, value: i);\n    if cells^.len > 0_u64 {\n      let none = slots_new::<u64, 4>();\n      set cells^[0_u64] = move none;\n    }\n",
    );
}

/// [PAR-4] a length read through a call whose row names the length alone is a
/// read in a measure of the referent, as a read written in the helper is; a
/// call whose row reads the whole array is not.
#[test]
fn a_length_read_through_a_call_is_judged_by_the_call_s_row() {
    let helpers = |row: &str, body: &str| {
        format!(
            "fn probe(cells: &Slots<u64, 8>) -> n: u64 reads({row}) {{\n{body}}}\n\nfn add(cells: &Slots<u64, 8>, value: u64) -> result: unit writes(cells) {{\n  let n = probe(cells: cells);\n  if n < 9_u64 {{\n    if 0_u64 < cells^.len {{\n      set cells^[0_u64] = cells^[0_u64] +wrap value;\n    }}\n  }}\n  return unit;\n}}\n"
        )
    };
    let call = "    add(cells: cells, value: i);\n";
    refused(
        &helpers(
            "cells",
            "  if 0_u64 < cells^.len {\n    return cells^[0_u64];\n  }\n  return 0_u64;\n",
        ),
        "Slots<u64, 8>",
        call,
    );
    granted(
        &helpers("cells.len", "  return cells^.len;\n"),
        "Slots<u64, 8>",
        call,
    );
}
