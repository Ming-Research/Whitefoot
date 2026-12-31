//! Corner cases of what the checker answers from the specification's rules: reads of a named
//! constant through every place that may name it [STATE-2, STATE-3], const expressions of several
//! types [CONST-1], the inputs of a loop header [STATE-5, REL-4] and what a growing loop keeps
//! [OP-10]. Every verdict follows from the rule its test names, and a rejected case says at which
//! input its relation is false.

use super::refusals::{assert_refused, module_verdict_of, verdict_of};
use super::requirement_subscripts::{decided, field};
use super::{MAIN, span};

const TABLE: &str =
    "const table: Array<u64, 3> =[9_u64, 5_u64, 2_u64];\n\nconst at: u64 = 1_u64;\n\n";

fn assert_accepted(cases: &[(&str, String)]) {
    let missed = cases
        .iter()
        .filter_map(|(name, items)| {
            let (accepted, said) = verdict_of(items);
            (!accepted).then(|| format!("{name}: {said}"))
        })
        .collect::<Vec<_>>();
    assert!(
        missed.is_empty(),
        "not accepted by the checker:\n{}",
        missed.join("\n")
    );
}

/// `probe` over `i < 3`, whose `body` gives `x`, owing `floor <= x <= limit`.
fn bounded(body: &str, floor: u64, limit: u64) -> String {
    format!(
        "{TABLE}fn probe(i: u64, flag: Bool) -> result: unit pure contract {{\n  requires i < 3_u64;\n}} {{\n{body}  at_least_u(value: x, floor: {floor}_u64);\n  at_most_u(value: x, limit: {limit}_u64);\n  return unit;\n}}\n"
    )
}

/// [STATE-3] a constant's root holds one version at every point, so a read
/// through a reference to it, at a named constant's subscript or of a copy
/// is a read of that version.
#[test]
fn a_constant_is_the_same_version_through_every_place_that_names_it() {
    let named = "  let x = table[at];\n";
    let local = "  let j = 1_u64;\n  let x = table[j];\n";
    let reference = "  let r = &table;\n  let x = r^[1_u64];\n";
    let element = "  let r = &table[1_u64];\n  let x = r^;\n";
    let copied = "  let t = table;\n  let x = t[1_u64];\n";
    let looped = "  let x = 5_u64;\n  for (\n    k in 0_u64..4_u64,\n    invariant five: x == 5_u64\n  ) {\n    set x = table[1_u64];\n  }\n";
    let bodies = [
        ("a named subscript", named),
        ("a local subscript", local),
        ("a reference to the constant", reference),
        ("a reference to an element", element),
        ("a copy", copied),
        ("a read in a loop", looped),
    ];
    assert_accepted(&bodies.map(|(name, body)| (name, bounded(body, 5, 5))));
    assert_refused(&bodies.map(|(name, body)| (name, bounded(body, 5, 4))));
}

/// [STATE-3] a copy of a constant is a value of its own root: what a write
/// puts in the copy, no declaration bounds.
#[test]
fn a_written_copy_of_a_constant_has_what_was_written() {
    let element = "  let t = table;\n  set t[0_u64] = 100_u64;\n";
    let looped = "  let t = table;\n  for (k in 0_u64..3_u64) {\n    set t[k] = 100_u64;\n  }\n";
    let read = |written: &str, index: &str| format!("{written}  let x = t[{index}];\n");
    assert_accepted(&[
        (
            "the written element",
            bounded(&read(element, "0_u64"), 100, 100),
        ),
        ("another element", bounded(&read(element, "1_u64"), 5, 5)),
        ("any element", bounded(&read(element, "i"), 2, 100)),
    ]);
    assert_refused(&[
        // i == 0 reads 100.
        ("any element", bounded(&read(element, "i"), 2, 9)),
        (
            "the written element",
            bounded(&read(element, "0_u64"), 2, 9),
        ),
        // Every element is 100 after the loop.
        (
            "an element a loop wrote",
            bounded(&read(looped, "1_u64"), 2, 9),
        ),
    ]);
}

/// [STATE-2] the declaration bounds a read by the elements each of its
/// subscripts may select, a constant one its one element.
#[test]
fn nested_and_signed_constants_have_the_bounds_of_the_selected_elements() {
    let grids = |index: &str, column: &str, floor: i64, limit: i64| {
        format!(
            "struct Grid {{\n  cells: Array<i64, 2>;\n  pad: i64;\n}}\n\nconst grids: Array<Grid, 2> =[Grid(cells:[-3_i64, 4_i64], pad: 90_i64), Grid(cells:[-7_i64, 6_i64], pad: -90_i64)];\n\nfn probe(i: u64) -> result: unit pure contract {{\n  requires i < 2_u64;\n}} {{\n  let x = grids[{index}].cells[{column}];\n  at_least(value: x, floor: {floor}_i64);\n  at_most(value: x, limit: {limit}_i64);\n  return unit;\n}}\n"
        )
    };
    assert_accepted(&[
        ("one row", grids("0_u64", "i", -3, 4)),
        ("one column", grids("i", "1_u64", 4, 6)),
        ("every cell", grids("i", "i", -7, 6)),
        ("one cell", grids("1_u64", "0_u64", -7, -7)),
    ]);
    assert_refused(&[
        ("one row, below", grids("0_u64", "i", -2, 4)),
        ("one column, above", grids("i", "1_u64", 4, 5)),
        ("every cell, below", grids("i", "i", -6, 6)),
        ("one cell, above", grids("1_u64", "0_u64", -7, -8)),
    ]);
}

/// [STATE-3, CALL-6] a constant passed by reference is its one version in
/// the callee's requirement.
#[test]
fn a_requirement_reads_a_constant_its_call_borrows() {
    let types = "public struct Row {\n  public readonly small: u64;\n}\n\n";
    let call = |limit: u64, argument: &str| {
        format!(
            "const rows: Array<Row, 2> =[Row(small: 1_u64), Row(small: 4_u64)];\n\nfn need(row: &Row) -> result: unit pure contract {{\n  requires row^.small <= {limit}_u64;\n}} {{\n  return unit;\n}}\n\nfn probe(i: u64) -> result: unit pure contract {{\n  requires i < 2_u64;\n}} {{\n  need(row: &rows[{argument}]);\n  return unit;\n}}\n"
        )
    };
    let mut wrong = Vec::new();
    for (limit, argument, valid) in [
        (1, "0_u64", true),
        (4, "i", true),
        (0, "0_u64", false),
        (3, "i", false),
    ] {
        let (accepted, said) = module_verdict_of(types, &call(limit, argument));
        if accepted != valid || !said.contains(&format!("[Decided {{ accepted: {valid} }}]")) {
            wrong.push(format!("{argument} <= {limit}: {said}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [REL-2, REL-6] a local invariant reads a constant's length as a
/// requirement does.
#[test]
fn an_invariant_reads_a_constants_length() {
    let local = |bound: u64| {
        format!(
            "{TABLE}fn probe(i: u64) -> result: unit pure contract {{\n  requires i < {bound}_u64;\n}} {{\n  invariant within: i < table.len;\n  return unit;\n}}\n"
        )
    };
    assert_accepted(&[("within", local(3))]);
    // i == 3 is no position of the table.
    assert_refused(&[("one past", local(4))]);
}

/// [CONST-1] equal expressions over const generics of two types stand side
/// by side, each of its own type.
#[test]
fn derived_const_arguments_of_two_types_stand_side_by_side() {
    let source = |narrow: &str, wide: &str| {
        let need = |name: &str, ty: &str| {
            format!(
                "fn give_{name}<const n: {ty}>(x: {ty}) -> result: {ty} pure contract {{\n  ensures result <= n;\n}} {{\n  if x <= n {{\n    return x;\n  }}\n  return n;\n}}\n\nfn need_{name}<const n: {ty}>(x: {ty}) -> result: unit pure contract {{\n  requires x <= n;\n}} {{\n  return unit;\n}}\n\n"
            )
        };
        format!(
            "{}{}fn probe<const m: u8, const n: u64>(rows: &Array<u64, n / 2>, x: u8) -> result: unit reads(rows.len) {{\n  let a = give_narrow::<m / 2>(x: x);\n  need_narrow::<{narrow}>(x: a);\n  let b = rows^.len;\n  need_wide::<{wide}>(x: b);\n  return unit;\n}}\n",
            need("narrow", "u8"),
            need("wide", "u64")
        )
    };
    assert_accepted(&[("each its own", source("m / 2", "n / 2"))]);
    assert_refused(&[
        // m == 6 gives a == 3 > 2.
        ("the narrow one", source("m / 3", "n / 2")),
        // n == 6 gives b == 3 > 2.
        ("the wide one", source("m / 2", "n / 3")),
    ]);
}

/// `probe` over four rows with `loops` as its body.
fn walked(requires: &str, loops: &str) -> String {
    format!(
        "fn probe(rows: &Array<Slots<u8, 8>, 4>, i: u64, flag: Bool) -> result: u64 pure contract {{\n  requires {requires};\n}} {{\n  let j = i;\n{loops}  return j;\n}}\n{MAIN}"
    )
}

fn cited(source: &str) -> (String, String) {
    let Err(failure) = decided(source) else {
        panic!("accepted: {source}");
    };
    let text = failure.to_string();
    assert_eq!(failure.rule_id(), Some("REL-6"), "{source}{text}");
    (source[span(&failure)].to_owned(), text)
}

/// [STATE-5] each next-header input owes the read's bound with its own
/// values: the end of the body and every `continue`.
#[test]
fn a_header_subscript_is_judged_at_every_next_input() {
    let step = |skipped: &str, last: &str| {
        walked(
            "i < 4_u64",
            &format!(
                "  for (\n    k in 0_u64..9_u64,\n    invariant fits: 0_u64 <= rows^[j].len\n  ) {{\n    if flag {{\n      set j = {skipped};\n      continue;\n    }}\n    set j = {last};\n  }}\n"
            ),
        )
    };
    let verdict = decided(&step("3_u64", "0_u64"));
    assert!(verdict.is_ok(), "{verdict:?}");
    for (skipped, last) in [("4_u64", "0_u64"), ("0_u64", "4_u64")] {
        let (at, text) = cited(&step(skipped, last));
        assert_eq!(at, "[j]", "{text}");
        assert_eq!(field(&text, "place"), "LoopHeaderInvariant", "{text}");
    }
}

/// [REL-3, REL-6] of the instances one input owes, the first in written
/// order is cited: a member not derived before the read of a later one, and
/// a read before a later member that would bound it.
#[test]
fn a_header_s_first_failing_member_is_cited() {
    let low = "invariant low: j < 4_u64";
    let fits = "invariant fits: 0_u64 <= rows^[j].len";
    let both = |first: &str, second: &str| {
        walked(
            "i < 9_u64",
            &format!("  for (\n    k in 0_u64..9_u64,\n    {first},\n    {second}\n  ) {{\n  }}\n"),
        )
    };
    let (at, text) = cited(&both(fits, low));
    assert_eq!(at, "[j]", "{text}");
    let (at, text) = cited(&both(low, fits));
    assert!(at.contains("j < 4_u64"), "`{at}`: {text}");
}

/// [REL-4] each subscript of one read is bounded by the length of what it
/// subscripts, the inner one's too.
#[test]
fn each_subscript_of_a_nested_read_is_bounded() {
    let source = |outer: &str, inner: &str| {
        format!(
            "fn probe(rows: &Array<Array<Slots<u8, 8>, 2>, 4>, i: u64, j: u64) -> result: u64 pure contract {{\n  requires i < {outer};\n  requires j < {inner};\n}} {{\n  invariant fits: 0_u64 <= rows^[i][j].len;\n  return 0_u64;\n}}\n{MAIN}"
        )
    };
    let verdict = decided(&source("4_u64", "2_u64"));
    assert!(verdict.is_ok(), "{verdict:?}");
    for (outer, inner, expected) in [("5_u64", "2_u64", "[i]"), ("4_u64", "3_u64", "[j]")] {
        let (at, text) = cited(&source(outer, inner));
        assert_eq!(at, expected, "{text}");
    }
}

/// [OP-10] growth keeps a cell's length and elements at a header, and no
/// more: its capacity, another cell's growth and a callee that also fills
/// give no such fact.
#[test]
fn a_growing_loop_keeps_only_what_growth_keeps() {
    let source = |helper: &str, body: &str, claim: &str| {
        let row = if body.contains("other") {
            "writes(cell), writes(other)"
        } else {
            "writes(cell)"
        };
        format!(
            "{helper}fn probe(cell: &Box<Slots<u64>>, other: &Box<Slots<u64>>, capacity: u64, rounds: u64) -> result: unit {row} contract {{\n  requires cell^.inner.len == 1_u64;\n  requires cell^.inner.cap == 4_u64;\n  requires capacity >= cell^.inner.cap;\n  requires capacity >= other^.inner.cap;\n}} {{\n  for (\n    round in 0_u64..rounds,\n    invariant mine: capacity >= cell^.inner.cap,\n    invariant yours: capacity >= other^.inner.cap\n  ) {{\n{body}  }}\n  {claim};\n  return unit;\n}}\n"
        )
    };
    let grow = "    grow(cell: cell, capacity: capacity);\n";
    let nested = "    for (\n      again in 0_u64..rounds,\n      invariant within: capacity >= cell^.inner.cap\n    ) {\n      grow(cell: cell, capacity: capacity);\n    }\n";
    let both =
        "    grow(cell: cell, capacity: capacity);\n    grow(cell: other, capacity: capacity);\n";
    let filling = "fn fill(cell: &Box<Slots<u64>>, capacity: u64) -> result: unit writes(cell) contract {\n  requires capacity >= cell^.inner.cap;\n  ensures cell^.inner.cap <= capacity;\n} {\n  grow(cell: cell, capacity: capacity);\n  if cell^.inner.len < cell^.inner.cap {\n    place_back(window: &cell^.inner, value: 7_u64);\n  }\n  return unit;\n}\n\n";
    let fill = "    fill(cell: cell, capacity: capacity);\n";
    let length = "at_most_u(value: cell^.inner.len, limit: 1_u64)";
    assert_accepted(&[
        ("a loop in a loop", source("", nested, length)),
        ("two cells", source("", both, length)),
    ]);
    assert_refused(&[
        // capacity == 8 and rounds == 1 leave a capacity of 8.
        (
            "the capacity",
            source("", grow, "at_most_u(value: cell^.inner.cap, limit: 4_u64)"),
        ),
        // rounds == 1 leaves a length of 2.
        ("a callee that also fills", source(filling, fill, length)),
    ]);
}

/// [CALL-6, INV-2] an invariant one variant's payload carries bounds no
/// other variant's payload.
#[test]
fn a_joined_payload_s_invariant_is_its_own_variant_s() {
    let source = |arm: &str, limit: u64| {
        format!(
            "struct Leaf {{\n  v: u64;\n  invariant small(leaf): leaf.v <= 9_u64;\n}}\n\nenum Pick {{\n  Just(leaf: Leaf);\n  Raw(v: u64);\n}}\n\nfn pick(n: u64) -> p: Pick pure {{\n  if n <= 9_u64 {{\n    let leaf = Leaf(v: n);\n    return Pick::Just(leaf: leaf);\n  }}\n  return Pick::Raw(v: n);\n}}\n\nfn probe(flag: Bool, a: u64, b: u64) -> result: unit pure {{\n  let r = if flag {{\n    give pick(n: a);\n  }} else {{\n    give pick(n: b);\n  }}\n  match r {{\n    Just(leaf: got) => {{\n{}    }}\n    Raw(v: got) => {{\n{}    }}\n  }}\n  return unit;\n}}\n",
            if arm == "Just" {
                format!("      at_most_u(value: got.v, limit: {limit}_u64);\n")
            } else {
                String::new()
            },
            if arm == "Raw" {
                format!("      at_most_u(value: got, limit: {limit}_u64);\n")
            } else {
                String::new()
            },
        )
    };
    let judged = [("Just", 9, true), ("Just", 8, false), ("Raw", 9, false)]
        .into_iter()
        .filter_map(|(arm, limit, valid)| {
            let (_, said) = verdict_of(&source(arm, limit));
            (said.starts_with("accepted") != valid).then(|| format!("{arm} <= {limit}: {said}"))
        })
        .collect::<Vec<_>>();
    assert!(judged.is_empty(), "{}", judged.join("\n"));
}
