//! [REF-4, OP-15] the checker's permission of a segment reference's formation beside a statement
//! that replaces the whole or writes a segment.

use super::super::segment_references::{FUNCTIONS, corners};
use super::{concrete, grants, kind, only_loop, report};

#[test]
fn a_segment_reference_reads_the_length_it_captures() {
    let functions = concrete(FUNCTIONS);
    let pairs = [
        (
            "replaced_before_all",
            "swap(first: &s, second: &t)",
            "let run = &s.inner.all",
            false,
        ),
        (
            "replaced_after_one",
            "let run = &s.inner[0_u64]",
            "swap(first: &s, second: &t)",
            false,
        ),
        (
            "written_before_all",
            "fill(item: 4_u64",
            "let run = &s.inner.all",
            true,
        ),
        (
            "written_before_another",
            "fill(item: 4_u64",
            "let run = &s.inner[1_u64]",
            true,
        ),
    ];
    let wrong = pairs
        .into_iter()
        .filter(|(name, first, second, granted)| {
            grants(&functions, name, first, second) != *granted
        })
        .map(|(name, ..)| format!("{name}: {}", report(&functions, name)))
        .collect::<Vec<_>>();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [PAR-2] iteration i reads the length of segment i alone.
#[test]
fn a_loop_forming_and_filling_its_own_segment_keeps_its_permission() {
    let functions = concrete(FUNCTIONS);
    assert_eq!(
        kind(&only_loop(&functions, "each_its_own").verdict),
        "granted",
        "{}",
        report(&functions, "each_its_own")
    );
}

/// The corner pairs and loops the active permission's test judges too.
#[test]
fn the_corners_of_a_segments_length_read_are_judged_alike() {
    let functions = concrete(corners::FUNCTIONS);
    let pairs = corners::PAIRS.map(|(name, first, second, _)| {
        (
            name,
            first,
            second,
            grants(
                &functions,
                name,
                &format!("{first}("),
                &format!("{second}("),
            ),
        )
    });
    let loops = corners::LOOPS.map(|(name, _)| {
        (
            name,
            kind(&only_loop(&functions, name).verdict) == "granted",
        )
    });
    let reports = corners::LOOPS
        .map(|(name, _)| report(&functions, name))
        .join("\n");
    assert_eq!(
        (pairs, loops),
        (corners::PAIRS, corners::LOOPS),
        "{reports}"
    );
}

/// Rows below which a loop forms references or reads lengths.
const ROWS: &str = r#"const widths: Array<u64, 2> =[1_u64, 2_u64];

struct Row {
  cells: Box<Segments<u64>>;
  book: Box<Paged<u64>>;
  stamp: u64;
}

fn row() -> result: Row pure {
  let cells = box_segments_filled::<u64>(lengths: &widths[0_u64..2_u64], value: 7_u64);
  let book = box_paged_new::<u64>(capacity: 1_u64);
  return Row(cells: move cells, book: move book, stamp: 0_u64);
}

fn ignore(run: &[u64]) -> result: unit pure {
  return unit;
}
"#;

/// A loop whose iteration k reads and writes `out` by `body`, where `e` is an
/// element that the certificate's inverse keeps apart from every other
/// iteration's.
fn certified_rows(out: &str, requires: &str, body: &str) -> String {
    format!(
        "{ROWS}\nfn scatter(left: Bool, order: &Slots<u64, 8>, pos: &Slots<u64, 8>, out: &{out}) -> result: unit reads(order), writes(out) contract {{\n  requires pos^.len == out^.len;\n  requires forall inv(k in 0_u64..order^.len) when order^[k] < out^.len: pos^[order^[k]] == k;\n{requires}}} {{\n  let count = order^.len;\n  for (\n    k in 0_u64..count,\n    apart(i, j) {{\n    }}\n  ) {{\n    let e = order^[k];\n{body}  }}\n  return unit;\n}}\n{}",
        super::MAIN
    )
}

/// [PAR-3, REF-4] a certificate compares the length that forming a
/// segment, `all` or page reference below an element reads, as it compares a
/// length written out, that of one segment included. Whole paths are
/// compared, so a write of a sibling field of the element read is disjoint
/// from it.
#[test]
fn a_certificate_compares_the_length_a_formation_reads() {
    let slots = "Slots<Row, 8>";
    let paged = "Paged<Row>";
    let replace = "    if e < out^.len {\n      set out^[e] = row();\n    }\n";
    let stamp = "    if e < out^.len {\n      set out^[e].stamp = k;\n    }\n";
    let joined = |read: &str| {
        format!(
            "    if 1_u64 < out^.len {{\n      let r = &out^[0_u64];\n      if left {{\n        set r = &out^[1_u64];\n      }}\n      {read}\n    }}\n{replace}"
        )
    };
    let paged_base = |read: &str| {
        format!(
            "    let page = &out^.pages[0_u64];\n    if 0_u64 < page^.len {{\n      {read}\n    }}\n{replace}"
        )
    };
    let first = "  requires 0_u64 < out^.len;\n";
    let one = format!("{first}  requires 0_u64 < out^[0_u64].cells.inner.len;\n");
    let page = format!("{first}  requires 0_u64 < out^[0_u64].book.inner.pages.len;\n");
    let some_page = "  requires 0_u64 < out^.pages.len;\n";
    let shapes = [
        (
            "all of a fixed element",
            certified_rows(
                slots,
                "",
                &format!(
                    "    if 0_u64 < out^.len {{\n      ignore(run: &out^[0_u64].cells.inner.all);\n    }}\n{replace}"
                ),
            ),
            false,
        ),
        (
            "all through a joined reference",
            certified_rows(slots, "", &joined("ignore(run: &r^.cells.inner.all);")),
            false,
        ),
        (
            "a length through a joined reference",
            certified_rows(slots, "", &joined("let seen = r^.cells.inner.len;")),
            false,
        ),
        (
            "all below a page's element",
            certified_rows(
                paged,
                some_page,
                &paged_base("ignore(run: &page^[0_u64].cells.inner.all);"),
            ),
            false,
        ),
        (
            "a length below a page's element",
            certified_rows(
                paged,
                some_page,
                &paged_base("let seen = page^[0_u64].cells.inner.len;"),
            ),
            false,
        ),
        (
            "one segment beside a sibling field",
            certified_rows(
                slots,
                &one,
                &format!("    ignore(run: &out^[0_u64].cells.inner[0_u64]);\n{stamp}"),
            ),
            true,
        ),
        (
            "one segment's written length beside a sibling field",
            certified_rows(
                slots,
                &one,
                &format!("    let seen = out^[0_u64].cells.inner[0_u64].len;\n{stamp}"),
            ),
            true,
        ),
        (
            "a page beside a sibling field",
            certified_rows(
                slots,
                &page,
                &format!("    ignore(run: &out^[0_u64].book.inner.pages[0_u64]);\n{stamp}"),
            ),
            true,
        ),
        (
            "every form below its own element",
            certified_rows(
                slots,
                "",
                "    if e < out^.len {\n      set out^[e] = row();\n      ignore(run: &out^[e].cells.inner.all);\n      if 0_u64 < out^[e].cells.inner.len {\n        ignore(run: &out^[e].cells.inner[0_u64]);\n        let seen = out^[e].cells.inner[0_u64].len;\n      }\n      if 0_u64 < out^[e].book.inner.pages.len {\n        ignore(run: &out^[e].book.inner.pages[0_u64]);\n      }\n    }\n",
            ),
            true,
        ),
    ];
    assert_certificates(&shapes);
}

/// Checks that each program of `shapes` is accepted where its certificate is
/// to hold and rejected at the certificate where not.
fn assert_certificates(shapes: &[(&str, String, bool)]) {
    let wrong = shapes
        .iter()
        .filter_map(|(name, source, holds)| {
            let (outcome, _) = super::judged(source);
            let as_said = if *holds {
                outcome == "accepted"
            } else {
                outcome.contains("rule: Par3")
            };
            (!as_said).then(|| format!("{name}: {outcome}"))
        })
        .collect::<Vec<_>>();
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// [PAR-3, REF-4, EFF-5] the length read reaches the certificate from a
/// loop inside, through a reference formed before the loop or rebound in it,
/// and through a helper's row; the lengths a callee's requirement names are
/// proof alone and read nothing.
#[test]
fn a_certificate_finds_a_length_read_wherever_the_iteration_makes_it() {
    let slots = "Slots<Row, 8>";
    let replace = "    if e < out^.len {\n      set out^[e] = row();\n    }\n";
    let stamp = "    if e < out^.len {\n      set out^[e].stamp = k;\n    }\n";
    let first = "  requires 0_u64 < out^.len;\n";
    let two = "  requires 1_u64 < out^.len;\n";
    let one = format!(
        "{first}  requires 0_u64 < out^[0_u64].cells.inner.len;\n  requires 0_u64 < out^[0_u64].cells.inner[0_u64].len;\n"
    );
    let helped = |source: String| {
        source.replace(
            "\nfn scatter(",
            "\nfn touch(s: &Segments<u64>) -> result: unit reads(s.len) {\n  ignore(run: &s^.all);\n  return unit;\n}\n\nfn need(row: &Row) -> result: unit pure contract {\n  requires 0_u64 < row^.cells.inner.len;\n  requires 0_u64 < row^.cells.inner[0_u64].len;\n} {\n  return unit;\n}\n\nfn scatter(",
        )
    };
    let before = |prelude: &str, source: String| {
        source.replace(
            "  let count = order^.len;\n",
            &format!("{prelude}  let count = order^.len;\n"),
        )
    };
    let shapes = [
        (
            "in a loop inside",
            certified_rows(
                slots,
                first,
                &format!(
                    "    for (m in 0_u64..2_u64) {{\n      ignore(run: &out^[0_u64].cells.inner.all);\n    }}\n{replace}"
                ),
            ),
            false,
        ),
        (
            "through a reference a loop inside rebinds",
            certified_rows(
                slots,
                two,
                &format!(
                    "    let r = &out^[0_u64];\n    for (m in 0_u64..2_u64) {{\n      ignore(run: &r^.cells.inner.all);\n      set r = &out^[1_u64];\n    }}\n{replace}"
                ),
            ),
            false,
        ),
        (
            "in a helper",
            helped(certified_rows(
                slots,
                first,
                &format!("    touch(s: &out^[0_u64].cells.inner);\n{replace}"),
            )),
            false,
        ),
        (
            "through an element named before the loop",
            before(
                "  let r = &out^[0_u64];\n",
                certified_rows(
                    slots,
                    first,
                    &format!("    ignore(run: &r^.cells.inner.all);\n{stamp}"),
                ),
            ),
            true,
        ),
        (
            "through a run named before the loop",
            before(
                "  let c = &out^[0_u64].cells.inner;\n",
                certified_rows(slots, first, &format!("    ignore(run: &c^.all);\n{stamp}")),
            ),
            true,
        ),
        (
            "in a requirement alone",
            helped(certified_rows(
                slots,
                &one,
                &format!("    need(row: &out^[0_u64]);\n{stamp}"),
            )),
            true,
        ),
    ];
    assert_certificates(&shapes);
}
