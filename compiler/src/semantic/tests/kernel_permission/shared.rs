//! [OWN-7, PAR-1, PAR-2, PAR-3, PAR-4] the permission over references that
//! may name several places: judged position by position, with work that
//! grows with the graph of places and not with the paths through it.

use super::{Apart, Disposition, certified, concrete, function, kind, only_loop, report};
use crate::semantic::kernel::tallies::{Counting, Tally};

/// A loop that writes the cell at the row and the column its binder names,
/// where `distinct` holds for two binders under `when`.
fn scatter(when: &str) -> String {
    format!(
        "fn scatter_cells(row: &[u64], col: &[u64], g: &Array<Array<u64, 8>, 8>) -> result: unit reads(row), reads(col), writes(g) contract {{\n  requires col^.len == row^.len;\n  requires forall rows(k in 0_u64..row^.len): row^[k] < 8_u64;\n  requires forall cols(k in 0_u64..col^.len): col^[k] < 8_u64;\n  requires forall distinct(p in 0_u64..row^.len, q in 0_u64..row^.len) when {when}: p == q;\n}} {{\n  let count = row^.len;\n  for (\n    k in 0_u64..count,\n    apart(i, j) {{\n      use distinct(i, j);\n    }}\n  ) {{\n    let r = row^[k];\n    let c = col^[k];\n    set g^[r][c] = k;\n  }}\n  return unit;\n}}\n"
    )
}

/// [OWN-7, PAR-3] two places are apart where the steps at one position
/// select different storages: a row and a column that differ only as a pair
/// separate no position, and a row, or a column, that differs on its own
/// does.
#[test]
fn a_certificate_separates_by_one_position_and_not_by_two_together() {
    let (apart, shown) = certified(
        &scatter("row^[p] == row^[q], col^[p] == col^[q]"),
        "scatter_cells",
    );
    let Some(Apart::Rejects {
        overlapping,
        refuted,
        ..
    }) = &apart
    else {
        panic!("neither the row nor the column separates alone: {apart:?}: {shown}");
    };
    assert_eq!(
        (overlapping.disposition, *refuted),
        (Disposition::Open, false),
        "{shown}"
    );
    assert!(
        overlapping.first.kind.writes() && overlapping.second.kind.writes(),
        "{shown}"
    );
    for when in ["row^[p] == row^[q]", "col^[p] == col^[q]"] {
        let (apart, shown) = certified(&scatter(when), "scatter_cells");
        assert_eq!(apart, Some(Apart::Holds), "{when} separates alone: {shown}");
    }
}

/// A loop that writes, by `body`, through a reference that takes the element
/// `one` or `two` names, `one` a value of `a` and `two` one of `b`. The
/// values of `a` differ from each other, and those of `b`, by facts a problem
/// instantiates by itself. That a value of `a` differs from one of `b` is
/// stated of `x` and `y`, which equal them through one more array each, too
/// far for a problem that does not read them to reach: it holds only between
/// the iterations a step names, in the order it names them.
fn either(steps: &str, body: &str) -> String {
    let arrays = ["a", "s", "x", "b", "t", "y"];
    let parameters = arrays.map(|array| format!(", {array}: &[u64]")).concat();
    let lengths = arrays
        .map(|array| format!("  requires {array}^.len == flags^.len;\n"))
        .concat();
    let equal = [("a", "s"), ("s", "x"), ("b", "t"), ("t", "y")]
        .map(|(one, other)| format!("  requires forall {one}_{other}(k in 0_u64..{one}^.len): {one}^[k] == {other}^[k];\n"))
        .concat();
    format!(
        "fn put(cells: &Array<u64, 2>, m: u64, n: u64) -> result: unit writes(cells[m]), writes(cells[n]) contract {{\n  requires m < 2_u64;\n  requires n < 2_u64;\n}} {{\n  set cells^[m] = 1_u64;\n  set cells^[n] = 2_u64;\n  return unit;\n}}\n\nfn scatter_either(flags: &[Bool]{parameters}, c: &[u64], out: &[Array<u64, 2>]) -> result: unit reads(flags), reads(a), reads(b), reads(c), writes(out) contract {{\n{lengths}  requires c^.len == flags^.len;\n{equal}  requires forall in_c(k in 0_u64..c^.len): c^[k] < 2_u64;\n  requires forall one_a(p in 0_u64..a^.len, q in 0_u64..a^.len) when a^[p] == a^[q]: p == q;\n  requires forall one_b(p in 0_u64..b^.len, q in 0_u64..b^.len) when b^[p] == b^[q]: p == q;\n  requires forall cross(p in 0_u64..x^.len, q in 0_u64..y^.len) when x^[p] == y^[q]: p == q;\n}} {{\n  let count = flags^.len;\n  for (\n    k in 0_u64..count,\n    apart(i, j) {{\n{steps}    }}\n  ) {{\n    let one = a^[k];\n    let two = b^[k];\n    let m = c^[k];\n    let n = 0_u64;\n    if one < out^.len {{\n      if two < out^.len {{\n        let q = &out^[one];\n        if flags^[k] {{\n          set q = &out^[two];\n        }}\n{body}      }}\n    }}\n  }}\n  return unit;\n}}\n"
    )
}

/// [PAR-3] a step that names the two iterations in one order separates the
/// two places one write names in either, and the entries of one call's row:
/// `cross(j, i)` says that the second iteration's `a` is not the first's
/// `b`, whichever iteration takes which.
#[test]
fn a_certificate_whose_steps_name_one_order_holds_through_a_two_way_reference() {
    for body in [
        "        set q^[m] = k;\n",
        "        if m != n {\n          put(cells: q, m: m, n: n);\n        }\n",
    ] {
        let (apart, shown) = certified(
            &either("      use one_a(i, j);\n      use cross(j, i);\n", body),
            "scatter_either",
        );
        assert_eq!(apart, Some(Apart::Holds), "{body}: {shown}");
        let (apart, shown) = certified(&either("      use one_a(i, j);\n", body), "scatter_either");
        assert!(
            matches!(apart, Some(Apart::Rejects { .. })),
            "{body} without `cross`: {apart:?}: {shown}"
        );
    }
}

/// [PAR-4] a reference whose arms name one element names one cell, which a
/// loop accumulates, and one whose arms name two elements names none.
#[test]
fn a_loop_accumulates_through_a_reference_whose_arms_name_one_element() {
    for (other, expected) in [("at", "granted"), ("next", "Open")] {
        let items = format!(
            "fn total(flags: &[Bool], at: u64, next: u64) -> result: u64 reads(flags) {{\n  let sums = box_array_filled::<u64>(count: 4_u64, value: 0_u64);\n  if at < 4_u64 {{\n    if next < 4_u64 {{\n      for (i in 0_u64..flags^.len) {{\n        let q = &sums.inner[at];\n        if flags^[i] {{\n          set q = &sums.inner[{other}];\n        }}\n        set q^ = q^ +wrap 1_u64;\n      }}\n    }}\n  }}\n  return sums.inner[0_u64];\n}}\n"
        );
        let functions = concrete(&items);
        let counted = only_loop(&functions, "total");
        let shown = report(&functions, "total");
        let (granted, cells) = (kind(&counted.verdict) == "granted", counted.cells.len());
        assert_eq!(
            (granted, cells),
            (expected == "granted", usize::from(expected == "granted")),
            "{other}: {shown}"
        );
    }
}

/// Two writes through one reference that takes one of two elements at each of
/// `levels` levels, each level by subscripts of its own.
fn elements(levels: usize) -> String {
    let ty = (0..=levels).fold("u64".to_owned(), |inner, _| format!("Array<{inner}, 2>"));
    let subscripts = |each: &dyn Fn(usize) -> String| (0..=levels).map(each).collect::<String>();
    let parameters = subscripts(&|level| format!(", x{level}: u64, y{level}: u64"));
    let bounds = subscripts(&|level| {
        format!("  requires x{level} < 2_u64;\n  requires y{level} < 2_u64;\n")
    });
    let steps = (1..=levels)
        .rev()
        .map(|level| {
            let below = level - 1;
            format!("  let q{below} = &q{level}^[x{level}];\n  if n > {level}_u64 {{\n    set q{below} = &q{level}^[y{level}];\n  }}\n")
        })
        .collect::<String>();
    format!(
        "fn elements(root: &{ty}, n: u64{parameters}) -> result: unit writes(root) contract {{\n{bounds}}} {{\n  let q{levels} = root;\n{steps}  set q0^[x0] = 5_u64;\n  set q0^[y0] = 6_u64;\n  return unit;\n}}\n"
    )
}

/// [PAR-1] two statements through one descent of two-way choices are judged
/// with work that grows with the levels: the pairs of places compared and the
/// problems posed. Going further than 8 levels waits for the structural
/// checker, which compares every pair of paths at a join.
#[test]
fn two_statements_through_a_descent_grow_with_its_levels() {
    let mut before = None;
    for levels in [4, 6, 8] {
        let counting = Counting::start();
        let functions = concrete(&elements(levels));
        let work = (
            counting.of(Tally::PlacePair),
            counting.of(Tally::PlaceProblem),
        );
        let (record, permissions) = function(&functions, "elements");
        let pair = permissions
            .pairs
            .iter()
            .find(|pair| record.spell(&pair.first).contains("set q0^[x0]"))
            .unwrap_or_else(|| {
                panic!(
                    "the two writes are a pair: {}",
                    report(&functions, "elements")
                )
            });
        assert_eq!(
            kind(&pair.verdict),
            "Open",
            "{}",
            report(&functions, "elements")
        );
        eprintln!("{levels} levels, pairs and problems: {work:?}");
        assert!(work.0 > 0 && work.1 > 0, "{levels} levels: {work:?}");
        if let Some((pairs, problems)) = before {
            assert!(
                2 * work.0 <= 5 * pairs && 2 * work.1 <= 5 * problems,
                "{levels} levels: {work:?} after {before:?} at two levels fewer"
            );
        }
        before = Some(work);
    }
}

/// [PAR-2, PAR-3] the iterations of a loop that descends by two-way choices,
/// each access beside itself in both orders of the iterations, are judged
/// with work that grows with the levels as well.
#[test]
fn two_iterations_through_a_descent_grow_with_its_levels() {
    let mut before = None;
    for levels in [4, 6, 8] {
        let source = elements(levels);
        let (head, body) = source.split_once("} {\n").expect("a body");
        let body = body
            .strip_suffix("  return unit;\n}\n")
            .expect("the return ends the body");
        let body = body.replace("= 5_u64", "= k").replace("= 6_u64", "= k");
        let body = body
            .lines()
            .map(|line| format!("  {line}\n"))
            .collect::<String>();
        let looped =
            format!("{head}}} {{\n  for (k in 0_u64..3_u64) {{\n{body}  }}\n  return unit;\n}}\n");
        let counting = Counting::start();
        let functions = concrete(&looped);
        let work = (
            counting.of(Tally::PlacePair),
            counting.of(Tally::PlaceProblem),
        );
        let shown = report(&functions, "elements");
        assert_ne!(
            kind(&only_loop(&functions, "elements").verdict),
            "granted",
            "{shown}"
        );
        eprintln!("{levels} levels, pairs and problems: {work:?}");
        assert!(work.0 > 0 && work.1 > 0, "{levels} levels: {work:?}");
        if let Some((pairs, problems)) = before {
            assert!(
                2 * work.0 <= 5 * pairs && 2 * work.1 <= 5 * problems,
                "{levels} levels: {work:?} after {before:?} at two levels fewer"
            );
        }
        before = Some(work);
    }
}
