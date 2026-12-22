//! [REF-1, REF-2, EFF-2, EFF-5] references that joins formed may name twice
//! as many places at each level of a descent. The structural checker judges
//! them on the graph that holds what the places share once, so its work grows
//! with the levels.

use super::with_semantics;
use crate::SemanticOutcome;
use crate::semantic::places::sets::counted::{self, Work};

/// A function that writes both of its references.
const PUT: &str = "fn put(first: &u64, second: &u64) -> result: unit writes(first), writes(second) {\n  set first^ = 1_u64;\n  set second^ = 2_u64;\n  return unit;\n}\n\n";

/// A write through a reference that takes one of two fields at each level.
fn fields(levels: usize) -> String {
    let types = (1..=levels)
        .map(|level| {
            let below = if level == 1 {
                "u64".to_owned()
            } else {
                format!("T{}", level - 1)
            };
            format!("struct T{level} {{\n  a: {below};\n  b: {below};\n}}\n\n")
        })
        .collect::<String>();
    let steps = (0..levels)
        .rev()
        .map(|level| {
            let above = level + 1;
            format!("  let q{level} = &q{above}^.a;\n  if n > {level}_u64 {{\n    set q{level} = &q{above}^.b;\n  }}\n")
        })
        .collect::<String>();
    format!("{types}fn descents(root: &T{levels}, n: u64) -> result: unit writes(root) {{\n  let q{levels} = root;\n{steps}  set q0^ = 5_u64;\n  return unit;\n}}\n")
}

fn nested(levels: usize) -> String {
    (0..levels).fold("u64".to_owned(), |inner, _| format!("Array<{inner}, 2>"))
}

/// `body` below references `p0` and, for `two`, `q0`, which take one of two
/// elements at each level below the elements `lo` and `hi` of `root`.
fn elements(levels: usize, two: bool, callee: &str, body: &str) -> String {
    let each = |text: &dyn Fn(usize) -> String| (0..levels).map(text).collect::<String>();
    let parameters = each(&|level| format!(", x{level}: u64, y{level}: u64"));
    let bounds = each(&|level| format!("  requires x{level} < 2_u64;\n  requires y{level} < 2_u64;\n"));
    let descent = |name: &str, top: &str| {
        let steps = (0..levels)
            .rev()
            .map(|level| {
                let above = level + 1;
                format!("  let {name}{level} = &{name}{above}^[x{level}];\n  if n > {level}_u64 {{\n    set {name}{level} = &{name}{above}^[y{level}];\n  }}\n")
            })
            .collect::<String>();
        format!("  let {name}{levels} = &root^[{top}];\n{steps}")
    };
    let second = if two { descent("q", "hi") } else { String::new() };
    let ty = nested(levels + 1);
    let first = descent("p", "lo");
    format!("{callee}fn elements(root: &{ty}, n: u64{parameters}, lo: u64, hi: u64) -> result: unit writes(root) contract {{\n{bounds}  requires lo < hi;\n  requires hi < 2_u64;\n}} {{\n{first}{second}{body}  return unit;\n}}\n")
}

/// A function that writes one row of what `levels` levels hold.
fn reset(levels: usize) -> String {
    format!(
        "fn reset(row: &{}) -> result: unit writes(row) {{\n  set row^{} = 1_u64;\n  return unit;\n}}\n\n",
        nested(levels),
        "[0_u64]".repeat(levels)
    )
}

fn work(source: &str) -> Work {
    counted::take();
    with_semantics(source.as_bytes(), |outcome| {
        assert!(
            matches!(outcome, SemanticOutcome::Complete(_)),
            "{source}\n{outcome:?}"
        );
    });
    counted::take()
}

/// Holds the checker's work on one shape to the levels of its descents: no
/// path is listed for a judgment, and two levels more meet at most two and a
/// half times the pairs of nodes.
fn grows_with_the_levels(name: &str, shape: impl Fn(usize) -> String) {
    let mut before: Option<Work> = None;
    for levels in [4, 6, 8] {
        let work = work(&shape(levels));
        eprintln!("{name}, {levels} levels: {work:?}");
        assert_eq!(work.judged, 0, "{name}, {levels} levels: {work:?}");
        assert!(work.pairs > 0, "{name}, {levels} levels: {work:?}");
        if let Some(before) = before {
            assert!(
                2 * work.pairs <= 5 * before.pairs,
                "{name}, {levels} levels: {work:?} after {before:?} at two levels fewer"
            );
        }
        before = Some(work);
    }
}

#[test]
fn a_write_below_joined_fields_grows_with_its_levels() {
    grows_with_the_levels("fields", fields);
}

#[test]
fn a_write_below_joined_subscripts_grows_with_its_levels() {
    grows_with_the_levels("write", |levels| {
        elements(levels, false, "", "  set p0^ = 5_u64;\n")
    });
}

#[test]
fn a_call_with_two_joined_references_grows_with_their_levels() {
    grows_with_the_levels("call", |levels| {
        elements(levels, true, PUT, "  put(first: p0, second: q0);\n")
    });
}

#[test]
fn a_joined_reference_used_after_a_call_beside_it_grows_with_its_levels() {
    grows_with_the_levels("keep", |levels| {
        elements(
            levels,
            false,
            &reset(levels),
            "  reset(row: &root^[hi]);\n  set p0^ = 5_u64;\n",
        )
    });
}
