//! [REL-2, REL-6, PRF-1] local invariants and the steps of their
//! certificates over a measure below a computed subscript, `b^[i].len` or
//! `b^.len` in the place of `a`'s index, for which the active checker's flow
//! has no value. The new checker is their only judge: an invariant is owed
//! derived, both of its subscripts defined, a step is owed derived before it,
//! and a function anything else would have to speak for stops as an
//! unsupported capability.

use super::contract_subscript_corners::Expected::{self, Accepted, Rejected, Stops};
use super::contract_subscript_corners::assert_verdicts;

const HEAD: &str = "a: &[Slots<u8, 8>], b: &[Slots<u8, 8>], i: u64";
const BOUNDS: &str = "  requires i < b^.len;\n  requires b^[i].len < a^.len;\n";
/// The measure of the element the invariants read.
const READ: &str = "a^[b^[i].len].len";
const SPAN: &str = "struct Span {\n  start: u64;\n  end: u64;\n  invariant ordered(span): span.start <= span.end;\n}\n\n";

/// `probe` over [`HEAD`] with `contract` and `body`, returning 0.
fn probe(contract: &str, body: &str) -> String {
    format!("fn probe({HEAD}) -> r: u64 pure contract {{\n{contract}}} {{\n{body}  return 0_u64;\n}}\n")
}

/// `probe` whose branch has tested the element's length against `most`, with
/// `body` in the branch. The products of `n` are no linear consequence of the
/// requirements, so a certificate scales one [PRF-1].
fn fitted(body: &str) -> String {
    format!(
        "fn probe({HEAD}, p: u64, k: u64, j: u64, n: u64, most: u64) -> at: u64 reads(a), reads(b) contract {{\n{BOUNDS}  requires n <= 1000_u64;\n  requires k <= 1000_u64;\n  requires p < k;\n  requires j < n;\n}} {{\n  let row = b^[i].len;\n  let span = n * k;\n  let base = n * p;\n  let at = base + j;\n  if a^[row].len <= most {{\n{body}    return at;\n  }}\n  return 0_u64;\n}}\n"
    )
}

/// The invariant `fits` of [`fitted`] and its certificate, whose last step is
/// `step`.
fn fits(step: &str) -> String {
    format!(
        "    invariant fits: base + j + {READ} < span + most {{\n      use n times (p < k);\n      use (j < n);\n      use ({step});\n    }}\n"
    )
}

/// `items` with each measure of `b`'s element replaced by the length of `b`.
fn by_the_run(items: &str) -> String {
    items.replace("  requires b^[i].len < a^.len;\n", "  requires b^.len < a^.len;\n").replace("b^[i].len", "b^.len")
}

#[test]
fn a_local_invariant_over_a_nested_subscript_is_derived_or_rejected() {
    let local = |relation: &str| format!("  invariant low: {relation};\n");
    let low = format!("0_u64 <= {READ}");
    let unbounded = BOUNDS.lines().next().map(|line| format!("{line}\n")).unwrap_or_default();
    let long = format!("{READ} <= 3_u64");
    let tested = fits(&format!("{READ} <= most"));
    let again = format!("    invariant again: base + j + {READ} < span + most;\n");
    let step = format!("  invariant low: 0_u64 <= i {{\n    use ({low});\n  }}\n");
    let mut programs: Vec<(&str, String, Expected)> = Vec::new();
    for (name, items, expected) in [
        ("a length's lower bound", probe(BOUNDS, &local(&low)), Accepted),
        ("a length nothing bounds above", probe(BOUNDS, &local(&long)), Rejected("REL-6", "")),
        ("a scaled certificate", fitted(&tested), Accepted),
        ("a step nothing derives", fitted(&fits(&format!("{READ} < most"))), Rejected("PRF-1", "")),
        ("a certificate its target does not need", probe(BOUNDS, &step), Rejected("PRF-1", "")),
        ("a later invariant that rests on the first", fitted(&format!("{tested}{again}")), Accepted),
        ("the later invariant alone", fitted(&again), Rejected("REL-6", "")),
    ] {
        programs.push((name, by_the_run(&items), expected));
        programs.push((name, items, expected));
    }
    programs.push(("an outer subscript with no bound", probe(&unbounded, &local(&low)), Rejected("REL-6", "[b^[i].len]")));
    programs.push((
        "a step's outer subscript with no bound",
        format!(
            "fn probe({HEAD}, p: u64, k: u64, j: u64, n: u64) -> at: u64 pure contract {{\n{unbounded}  requires n <= 1000_u64;\n  requires k <= 1000_u64;\n  requires p < k;\n  requires j < n;\n}} {{\n  let span = n * k;\n  let base = n * p;\n  invariant fits: base + j < span {{\n    use n times (p < k);\n    use (j < n);\n    use ({low});\n  }}\n  return base;\n}}\n"
        ),
        Rejected("PRF-1", "use (0_u64 <= a^[b^[i].len].len);"),
    ));
    assert_verdicts(&programs);
}

/// [PRF-2] a step names a range invariant of the loop around it whose
/// conclusion reads a nested subscript, and gets its instance at the step's
/// own value.
#[test]
fn a_step_names_a_loop_s_range_invariant_over_a_nested_subscript() {
    let every = "  requires i < b^.len;\n  requires n <= 1000_u64;\n  requires k <= 1000_u64;\n  requires p < k;\n  requires j < n;\n  requires forall inside(q in 0_u64..b^.len): b^[q].len < a^.len;\n  requires forall short(q in 0_u64..b^.len): a^[b^[q].len].len <= 3_u64;\n";
    let source = |used: &str, target: &str| {
        format!(
            "fn probe({HEAD}, p: u64, k: u64, j: u64, n: u64) -> r: u64 pure contract {{\n{every}}} {{\n  let span = n * k;\n  let base = n * p;\n  let count = 0_u64;\n  loop @l (\n    invariant forall kept(q in 0_u64..b^.len): a^[b^[q].len].len <= 3_u64\n  ) {{\n    invariant fits: base + j + {READ} < span + {target} {{\n      use n times (p < k);\n      use (j < n);\n      use {used};\n    }}\n    set count = count +wrap 1_u64;\n    if count > 3_u64 {{\n      break @l;\n    }}\n  }}\n  return 0_u64;\n}}\n"
        )
    };
    assert_verdicts(&[
        ("the instance at i", source("kept(i)", "3_u64"), Accepted),
        ("a tighter target", source("kept(i)", "2_u64"), Rejected("REL-6", "")),
    ]);
}

/// A step that names a plain loop invariant alone is no form of the draft's
/// [PRF-1], so where that invariant reads a nested subscript the program
/// stops.
#[test]
fn a_step_that_names_a_plain_loop_invariant_over_a_nested_subscript_stops() {
    let body = format!(
        "  let n = 0_u64;\n  loop @l (\n    invariant low: 0_u64 <= {READ}\n  ) {{\n    set n = n +wrap 1_u64;\n    if n > 4_u64 {{\n      break @l;\n    }}\n    invariant again: 0_u64 <= n {{\n      use low;\n    }}\n  }}\n"
    );
    let named = probe(BOUNDS, &body);
    assert_verdicts(&[("the run's length", by_the_run(&named), Stops), ("its element's", named, Stops)]);
}

/// A parameter whose type has an invariant leaves its function to the active
/// verdict [INV-2], and the active checker judged neither form.
#[test]
fn a_function_kept_on_the_active_verdict_stops_at_a_nested_invariant() {
    let kept = |items: String| format!("{SPAN}{}", items.replace("probe(", "probe(kept: Span, "));
    assert_verdicts(&[
        ("a target", kept(probe(BOUNDS, &format!("  invariant low: 0_u64 <= {READ};\n"))), Stops),
        ("a step", kept(fitted(&fits(&format!("{READ} <= most")))), Stops),
    ]);
    let source = kept(probe(BOUNDS, "  invariant low: 0_u64 <= i;\n")) + super::MAIN;
    let verdict = super::judge(&source, crate::RuleSet::Draft);
    assert!(verdict.is_ok(), "{source}{verdict:?}");
}
