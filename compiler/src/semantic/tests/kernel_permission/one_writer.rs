//! [PAR-1, PAR-2] two accesses at one place that cannot both be made, and
//! the ones beside them that can. The reference is the specification: each
//! member's facts are its own, so equal names in two members are two values.

use super::{concrete, function, grants, kind, report};

/// `probe` with the body `body`.
fn probe(body: &str) -> String {
    format!(
        "fn probe(out: &Array<u64, 4>, k: u64) -> result: unit writes(out) {{\n{body}\n  return unit;\n}}\n"
    )
}

/// [PAR-1, PAR-2] Each iteration's facts are about its own values. Two
/// iterations take an inner binder, an inner loop's exit or a branch each for
/// itself, so facts that no one iteration has together contradict nothing.
#[test]
fn facts_of_two_iterations_do_not_contradict_through_one_name() {
    let cases: [(&str, &str, &[bool]); 6] = [
        (
            "iteration 1 writes and iteration 2 reads",
            "  for (i in 0_u64..4_u64) {
    if i == 1_u64 {
      set out^[0_u64] = i;
    }
    if i == 2_u64 {
      let seen = out^[0_u64];
    }
  }",
            &[false],
        ),
        (
            "iteration 1 writes and reads",
            "  for (i in 0_u64..4_u64) {
    if i == 1_u64 {
      set out^[0_u64] = i;
      let seen = out^[0_u64];
    }
  }",
            &[true],
        ),
        (
            "every i writes once, at j == i",
            "  for (i in 0_u64..4_u64) {
    for (j in 0_u64..4_u64) {
      if j == i {
        set out^[0_u64] = j;
      }
    }
  }",
            &[false, true],
        ),
        (
            "a read inside the inner loop and a write past its exit",
            "  for (i in 0_u64..4_u64) {
    for (j in 0_u64..4_u64) {
      let seen = out^[0_u64];
    }
    if i == 1_u64 {
      set out^[0_u64] = i;
    }
  }",
            &[false, true],
        ),
        (
            "a cell read before the write it guards",
            "  for (i in 0_u64..4_u64) {
    let seen = out^[1_u64];
    if seen == 0_u64 {
      set out^[1_u64] = 1_u64 +wrap i;
    }
  }",
            &[false],
        ),
        (
            "opposite branches on one value of no iteration",
            "  for (i in 0_u64..4_u64) {
    if k < 2_u64 {
      let seen = out^[0_u64];
    } else if i == 1_u64 {
      set out^[0_u64] = i;
    }
  }",
            &[true],
        ),
    ];
    let mut wrong = Vec::new();
    for (name, body, expected) in cases {
        let functions = concrete(&probe(body));
        let (_, permissions) = function(&functions, "probe");
        let granted = permissions
            .loops
            .iter()
            .map(|item| kind(&item.verdict) == "granted")
            .collect::<Vec<_>>();
        if granted != expected {
            wrong.push(format!(
                "{name}: {granted:?}, not {expected:?}\n{body}\n{}",
                report(&functions, "probe")
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [PAR-1] A statement after a loop does not take the loop's exit condition
/// as its own, and a condition on a variable the first statement sets is on
/// the value each statement reads. All four pairs write one place in order.
#[test]
fn a_statement_does_not_contradict_what_the_one_before_it_left() {
    let cases = [
        (
            "  for (i in 0_u64..4_u64) {
    set out^[0_u64] = i;
  }
  set out^[0_u64] = 9_u64;",
            "for (i",
            "= 9_u64",
        ),
        (
            "  let c = 0_u64;
  loop {
    if c >= 4_u64 {
      break;
    }
    set out^[0_u64] = c;
    set c = c +wrap 1_u64;
  }
  set out^[0_u64] = 9_u64;",
            "loop {",
            "= 9_u64",
        ),
        (
            "  let c = k;
  if c < 2_u64 {
    set out^[0_u64] = 1_u64;
    set c = out^[1_u64];
  }
  if c >= 2_u64 {
    set out^[0_u64] = 2_u64;
  }",
            "if c <",
            "if c >=",
        ),
        (
            "  if k < 2_u64 {
    set out^[0_u64] = 1_u64;
  }
  for (i in 0_u64..4_u64) {
    if i >= 2_u64 {
      set out^[0_u64] = i;
    }
  }",
            "if k <",
            "for (i",
        ),
    ];
    let mut wrong = Vec::new();
    for (body, first, second) in cases {
        let functions = concrete(&probe(body));
        if grants(&functions, "probe", first, second) {
            wrong.push(format!("{body}\n{}", report(&functions, "probe")));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
