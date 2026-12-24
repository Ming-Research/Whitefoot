//! [PAR-1] permissions of statements one inside another, and what a member
//! owes where only the statement before proves it. The verdicts expected are
//! those the draft's [PAR-1] gives: permissions of members inside one another
//! are taken together only where each obligation and each separation is derived
//! with no fact of a member before any of the members it lies in.

use super::{FunctionRecord, concrete, function, kind, report};

/// Each gives a fact of its argument.
const CALLEES: &str = "fn below(value: u64) -> result: u64 pure contract {
  ensures result == value;
  ensures result < 10_u64;
} {
  loop @spin {
    if value < 10_u64 {
      return value;
    }
  }
}

fn above(value: u64) -> result: u64 pure contract {
  ensures result == value;
  ensures 10_u64 < result;
} {
  loop @spin {
    if 10_u64 < value {
      return value;
    }
  }
}

";

/// The body of `alone` with `required` of the caller.
fn alone(required: &str, body: &str) -> String {
    let writes = |place: &str| body.contains(&format!("set {place}^")).then(|| format!("writes({place})"));
    let row = ["cells", "d"].into_iter().filter_map(writes).collect::<Vec<_>>().join(", ");
    format!(
        "{CALLEES}fn alone(cells: &[u64], d: &u64, x: u64, y: u64, f: Bool, g: Bool, h: Bool) -> result: unit {row} contract {{\n  requires 10_u64 <= cells^.len;\n{required}}} {{\n{body}  return unit;\n}}\n"
    )
}

/// The verdict of the pair of `alone` whose statements begin with `first` and
/// `second`.
fn pair(functions: &[FunctionRecord], (first, second): (&str, &str)) -> String {
    let (record, permissions) = function(functions, "alone");
    let pair = permissions
        .pairs
        .iter()
        .find(|pair| {
            record.spell(&pair.first).starts_with(&format!("`{first}")) && record.spell(&pair.second).starts_with(&format!("`{second}"))
        })
        .unwrap_or_else(|| panic!("`{first}` and `{second}` are a pair: {}", report(functions, "alone")));
    kind(&pair.verdict)
}

fn granted<const N: usize>(source: &str, pairs: [(&str, &str); N]) -> ([bool; N], String) {
    let functions = concrete(source);
    (pairs.map(|statements| pair(&functions, statements) == "granted"), report(&functions, "alone"))
}

/// The statement that reads `cells` at `at` and conflicts with one that writes
/// `d`: by itself, and with a pair inside it.
fn readers(at: &str) -> [(&'static str, String); 2] {
    [
        ("set d^ = cells", format!("    set d^ = cells^[{at}];\n")),
        ("if h", format!("    if h {{\n      set d^ = 5_u64;\n      set cells^[{at}] = 6_u64;\n    }}\n")),
    ]
}

/// [PAR-1] `if g` joins no run with the call before it, for it conflicts with
/// the statement before that, and neither does the last statement in it with
/// the one before. The bound of the subscript there follows from the call
/// outside or from the one inside, so either pair alone may be overlapped and
/// not both.
#[test]
fn a_pair_inside_another_and_that_one_do_not_both_rest_on_the_other_s_call() {
    let mut wrong = Vec::new();
    for (begins, last) in readers("x") {
        let body = format!(
            "  set cells^[0_u64] = 1_u64;\n  let one = below(value: x);\n  if g {{\n    set d^ = 2_u64;\n    let two = below(value: x);\n{last}  }}\n"
        );
        let pairs = [("let one", "if g"), ("let two", begins)];
        let ([outer, inner], shown) = granted(&alone("", &body), pairs);
        if outer && inner {
            wrong.push(shown);
        }
        let (both, shown) = granted(&alone("  requires x < 10_u64;\n", &body), pairs);
        assert_eq!(both, [true, true], "{shown}");
    }
    assert!(wrong.is_empty(), "both are granted:\n{}", wrong.join("\n\n"));
}

/// [PAR-1] as above, where the call inside is all that separates the outer
/// two statements: the last statement in the second may not be overlapped with
/// that call as well.
#[test]
fn a_pair_inside_another_does_not_take_the_other_s_separation() {
    let mut wrong = Vec::new();
    for (begins, last) in readers("y") {
        let body = format!(
            "  set d^ = 9_u64;\n  if f {{\n    set cells^[x] = 1_u64;\n  }}\n  if g {{\n    set d^ = 2_u64;\n    let two = above(value: y);\n{last}  }}\n"
        );
        let bounds = "  requires x <= 10_u64;\n  requires 10_u64 <= y;\n  requires x < cells^.len;\n  requires y < cells^.len;\n";
        let pairs = [("if f", "if g"), ("let two", begins)];
        let ([outer, inner], shown) = granted(&alone(bounds, &body), pairs);
        if outer && inner {
            wrong.push(shown);
        }
        let (both, shown) = granted(&alone(&format!("{bounds}  requires x < y;\n"), &body), pairs);
        assert_eq!(both, [true, true], "{shown}");
    }
    assert!(wrong.is_empty(), "both are granted:\n{}", wrong.join("\n\n"));
}

/// [PAR-1] as above, with a third pair inside the second one: any one of the
/// three calls bounds the subscript, so the innermost pair is not overlapped
/// beside both the others.
#[test]
fn three_pairs_one_inside_another_do_not_all_rest_on_one_another_s_call() {
    let body = "  set cells^[0_u64] = 1_u64;\n  let one = below(value: x);\n  if g {\n    set d^ = 2_u64;\n    let two = below(value: x);\n    if h {\n      set d^ = 3_u64;\n      let three = below(value: x);\n      set d^ = cells^[x];\n    }\n  }\n";
    let pairs = [("let one", "if g"), ("let two", "if h"), ("let three", "set d^ = cells")];
    for (required, expected) in [("", false), ("  requires x < 10_u64;\n", true)] {
        let (found, shown) = granted(&alone(required, body), pairs);
        assert_eq!(found, [true, true, expected], "{shown}");
    }
}

/// [PAR-1] as above, where a loop that is not overlapped is between the two
/// pairs.
#[test]
fn a_pair_in_a_loop_inside_another_pair_does_not_rest_on_the_other_s_call() {
    let body = "  set cells^[0_u64] = 1_u64;\n  let one = below(value: x);\n  if g {\n    for (k in 0_u64..4_u64) {\n      set d^ = 2_u64;\n      let two = below(value: x);\n      set d^ = cells^[x];\n    }\n  }\n";
    let pairs = [("let one", "if g"), ("let two", "set d^ = cells")];
    for (required, expected) in [("", false), ("  requires x < 10_u64;\n", true)] {
        let source = alone(required, body);
        let (found, shown) = granted(&source, pairs);
        assert_eq!(found, [true, expected], "{shown}");
        let functions = concrete(&source);
        let (_, permissions) = function(&functions, "alone");
        assert_ne!(kind(&permissions.loops[0].verdict), "granted", "{shown}");
    }
}

/// [PAR-1, PAR-2] as above, where the loop between the two pairs is overlapped
/// too, so the pair in it is judged before the one around the loop.
#[test]
fn a_pair_in_an_overlapped_loop_inside_another_pair_does_not_rest_on_the_other_s_call() {
    let body = "  set cells^[0_u64] = 1_u64;\n  let one = below(value: x);\n  if g {\n    for (k in 0_u64..4_u64) {\n      let last = k;\n      set last = 2_u64;\n      let two = below(value: x);\n      set last = cells^[x];\n    }\n  }\n";
    let pairs = [("let one", "if g"), ("let two", "set last = cells")];
    for (required, expected) in [("", false), ("  requires x < 10_u64;\n", true)] {
        let source = alone(required, body);
        let ([outer, inner], shown) = granted(&source, pairs);
        assert_eq!(outer && inner, expected, "{shown}");
        let functions = concrete(&source);
        let (_, permissions) = function(&functions, "alone");
        assert_eq!(kind(&permissions.loops[0].verdict), "granted", "{shown}");
    }
}

/// [PAR-1] the call outside is all that separates two statements inside the
/// one after it.
#[test]
fn a_run_inside_a_pair_does_not_rest_on_the_call_before_it() {
    let body = "  set cells^[1_u64] = 3_u64;\n  let one = above(value: y);\n  if g {\n    set cells^[0_u64] = 1_u64;\n    set cells^[y] = 2_u64;\n  }\n";
    let pairs = [("let one", "if g"), ("set cells^[0", "set cells^[y")];
    let ([outer, inner], shown) = granted(&alone("  requires y < cells^.len;\n", body), pairs);
    assert!(!(outer && inner), "{shown}");
    let (both, shown) = granted(&alone("  requires y < cells^.len;\n  requires 0_u64 < y;\n", body), pairs);
    assert_eq!(both, [true, true], "{shown}");
}

/// [PAR-1] the call separates the outer two statements. A write overlapped
/// with the statement just before it still begins after the call, so that pair
/// takes nothing from the outer one; only a run of all three does.
#[test]
fn a_pair_after_the_call_an_outer_pair_rests_on_keeps_its_permission() {
    let body = "  if f {\n    let a = below(value: x);\n    let between = 7_u64;\n    set cells^[x] = 1_u64;\n  }\n  if g {\n    set cells^[y] = 2_u64;\n  }\n";
    let bounds = "  requires x <= 10_u64;\n  requires 10_u64 <= y;\n  requires x < cells^.len;\n  requires y < cells^.len;\n";
    let pairs = [("if f", "if g"), ("let a", "let between"), ("let between", "set cells")];
    let (found, shown) = granted(&alone(bounds, body), pairs);
    assert_eq!(found, [true, true, true], "{shown}");
}

/// [PAR-1, PAR-3] the separation certificate of a loop is what the loop owes,
/// so a loop whose certificate needs the call before is not overlapped with
/// it.
#[test]
fn a_loop_whose_certificate_the_call_before_proves_is_not_overlapped() {
    let body = "  let one = above(value: y);\n  for (\n    k in 0_u64..4_u64,\n    apart(i, j) {\n    }\n  ) {\n    set cells^[k] = k;\n    let far = y + k;\n    set cells^[far] = k;\n  }\n";
    let bounds = "  requires y <= 100_u64;\n  requires 200_u64 <= cells^.len;\n";
    let pairs = [("let one", "for (")];
    let (found, shown) = granted(&alone(bounds, body), pairs);
    assert_eq!(found, [false], "{shown}");
    let (found, shown) = granted(&alone(&format!("{bounds}  requires 4_u64 <= y;\n"), body), pairs);
    assert_eq!(found, [true], "{shown}");
}

/// [PAR-1] a run holds no statement whose bound the run's first member proves,
/// though each pair of neighbours may be overlapped.
#[test]
fn a_run_holds_no_statement_that_needs_a_fact_of_its_first() {
    let body = "  let one = below(value: x);\n  set d^ = 2_u64;\n  set cells^[x] = 1_u64;\n";
    for (required, expected) in [("", 2), ("  requires x < 10_u64;\n", 3)] {
        let source = alone(required, body);
        let (found, shown) = granted(&source, [("let one", "set d^"), ("set d^", "set cells")]);
        assert_eq!(found, [true, true], "{shown}");
        let functions = concrete(&source);
        let (_, permissions) = function(&functions, "alone");
        assert_eq!(permissions.runs.iter().map(Vec::len).collect::<Vec<_>>(), [expected], "{shown}");
    }
}

/// [PAR-1, PAR-4] three additions to one cell accumulate it, and one by
/// another operation does not.
#[test]
fn a_run_holds_the_statements_that_accumulate_one_cell() {
    for (third, expected) in [("d^ +wrap y", 3), ("d^ *wrap y", 2)] {
        let body = format!("  set d^ = d^ +wrap 1_u64;\n  set d^ = d^ +wrap x;\n  set d^ = {third};\n");
        let functions = concrete(&alone("", &body));
        let (_, permissions) = function(&functions, "alone");
        let runs = permissions.runs.iter().map(Vec::len).collect::<Vec<_>>();
        assert_eq!(runs, [expected], "{third}: {}", report(&functions, "alone"));
    }
}

/// TRIAL (#1972): what a local invariant that needs the call before gives and
/// does not give.
#[test]
fn trial_local_invariant_controls() {
    let bounds = "  requires y <= 100_u64;\n  requires 200_u64 <= cells^.len;\n";
    let cases = [
        ("invariant only", "", "  let one = below(value: x);\n  invariant small: x < 10_u64;\n  set d^ = 2_u64;\n", ("let one", "invariant small")),
        ("invariant in a branch", "", "  let one = below(value: x);\n  if g {\n    invariant small: x < 10_u64;\n    set d^ = 2_u64;\n  }\n", ("let one", "if g")),
        ("subscript by the invariant", "", "  let one = below(value: x);\n  if g {\n    invariant small: x < 10_u64;\n    set cells^[x] = 1_u64;\n  }\n", ("let one", "if g")),
        ("subscript derived alone", "  requires x < 10_u64;\n", "  let one = below(value: x);\n  if g {\n    invariant small: x < 10_u64;\n    set cells^[x] = 1_u64;\n  }\n", ("let one", "if g")),
        ("certificate by the invariant", bounds, "  let one = above(value: y);\n  if g {\n    invariant large: 4_u64 <= y;\n    for (\n      k in 0_u64..4_u64,\n      apart(i, j) {\n      }\n    ) {\n      set cells^[k] = k;\n      let far = y + k;\n      set cells^[far] = k;\n    }\n  }\n", ("let one", "if g")),
        ("inner loop by the invariant", bounds, "  let one = above(value: y);\n  if g {\n    invariant large: 4_u64 <= y;\n    for (k in 0_u64..4_u64) {\n      set cells^[k] = k;\n      let far = y + k;\n      set cells^[far] = k;\n    }\n  }\n", ("let one", "if g")),
    ];
    for (name, required, body, statements) in cases {
        let functions = concrete(&alone(required, body));
        let (_, permissions) = function(&functions, "alone");
        let loops = permissions.loops.iter().map(|counted| kind(&counted.verdict)).collect::<Vec<_>>();
        eprintln!("TRIAL {name}: {} loops {loops:?}\n{}", pair(&functions, statements), report(&functions, "alone"));
    }
}
