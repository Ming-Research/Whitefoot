//! [PAR-1] permissions of statements one inside another, and what a member owes where only the
//! statement before proves it. The verdicts expected are those the specification's [PAR-1] gives:
//! permissions of members inside one another are taken together only where each obligation and each
//! separation is derived with no fact of a member before any of the members it lies in.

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
    let writes = |place: &str| {
        body.contains(&format!("set {place}^"))
            .then(|| format!("writes({place})"))
    };
    let row = ["cells", "d"]
        .into_iter()
        .filter_map(writes)
        .collect::<Vec<_>>()
        .join(", ");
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
            record.spell(&pair.first).starts_with(&format!("`{first}"))
                && record
                    .spell(&pair.second)
                    .starts_with(&format!("`{second}"))
        })
        .unwrap_or_else(|| {
            panic!(
                "`{first}` and `{second}` are a pair: {}",
                report(functions, "alone")
            )
        });
    kind(&pair.verdict)
}

fn granted<const N: usize>(source: &str, pairs: [(&str, &str); N]) -> ([bool; N], String) {
    let functions = concrete(source);
    (
        pairs.map(|statements| pair(&functions, statements) == "granted"),
        report(&functions, "alone"),
    )
}

/// The statement that reads `cells` at `at` and conflicts with one that writes
/// `d`: by itself, and with a pair inside it.
fn readers(at: &str) -> [(&'static str, String); 2] {
    [
        ("set d^ = cells", format!("    set d^ = cells^[{at}];\n")),
        (
            "if h",
            format!(
                "    if h {{\n      set d^ = 5_u64;\n      set cells^[{at}] = 6_u64;\n    }}\n"
            ),
        ),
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
    assert!(
        wrong.is_empty(),
        "both are granted:\n{}",
        wrong.join("\n\n")
    );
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
        let (both, shown) = granted(
            &alone(&format!("{bounds}  requires x < y;\n"), &body),
            pairs,
        );
        assert_eq!(both, [true, true], "{shown}");
    }
    assert!(
        wrong.is_empty(),
        "both are granted:\n{}",
        wrong.join("\n\n")
    );
}

/// [PAR-1] as above, with a third pair inside the second one: any one of the
/// three calls bounds the subscript, so the innermost pair is not overlapped
/// beside both the others.
#[test]
fn three_pairs_one_inside_another_do_not_all_rest_on_one_another_s_call() {
    let body = "  set cells^[0_u64] = 1_u64;\n  let one = below(value: x);\n  if g {\n    set d^ = 2_u64;\n    let two = below(value: x);\n    if h {\n      set d^ = 3_u64;\n      let three = below(value: x);\n      set d^ = cells^[x];\n    }\n  }\n";
    let pairs = [
        ("let one", "if g"),
        ("let two", "if h"),
        ("let three", "set d^ = cells"),
    ];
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
    let (both, shown) = granted(
        &alone("  requires y < cells^.len;\n  requires 0_u64 < y;\n", body),
        pairs,
    );
    assert_eq!(both, [true, true], "{shown}");
}

/// [PAR-1] the call separates the outer two statements. A write overlapped
/// with the statement just before it still begins after the call, so that pair
/// takes nothing from the outer one; only a run of all three does.
#[test]
fn a_pair_after_the_call_an_outer_pair_rests_on_keeps_its_permission() {
    let body = "  if f {\n    let a = below(value: x);\n    let between = 7_u64;\n    set cells^[x] = 1_u64;\n  }\n  if g {\n    set cells^[y] = 2_u64;\n  }\n";
    let bounds = "  requires x <= 10_u64;\n  requires 10_u64 <= y;\n  requires x < cells^.len;\n  requires y < cells^.len;\n";
    let pairs = [
        ("if f", "if g"),
        ("let a", "let between"),
        ("let between", "set cells"),
    ];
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
    let (found, shown) = granted(
        &alone(&format!("{bounds}  requires 4_u64 <= y;\n"), body),
        pairs,
    );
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
        assert_eq!(
            permissions.runs.iter().map(Vec::len).collect::<Vec<_>>(),
            [expected],
            "{shown}"
        );
    }
}

/// [PAR-1, PAR-4] three additions to one cell accumulate it, and one by
/// another operation does not.
#[test]
fn a_run_holds_the_statements_that_accumulate_one_cell() {
    for (third, expected) in [("d^ +wrap y", 3), ("d^ *wrap y", 2)] {
        let body =
            format!("  set d^ = d^ +wrap 1_u64;\n  set d^ = d^ +wrap x;\n  set d^ = {third};\n");
        let functions = concrete(&alone("", &body));
        let (_, permissions) = function(&functions, "alone");
        let runs = permissions.runs.iter().map(Vec::len).collect::<Vec<_>>();
        assert_eq!(runs, [expected], "{third}: {}", report(&functions, "alone"));
    }
}

/// [PAR-1] a local invariant is erased, so it is no obligation of the member
/// it is in, and its relation is a fact of the member only where the member
/// derives it alone. `below` may never return, so what a member runs may not
/// rest on it.
#[test]
fn a_local_invariant_the_call_before_proves_blocks_only_what_needs_it() {
    let guarded = |then: &str| {
        format!(
            "  let one = below(value: x);\n  if g {{\n    invariant small: x < 10_u64;\n{then}  }}\n"
        )
    };
    let cases = [
        (
            "",
            "  let one = below(value: x);\n  invariant small: x < 10_u64;\n  set d^ = 2_u64;\n"
                .to_owned(),
            "invariant small",
            true,
        ),
        ("", guarded("    set d^ = 2_u64;\n"), "if g", true),
        ("", guarded("    set cells^[x] = 1_u64;\n"), "if g", false),
        (
            "  requires x < 10_u64;\n",
            guarded("    set cells^[x] = 1_u64;\n"),
            "if g",
            true,
        ),
    ];
    for (required, body, second, expected) in cases {
        let functions = concrete(&alone(required, &body));
        let shown = report(&functions, "alone");
        assert_eq!(
            pair(&functions, ("let one", second)) == "granted",
            expected,
            "{shown}"
        );
        if !expected {
            assert!(shown.contains("the bound of a subscript `[x]`"), "{shown}");
        }
    }
}

/// [PAR-1, PAR-3] a separation is no erased proof's: a loop whose certificate
/// needs the invariant that only the call before proves is not overlapped with
/// the call. Without a certificate the loop is no obligation of the statement
/// around it, and at most one of the two is overlapped.
#[test]
fn a_loop_apart_by_a_local_invariant_the_call_before_proves_is_not_overlapped_beside_it() {
    let body = |header: &str| {
        format!(
            "  let one = above(value: y);\n  if g {{\n    invariant large: 4_u64 <= y;\n    for {header} {{\n      set cells^[k] = k;\n      let far = y + k;\n      set cells^[far] = k;\n    }}\n  }}\n"
        )
    };
    let bounds = "  requires y <= 100_u64;\n  requires 200_u64 <= cells^.len;\n";
    let certified = "(\n      k in 0_u64..4_u64,\n      apart(i, j) {\n      }\n    )";
    for (header, outer, inner) in [
        (certified, false, true),
        ("(k in 0_u64..4_u64)", true, false),
    ] {
        let functions = concrete(&alone(bounds, &body(header)));
        let shown = report(&functions, "alone");
        let (_, permissions) = function(&functions, "alone");
        assert_eq!(
            pair(&functions, ("let one", "if g")) == "granted",
            outer,
            "{shown}"
        );
        assert_eq!(
            kind(&permissions.loops[0].verdict) == "granted",
            inner,
            "{shown}"
        );
    }
}

/// Has a requirement of its argument.
const NEED: &str = "fn need(at: u64) -> result: u64 pure contract {
  requires at < 10_u64;
} {
  return at;
}

";

/// [PAR-1] the obligations a member keeps are derived without a local
/// invariant that only the call before proves, however the invariant reaches
/// them: through another invariant, from both arms of a branch, inside a loop
/// or as an inner header invariant's base. Each stands beside the same member
/// with the fact given at entry.
#[test]
fn what_a_member_runs_rests_on_no_local_invariant_the_call_before_proves() {
    let small = "invariant small: x < 10_u64;";
    let write = "set cells^[x] = 1_u64;";
    let cases = [
        (
            "a second invariant",
            format!("    {small}\n    invariant within: x < cells^.len;\n    {write}\n"),
        ),
        (
            "both arms",
            format!(
                "    if h {{\n      {small}\n      set d^ = 1_u64;\n    }} else {{\n      invariant low: x < 10_u64;\n      set d^ = 2_u64;\n    }}\n    {write}\n"
            ),
        ),
        (
            "inside a loop",
            format!("    for (k in 0_u64..4_u64) {{\n      {small}\n      {write}\n    }}\n"),
        ),
        (
            "an inner header invariant",
            format!(
                "    {small}\n    for (\n      k in 0_u64..4_u64,\n      invariant kept: x < 10_u64\n    ) {{\n      set d^ = k;\n    }}\n"
            ),
        ),
        (
            "a call's requirement",
            format!("    {small}\n    let got = need(at: x);\n"),
        ),
        (
            "a range",
            format!("    {small}\n    let part = &cells^[0_u64..x];\n"),
        ),
        (
            "an operation",
            format!("    {small}\n    let far = x + 1_u64;\n"),
        ),
    ];
    let mut wrong = Vec::new();
    for (name, body) in &cases {
        let body =
            format!("  let one = below(value: x);\n  if g {{\n{body}    set d^ = 9_u64;\n  }}\n");
        for (required, expected) in [("", false), ("  requires x < 10_u64;\n", true)] {
            let (found, shown) = granted(
                &format!("{NEED}{}", alone(required, &body)),
                [("let one", "if g")],
            );
            if found != [expected] {
                wrong.push(format!("{name}, {required:?}: {shown}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// [PAR-1] a local invariant runs nothing, so neither the call's result nor a
/// length in its relation is an access of the member that blocks it.
#[test]
fn a_local_invariant_alone_blocks_nothing_whatever_it_reads() {
    let mut wrong = Vec::new();
    for relation in ["one < 10_u64", "one == x", "x < cells^.len"] {
        for body in [
            format!(
                "  let one = below(value: x);\n  if g {{\n    invariant said: {relation};\n    set d^ = 2_u64;\n  }}\n"
            ),
            format!(
                "  let one = below(value: x);\n  if g {{\n    for (k in 0_u64..4_u64) {{\n      invariant said: {relation};\n      set d^ = k;\n    }}\n  }}\n"
            ),
        ] {
            let (found, shown) = granted(&alone("", &body), [("let one", "if g")]);
            if found != [true] {
                wrong.push(format!("{relation}: {shown}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// [PAR-1, PRF-1] a certificate is erased with its invariant: a step only the
/// call before derives blocks nothing by itself.
#[test]
fn a_certificate_step_the_call_before_proves_blocks_nothing() {
    let source = "fn settle(low: u64, high: u64) -> result: u64 pure contract {
  ensures result == low;
  ensures result <= high;
} {
  loop @spin {
    if low <= high {
      return low;
    }
  }
}

fn alone(d: &u64, low: u64, high: u64, scale: u64, g: Bool) -> result: unit writes(d) contract {
  requires low <= 1000_u64;
  requires high <= 1000_u64;
  requires scale <= 1000_u64;
} {
  let bottom = scale * low;
  let top = scale * high;
  let one = settle(low: low, high: high);
  if g {
    invariant ordered: bottom <= top {
      use scale times (low <= high);
    }
    set d^ = 2_u64;
  }
  return unit;
}
";
    let (found, shown) = granted(source, [("let one", "if g")]);
    assert_eq!(found, [true], "{shown}");
}

/// [PAR-1, OWN-7] the relation of a local invariant the call before proves
/// tells no two accesses apart. The call comes after the first member's write,
/// so that member establishes nothing of `y` where it writes.
#[test]
fn a_local_invariant_the_call_before_proves_separates_no_two_statements() {
    let body = "  if f {\n    set cells^[0_u64] = 1_u64;\n    let a = above(value: y);\n  } else {\n    let b = above(value: y);\n  }\n  if g {\n    invariant large: 0_u64 < y;\n    set cells^[y] = 2_u64;\n  }\n";
    for (required, expected) in [
        ("  requires y < cells^.len;\n", false),
        ("  requires y < cells^.len;\n  requires 0_u64 < y;\n", true),
    ] {
        let (found, shown) = granted(&alone(required, body), [("if f", "if g")]);
        assert_eq!(found, [expected], "{shown}");
    }
}

/// [PAR-1] an invariant between two statements keeps no run of three from
/// overlapping, and one the last member needs leaves it out.
#[test]
fn a_run_goes_on_over_a_local_invariant_its_first_member_proves() {
    for (last, required, expected) in [
        ("  set d^ = 2_u64;\n", "", true),
        ("  set cells^[x] = 1_u64;\n", "", false),
        (
            "  set cells^[x] = 1_u64;\n",
            "  requires x < 10_u64;\n",
            true,
        ),
    ] {
        let body = format!("  let one = below(value: x);\n  invariant small: x < 10_u64;\n{last}");
        let functions = concrete(&alone(required, &body));
        let (_, permissions) = function(&functions, "alone");
        let longest = permissions.runs.iter().map(Vec::len).max();
        assert_eq!(
            longest == Some(3),
            expected,
            "{last}{required}: {}",
            report(&functions, "alone")
        );
    }
}
