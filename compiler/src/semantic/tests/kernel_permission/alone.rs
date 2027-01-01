//! [PAR-1, PAR-2] each member's accesses and obligations are judged with what
//! the member establishes itself: a branch condition of its own is a fact of
//! an access, and what a statement, an iteration or a permission around it
//! before gives is none.

use super::super::apart_alone::{CONSTRUCTED_AFTER, NESTED_PAIR};
use super::{
    FunctionRecord, MAIN, Permissions, Recording, Verdict, case_source, concrete, concrete_of,
    function, judged, kind, only_loop, report, with_semantics,
};
use crate::semantic::kernel::derive::theory;
use crate::semantic::kernel::permission::alone::counted;
use crate::{NodePath, SemanticOutcome};

/// `settled` gives a small value, `large` one that is not.
const SETTLED: &str = "fn settled(value: u64) -> result: u64 pure contract {
  ensures result == value;
  ensures result < 4_u64;
} {
  loop @spin {
    if value < 4_u64 {
      return value;
    }
  }
}

fn large(value: u64) -> result: u64 pure contract {
  ensures result == value;
  ensures 4_u64 <= result;
} {
  loop @spin {
    if 4_u64 <= value {
      return value;
    }
  }
}

";

/// The bound of the join inside the second statement comes from the first.
const BOUND: &str = "fn alone(value: u64, flag: Bool, other: Bool, cells: &[u64]) -> result: u64 writes(cells) contract {
  requires cells^.len == 4_u64;
} {
  let one = settled(value: value);
  if flag {
    let at = 0_u64;
    if other {
      set at = value;
    }
    set cells^[at] = 1_u64;
  }
  return one;
}
";

/// The bound of the join before both statements proves the second's write.
const BOUND_BEFORE: &str =
    "fn alone(value: u64, flag: Bool, cells: &[u64]) -> result: u64 writes(cells) contract {
  requires cells^.len == 4_u64;
} {
  let at = 0_u64;
  if flag {
    set at = 3_u64;
  }
  let one = settled(value: value);
  set cells^[at] = 1_u64;
  return one;
}
";

/// The join inside the second statement leaves an arm out by the first's.
const LEFT_OUT: &str = "fn alone(value: u64, flag: Bool, other: Bool, cells: &[u64]) -> result: u64 writes(cells) contract {
  requires cells^.len == 4_u64;
} {
  let one = settled(value: value);
  if flag {
    let at = 0_u64;
    if other {
      let two = large(value: value);
      set at = two;
    }
    set cells^[at] = 1_u64;
  }
  return one;
}
";

const NEEDS: &str = "fn needs(value: u64) -> result: u64 pure contract {
  requires value < 4_u64;
} {
  return value;
}

";

/// The second statement's call requires what the first ensures.
const CALLED: &str = "fn alone(value: u64) -> result: u64 pure {
  let one = settled(value: value);
  let two = needs(value: value);
  return one +wrap two;
}
";

/// The first statement's postcondition places the second's write past its own.
const SEPARATED: &str = "fn keep(part: &[u64], at: u64) -> result: u64 writes(part) contract {
  requires 0_u64 < part^.len;
  ensures result == at;
  ensures 1_u64 <= result;
} {
  loop @spin {
    if 1_u64 <= at {
      set part^[0_u64] = 1_u64;
      return at;
    }
  }
}

fn alone(cells: &[u64], at: u64) -> result: u64 writes(cells) contract {
  requires at < cells^.len;
} {
  let one = keep(part: &cells^[0_u64..1_u64], at: at);
  set cells^[at] = 2_u64;
  return one;
}
";

/// The branch conditions of the two statements separate their writes.
const GUARDS: &str =
    "fn alone(cells: &[u64], x: u64, y: u64) -> result: unit writes(cells) contract {
  requires x < cells^.len;
  requires y < cells^.len;
} {
  if x < 4_u64 {
    set cells^[x] = 1_u64;
  }
  if 4_u64 <= y {
    set cells^[y] = 2_u64;
  }
  return unit;
}
";

/// The loop writes the element its branch condition says is its own.
const GUARDED_LOOP: &str = "fn alone(count: u64, order: &[u64], out: &[u64]) -> result: unit reads(order), writes(out) contract {
  requires count <= order^.len;
  requires count <= out^.len;
} {
  for (k in 0_u64..count) {
    let at = order^[k];
    if at == k {
      set out^[at] = k;
    }
  }
  return unit;
}
";

/// Either call separates the outer pair, and without both nothing does.
const BELOW_ABOVE: &str = "fn below(value: u64) -> result: u64 pure contract {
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

fn alone(cells: &[u64], x: u64, y: u64, f: Bool, g: Bool) -> result: unit writes(cells) contract {
  requires x <= 10_u64;
  requires 10_u64 <= y;
  requires x < cells^.len;
  requires y < cells^.len;
} {
  if f {
    let a = below(value: x);
    set cells^[x] = 1_u64;
  }
  if g {
    let b = above(value: y);
    set cells^[y] = 2_u64;
  }
  return unit;
}
";

fn replaced(source: &str, from: &str, to: &str) -> String {
    let changed = source.replace(from, to);
    assert_ne!(changed, source, "{from} is written in the program");
    changed
}

/// The verdict of the pair of `name` whose statements begin with `first` and
/// `second`.
fn pair(functions: &[FunctionRecord], name: &str, (first, second): (&str, &str)) -> String {
    let (record, permissions) = function(functions, name);
    let begins = |node: &NodePath, text: &str| record.spell(node).starts_with(&format!("`{text}"));
    let pair = permissions
        .pairs
        .iter()
        .find(|pair| begins(&pair.first, first) && begins(&pair.second, second))
        .unwrap_or_else(|| {
            panic!(
                "`{first}` and `{second}` are a pair: {}",
                report(functions, name)
            )
        });
    kind(&pair.verdict)
}

/// The pair of `alone` in `source` is granted where `expected`.
fn assert_pair(source: &str, statements: (&str, &str), expected: bool) {
    let functions = concrete(source);
    let verdict = pair(&functions, "alone", statements);
    assert_eq!(
        verdict == "granted",
        expected,
        "{verdict}: {}",
        report(&functions, "alone")
    );
}

/// Whether `run` holds a statement that begins with each of `calls`.
fn calls_in(record: &FunctionRecord, run: &[NodePath], calls: (&str, &str)) -> bool {
    [calls.0, calls.1].iter().all(|call| {
        run.iter()
            .any(|node| record.spell(node).starts_with(&format!("`{call}")))
    })
}

/// How many statements each run of `name` has.
fn runs(functions: &[FunctionRecord], name: &str) -> Vec<usize> {
    let (_, permissions) = function(functions, name);
    permissions.runs.iter().map(Vec::len).collect()
}

/// [PAR-1] the call before is what proves the construction's invariant.
#[test]
fn a_construction_the_call_before_proves_is_not_overlapped() {
    let statements = ("let one", "let zeroes");
    let functions = concrete(CONSTRUCTED_AFTER);
    let verdict = pair(&functions, "built", statements);
    assert!(
        verdict.contains("Obligation"),
        "{verdict}: {}",
        report(&functions, "built")
    );
    let required = replaced(
        CONSTRUCTED_AFTER,
        "fn built(value: u64) -> result: u64 pure {",
        "fn built(value: u64) -> result: u64 pure contract {\n  requires value == 0_u64;\n} {",
    );
    let functions = concrete(&required);
    assert_eq!(
        pair(&functions, "built", statements),
        "granted",
        "{}",
        report(&functions, "built")
    );
}

/// [PAR-1] what a join inside the second statement computes from the first's
/// facts, a bound or an arm left out, is no fact of the second either.
#[test]
fn a_subscript_a_join_bounds_by_the_statement_before_is_not_overlapped() {
    let statements = ("let one", "if flag");
    for source in [BOUND, LEFT_OUT] {
        let source = format!("{SETTLED}{source}");
        assert_pair(&source, statements, false);
        let required = replaced(
            &source,
            "  requires cells^.len == 4_u64;\n",
            "  requires cells^.len == 4_u64;\n  requires value < 4_u64;\n",
        );
        assert_pair(&required, statements, true);
    }
}

/// `alone` calls `settled` and then writes `part^[0_u64..a]` in an arm of a
/// match, and also requires `required`.
fn sliced_in_an_arm(required: &str) -> String {
    format!(
        "{SETTLED}fn stamp(part: &[u64], value: u64) -> result: unit writes(part) {{
  let n = part^.len;
  for (i in 0_u64..n) {{
    set part^[i] = value;
  }}
  return unit;
}}

fn sort_n(n: u64) -> result: Result<u64, u64> pure {{
  return Ok<u64, u64>(value: n);
}}

fn alone(a: u64, b: u64, end: u64, part: &[u64]) -> result: u64 writes(part) contract {{
  requires end <= part^.len;
  requires b <= end;
{required}}} {{
  let first = settled(value: a);
  match sort_n(n: a) {{
    Ok(value: good) => {{
      stamp(part: &part^[0_u64..a], value: 1_u64);
      stamp(part: &part^[b..end], value: 2_u64);
    }}
    Err(error: bad) => {{
      let none = bad;
    }}
  }}
  return first;
}}
"
    )
}

/// [PAR-1] a slice inside the second statement is within its bounds by the
/// function's requirements, also where the call before gives another proof,
/// `a < 4 <= b <= end`. Where that is the only proof, it is not overlapped.
#[test]
fn a_slice_is_within_its_bounds_by_the_requirements_and_not_by_the_call_before() {
    for (required, expected) in [
        ("  requires a <= end;\n", true),
        ("  requires a <= end;\n  requires 4_u64 <= b;\n", true),
        ("  requires 4_u64 <= b;\n", false),
    ] {
        assert_pair(
            &sliced_in_an_arm(required),
            ("let first", "match sort_n"),
            expected,
        );
    }
}

/// [PAR-1] a requirement of a call in the second statement.
#[test]
fn a_requirement_the_statement_before_proves_is_not_overlapped() {
    let source = format!("{SETTLED}{NEEDS}{CALLED}");
    assert_pair(&source, ("let one", "let two"), false);
    let required = replaced(
        &source,
        "fn alone(value: u64) -> result: u64 pure {",
        "fn alone(value: u64) -> result: u64 pure contract {\n  requires value < 4_u64;\n} {",
    );
    assert_pair(&required, ("let one", "let two"), true);
}

/// [PAR-1] what the first statement gives separates it from nothing.
#[test]
fn a_separation_the_first_statement_gives_is_none() {
    assert_pair(SEPARATED, ("let one", "set cells"), false);
    let control = replaced(
        SEPARATED,
        "  requires at < cells^.len;\n",
        "  requires at < cells^.len;\n  requires 1_u64 <= at;\n",
    );
    assert_pair(&control, ("let one", "set cells"), true);
}

/// [PAR-1] each statement's own branch condition is a fact of its access.
#[test]
fn two_statements_are_apart_by_their_own_branch_conditions() {
    assert_pair(GUARDS, ("if x", "if 4_u64"), true);
    let meeting = replaced(GUARDS, "if x < 4_u64", "if x < 5_u64");
    assert_pair(&meeting, ("if x", "if 4_u64"), false);
}

/// [PAR-2] an iteration's own branch condition separates it in a loop with no
/// certificate, and the loop's own invariant does not.
#[test]
fn a_loop_is_judged_by_its_own_branch_conditions_and_not_by_its_invariants() {
    let granted = |source: &str| {
        let functions = concrete(source);
        let (_, permissions) = function(&functions, "alone");
        (
            kind(&permissions.loops[0].verdict) == "granted",
            report(&functions, "alone"),
        )
    };
    let (own, shown) = granted(GUARDED_LOOP);
    assert!(own, "{shown}");
    let (unguarded, shown) = granted(&replaced(
        GUARDED_LOOP,
        "if at == k {",
        "if at < out^.len {",
    ));
    assert!(!unguarded, "{shown}");
    let invariant = "fn alone(count: u64, order: &[u64], out: &[u64]) -> result: unit reads(order), writes(out) contract {
  requires count <= order^.len;
  requires count <= out^.len;
} {
  for (
    k in 0_u64..count,
    invariant forall own(x in 0_u64..k): order^[x] == x
  ) {
    if 0_u64 < k {
      let before = k - 1_u64;
      let at = order^[before];
      if at < out^.len {
        set out^[at] = k;
      }
    }
    let here = order^[k];
    if here != k {
      loop @spin {
        let idle = 0_u64;
      }
    }
  }
  return unit;
}
";
    let (by_invariant, shown) = granted(invariant);
    assert!(!by_invariant, "{shown}");
    let required = replaced(
        invariant,
        "(\n    k in 0_u64..count,\n    invariant forall own(x in 0_u64..k): order^[x] == x\n  )",
        "(k in 0_u64..count)",
    );
    let required = replaced(
        &required,
        "  requires count <= out^.len;\n",
        "  requires count <= out^.len;\n  requires forall own(x in 0_u64..count): order^[x] == x;\n",
    );
    let (by_requirement, shown) = granted(&required);
    assert!(by_requirement, "{shown}");
}

/// [PAR-1] the loop's invariant is all that separates the two calls in it, so
/// the loop is granted and the calls are not.
#[test]
fn a_pair_a_loop_invariant_separates_is_not_overlapped_with_the_loop() {
    let functions = concrete(NESTED_PAIR);
    let calls = (
        "stamp(part: &own.inner[0_u64..a]",
        "stamp(part: &own.inner[b..16_u64]",
    );
    let (_, permissions) = function(&functions, "nested");
    assert_eq!(
        kind(&permissions.loops[0].verdict),
        "granted",
        "{}",
        report(&functions, "nested")
    );
    assert_ne!(
        pair(&functions, "nested", calls),
        "granted",
        "{}",
        report(&functions, "nested")
    );
    let together = |permissions: &Permissions, record: &FunctionRecord| {
        permissions
            .runs
            .iter()
            .any(|run| calls_in(record, run, calls))
    };
    let (record, _) = function(&functions, "nested");
    assert!(!together(permissions, record), "{permissions:?}");
    let functions = concrete(&replaced(
        NESTED_PAIR,
        "  requires a <= b + 1_u64;\n",
        "  requires a <= b + 1_u64;\n  requires a <= b;\n",
    ));
    let (record, permissions) = function(&functions, "nested");
    assert_eq!(
        kind(&permissions.loops[0].verdict),
        "granted",
        "{}",
        report(&functions, "nested")
    );
    assert_eq!(
        pair(&functions, "nested", calls),
        "granted",
        "{}",
        report(&functions, "nested")
    );
    assert!(together(permissions, record), "{permissions:?}");
}

/// [PAR-1] an outer pair stays permitted with one of two inner pairs, since
/// either call before a write separates the two writes, and not with both.
#[test]
fn inner_pairs_that_together_take_the_outer_separation_are_not_all_granted() {
    let verdicts = |source: &str| {
        let functions = concrete(source);
        let verdicts = [
            ("if f", "if g"),
            ("let a", "set cells"),
            ("let b", "set cells"),
        ]
        .map(|statements| pair(&functions, "alone", statements) == "granted");
        (verdicts, report(&functions, "alone"))
    };
    let (granted, shown) = verdicts(BELOW_ABOVE);
    assert_eq!(granted, [true, true, false], "{shown}");
    let (granted, shown) = verdicts(&replaced(
        BELOW_ABOVE,
        "  requires 10_u64 <= y;\n",
        "  requires 10_u64 <= y;\n  requires x < y;\n",
    ));
    assert_eq!(granted, [true, true, true], "{shown}");
}

/// [PAR-1] the last statement of a run and the next one are a layer as well
/// where they are overlapped: `below` separates the outer pair at the third
/// statement, which writes what the first does and joins no run with it.
#[test]
fn a_pair_across_two_runs_gives_way_to_the_permission_around_it() {
    let (callees, _) = BELOW_ABOVE
        .split_once("fn alone")
        .expect("the callees are first");
    let source = format!(
        "{callees}fn alone(cells: &[u64], d: &u64, x: u64, y: u64, e: Bool, f: Bool, g: Bool) -> result: unit writes(cells), writes(d) contract {{\n  requires x <= 10_u64;\n  requires 10_u64 <= y;\n  requires x < cells^.len;\n  requires y < cells^.len;\n}} {{\n  if f {{\n    set d^ = 1_u64;\n    let a = below(value: x);\n    if e {{\n      set d^ = 2_u64;\n      set cells^[x] = 1_u64;\n    }}\n  }}\n  if g {{\n    set cells^[y] = 2_u64;\n  }}\n  return unit;\n}}\n"
    );
    let required = replaced(
        &source,
        "  requires 10_u64 <= y;\n",
        "  requires 10_u64 <= y;\n  requires x < y;\n",
    );
    for (source, crossing) in [(&source, false), (&required, true)] {
        let functions = concrete(source);
        let granted = [("if f", "if g"), ("set d^ = 1", "let a"), ("let a", "if e")]
            .map(|statements| pair(&functions, "alone", statements) == "granted");
        assert_eq!(
            granted,
            [true, true, crossing],
            "{}",
            report(&functions, "alone")
        );
        // Alone the outer statement leaves the pair its permission.
        let alone = replaced(
            source,
            "    set cells^[y] = 2_u64;\n",
            "    set cells^[x] = 2_u64;\n",
        );
        assert_pair(&alone, ("let a", "if e"), true);
    }
}

/// [PAR-1] a loop inside the second statement has completed where what follows
/// it begins, so its invariant bounds a subscript there whether or not the first
/// statement is in a run already; one that the first statement proves does not.
#[test]
fn an_invariant_holds_after_its_loop_in_the_second_statement_of_a_crossing_pair() {
    let source = |before: &str, first: &str, element: &str| {
        let row = if first.contains("d^") {
            ", writes(d)"
        } else {
            ""
        };
        format!(
            "{SETTLED}fn alone(flag: Bool, value: u64, cells: &[u64], order: &[u64], d: &u64) -> result: unit writes(cells), writes(order){row} contract {{\n  requires cells^.len == 4_u64;\n  requires order^.len == 4_u64;\n}} {{\n{before}  {first}\n  if flag {{\n    for (\n      i in 0_u64..4_u64,\n      invariant forall small(x in 0_u64..i): order^[x] < 4_u64\n    ) {{\n      set order^[i] = {element};\n    }}\n    let at = order^[0_u64];\n    set cells^[at] = 3_u64;\n  }}\n  return unit;\n}}\n"
        )
    };
    let conflicting = "  set cells^[0_u64] = 1_u64;\n";
    for before in ["", conflicting] {
        let own = source(before, "set d^ = 2_u64;", "0_u64");
        assert_pair(&own, ("set d^", "if flag"), true);
        let functions = concrete(&own);
        let (_, permissions) = function(&functions, "alone");
        assert_eq!(
            kind(&permissions.loops[0].verdict),
            "granted",
            "{}",
            report(&functions, "alone")
        );
        assert_pair(
            &source(before, "let two = settled(value: value);", "value"),
            ("let two", "if flag"),
            false,
        );
    }
    // The statement before does conflict, so the pair is no run of its own.
    let own = source(conflicting, "set d^ = 2_u64;", "0_u64");
    let functions = concrete(&own);
    assert_eq!(
        runs(&functions, "alone"),
        [2],
        "{}",
        report(&functions, "alone")
    );
}

/// `proven` is proved by the invariant of the loop around it, with the loop
/// before the statement overlapped, and by that one's, with the loop around it
/// overlapped. Its own loop conflicts with the statements beside it, so no run
/// holds it.
const PROVED_TWICE: &str = "fn alone(flag: Bool, count: u64, last: u64, order: &[u64], cells: &[u64]) -> result: unit reads(order), writes(cells) contract {
  requires cells^.len == 4_u64;
  requires count <= order^.len;
  requires last <= order^.len;
  requires last < 100_u64;
  requires count <= last + 1_u64;
} {
  let taken = flag;
  for (
    m in 0_u64..last,
    invariant forall seen(x in 0_u64..m): order^[x] < 4_u64
  ) {
    let first = order^[m];
    if 4_u64 <= first {
      loop @spin {
        let idle = 0_u64;
      }
    }
  }
  if taken {
    for (
      k in 0_u64..count,
      invariant forall small(x in 0_u64..k): order^[x] < 4_u64
    ) {
      if 0_u64 < k {
        let before = k - 1_u64;
        let mark = before;
        for (
          j in 0_u64..4_u64,
          invariant forall proven(x in before..k): order^[x] < 4_u64
        ) {
          set mark = 0_u64;
        }
        if mark < 4_u64 {
          let at = order^[before];
          set cells^[at] = 3_u64;
        }
      }
      let here = order^[k];
      if 4_u64 <= here {
        loop @spin {
          let idle = 0_u64;
        }
      }
    }
  }
  return unit;
}
";

/// `PROVED_TWICE` with what the loop before the statement proves required of the
/// caller.
fn proved_before() -> String {
    let last = "  requires count <= last + 1_u64;\n";
    replaced(
        PROVED_TWICE,
        last,
        &format!("{last}  requires forall given(x in 0_u64..last): order^[x] < 4_u64;\n"),
    )
}

/// `source`, one of the two above, with the loop of `proven` in a run with the
/// statement before it and in a pair with the one after.
fn in_runs(source: &str) -> String {
    let apart = replaced(source, "        let mark = before;\n", "");
    let apart = replaced(&apart, "set mark = 0_u64;", "let idle = 0_u64;");
    replaced(&apart, "if mark < 4_u64 {", "if count < last {")
}

/// [PAR-1] an invariant of a loop inside the second statement holds after it
/// only where it is derived with the pair and every layer around that loop
/// overlapped together, not where each of them alone leaves it a proof.
#[test]
fn an_inner_invariant_is_derived_with_every_layer_around_it_overlapped() {
    let crossing = ("for ( m", "if taken");
    let verdicts = |source: &str| {
        let functions = concrete(source);
        let (_, permissions) = function(&functions, "alone");
        let loops = permissions
            .loops
            .iter()
            .map(|counted| kind(&counted.verdict))
            .collect::<Vec<_>>();
        assert_eq!(loops, ["granted"; 3], "{}", report(&functions, "alone"));
        assert_eq!(
            pair(&functions, "alone", ("let taken", "for ( m")),
            "granted"
        );
        (
            pair(&functions, "alone", crossing),
            report(&functions, "alone"),
        )
    };
    for source in [PROVED_TWICE, &in_runs(PROVED_TWICE)] {
        let (verdict, shown) = verdicts(source);
        assert!(
            verdict.contains("an invariant of an inner loop"),
            "{verdict}: {shown}"
        );
    }
    for source in [proved_before(), in_runs(&proved_before())] {
        let (verdict, shown) = verdicts(&source);
        assert_eq!(verdict, "granted", "{shown}");
    }
}

/// [PAR-1] a loop is a second member as any other statement is.
#[test]
fn a_loop_whose_bound_the_statement_before_proves_is_not_overlapped() {
    let source = format!(
        "{SETTLED}fn alone(value: u64, cells: &[u64]) -> result: u64 writes(cells) contract {{\n  requires 4_u64 <= cells^.len;\n}} {{\n  let one = settled(value: value);\n  for (i in 0_u64..2_u64) {{\n    set cells^[value] = 1_u64;\n  }}\n  return one;\n}}\n"
    );
    assert_pair(&source, ("let one", "for ("), false);
    let required = replaced(
        &source,
        "  requires 4_u64 <= cells^.len;\n",
        "  requires 4_u64 <= cells^.len;\n  requires value < 4_u64;\n",
    );
    assert_pair(&required, ("let one", "for ("), true);
}

/// `alone` appends to `row`, which is empty or holds an element already, and
/// then `later`.
fn appended(before: bool, later: &str) -> String {
    let filled = if before {
        "  place_back(window: &row, value: 1_u8);\n"
    } else {
        ""
    };
    let row = if later.contains("set count^") {
        "writes(count)"
    } else {
        "pure"
    };
    format!(
        "fn alone(flag: Bool, count: &u64) -> result: unit {row} {{\n  let row = slots_new::<u8, 4>();\n{filled}  place_back(window: &row, value: 2_u8);\n{later}  return unit;\n}}\n"
    )
}

/// [PAR-1, STATE-3] a length the first statement writes is no value of the
/// second, which forms its reference with the length from before the first.
#[test]
fn a_bound_that_needs_the_length_the_statement_before_gives_is_not_overlapped() {
    for (begins, later) in [
        ("let part", "  let part = &row[0_u64..1_u64];\n"),
        ("let cell", "  let cell = &row[0_u64];\n"),
        (
            "if flag",
            "  if flag {\n    let part = &row[0_u64..1_u64];\n  }\n",
        ),
        (
            "for (",
            "  for (i in 0_u64..2_u64) {\n    if flag {\n      set count^ = 1_u64;\n    }\n    let part = &row[0_u64..1_u64];\n  }\n",
        ),
    ] {
        for before in [false, true] {
            assert_pair(
                &appended(before, later),
                ("place_back(window: &row, value: 2", begins),
                before,
            );
        }
    }
    let later = "  set count^ = 1_u64;\n  let part = &row[0_u64..1_u64];\n";
    for (before, expected) in [(false, 2), (true, 3)] {
        let functions = concrete(&appended(before, later));
        assert_eq!(
            runs(&functions, "alone"),
            [expected],
            "{}",
            report(&functions, "alone")
        );
    }
}

/// [PAR-1, STATE-3] a requirement of a call reads a place with no access, so
/// only the value before the first statement is one the second has there.
#[test]
fn a_requirement_of_a_value_the_statement_before_writes_is_not_overlapped() {
    let field = "struct Parts {
  a: u64;
  b: u64;
}

fn second(p: &Parts) -> result: u64 reads(p.b) contract {
  requires p^.a < 5_u64;
} {
  return p^.b;
}

fn alone(p: &Parts) -> result: u64 reads(p.b), writes(p.a) contract {
  requires p^.b < 9_u64;
} {
  set p^.a = 3_u64;
  let got = second(p: p);
  return got;
}
";
    assert_pair(field, ("set p^.a", "let got"), false);
    let required = replaced(
        field,
        "  requires p^.b < 9_u64;\n",
        "  requires p^.b < 9_u64;\n  requires p^.a < 5_u64;\n",
    );
    assert_pair(&required, ("set p^.a", "let got"), true);
    let declared = "fn small(p: &u64) -> result: u64 pure contract {
  requires p^ < 5_u64;
} {
  return 1_u64;
}

fn alone() -> result: u64 pure {
  let value = 3_u64;
  let got = small(p: &value);
  return got;
}
";
    assert_pair(declared, ("let value", "let got"), false);
}

/// [PAR-1, SHARE-2] an atomic statement is a waiting step, with a guard and
/// without, so it is overlapped with no other statement and in no iteration.
#[test]
fn an_atomic_statement_is_no_member() {
    for guard in ["", " when s^ < 9_u64"] {
        let source = format!(
            "fn alone(state: Shared<u64>, value: u64) -> result: u64 pure waits {{\n  let one = value +wrap 1_u64;\n  atomic s = &state{guard} {{\n    set s^ = value;\n  }}\n  for (i in 0_u64..4_u64) {{\n    atomic t = &state {{\n      set t^ = value;\n    }}\n  }}\n  return one;\n}}\n"
        );
        let functions = concrete(&source);
        assert_eq!(
            pair(&functions, "alone", ("let one", "atomic s")),
            "MayWait",
            "{}",
            report(&functions, "alone")
        );
        assert_eq!(
            kind(&only_loop(&functions, "alone").verdict),
            "MayWait",
            "{}",
            report(&functions, "alone")
        );
    }
}

/// [PAR-1] a run holds the statements that are apart from all before them in
/// it, and a pair that is apart by itself is granted where it joins no run.
#[test]
fn a_run_holds_the_statements_apart_from_every_one_before() {
    let source = |third: &str| {
        let (parameter, row) = if third == "c" {
            (", c: &u64", ", writes(c)")
        } else {
            ("", "")
        };
        format!(
            "fn alone(a: &u64, b: &u64{parameter}) -> result: unit writes(a), writes(b){row} {{\n  set a^ = 1_u64;\n  set b^ = 2_u64;\n  set {third}^ = 3_u64;\n  return unit;\n}}\n"
        )
    };
    for (third, expected) in [("c", 3), ("a", 2)] {
        let functions = concrete(&source(third));
        let later = format!("set {third}^ = 3");
        for statements in [("set a^ = 1", "set b^ = 2"), ("set b^ = 2", later.as_str())] {
            assert_eq!(
                pair(&functions, "alone", statements),
                "granted",
                "{}",
                report(&functions, "alone")
            );
        }
        assert_eq!(
            runs(&functions, "alone"),
            [expected],
            "{}",
            report(&functions, "alone")
        );
    }
}

/// [PAR-1, PAR-4, EFF-5] two adjacent calls that write one value to one cell
/// are judged by the callee's row, which says no value, so they overlap; the
/// same writes in place accumulate, and so do two iterations' calls [PAR-2].
#[test]
fn only_a_loop_accumulates_through_a_call() {
    let source = |body: &str| {
        format!(
            "fn mark(cell: &u64) -> result: unit writes(cell) {{\n  set cell^ = 7_u64;\n  return unit;\n}}\n\nfn alone(cell: &u64) -> result: unit writes(cell) {{\n{body}  return unit;\n}}\n"
        )
    };
    let functions = concrete(&source("  mark(cell: cell);\n  mark(cell: cell);\n"));
    let (_, permissions) = function(&functions, "alone");
    assert_ne!(
        kind(&permissions.pairs[0].verdict),
        "granted",
        "{}",
        report(&functions, "alone")
    );
    let functions = concrete(&source("  set cell^ = 7_u64;\n  set cell^ = 7_u64;\n"));
    let (_, permissions) = function(&functions, "alone");
    assert_eq!(
        kind(&permissions.pairs[0].verdict),
        "granted",
        "{}",
        report(&functions, "alone")
    );
    let functions = concrete(&source(
        "  for (i in 0_u64..4_u64) {\n    mark(cell: cell);\n  }\n",
    ));
    assert_eq!(
        kind(&only_loop(&functions, "alone").verdict),
        "granted",
        "{}",
        report(&functions, "alone")
    );
}

/// [PAR-2, OWN-7, REF-4] two pages are apart where their offsets are proved
/// distinct, and one page is one place, which two iterations write with two
/// values.
#[test]
fn two_pages_are_apart_by_their_offsets() {
    let source = |offset: &str| {
        format!(
            "fn fill(page: &[u64], value: u64) -> result: unit writes(page) {{\n  if 0_u64 < page^.len {{\n    set page^[0_u64] = value;\n  }}\n  return unit;\n}}\n\nfn alone(order: &[u64], p: &Paged<u64>) -> result: unit reads(order), writes(p) {{\n  let count = p^.pages.len;\n  for (k in 0_u64..count) {{\n    let other = if k < order^.len {{\n      give order^[k];\n    }} else {{\n      give 0_u64;\n    }}\n    if other < count {{\n      fill(page: &p^.pages[{offset}], value: k);\n    }}\n  }}\n  return unit;\n}}\n"
        )
    };
    for (offset, expected) in [("k", true), ("0_u64", false), ("other", false)] {
        let functions = concrete(&source(offset));
        let (_, permissions) = function(&functions, "alone");
        assert_eq!(
            kind(&permissions.loops[0].verdict) == "granted",
            expected,
            "{offset}: {}",
            report(&functions, "alone")
        );
    }
}

/// [PAR-2] the counted loops of these cases select a map's entries by a key
/// set, fill a window's segments, or take a page, a part or a run of a
/// `Paged`, and are granted, but for those that prepare or test the values.
#[test]
fn the_loops_of_the_named_cases_are_granted() {
    let refused = [
        "share-pos-map-entries-through-a-set-reference-one-object",
        "share-pos-map-key-set-counts-one-object",
        "share-pos-map-key-set-entries-one-object",
        "share-pos-map-whole-target-entries-over-set-one-object",
        "type9-pos-segments-fill-and-join",
        "par2-pos-paged-element-subtree",
        "par2-pos-paged-page-subscript-test-undecided",
        "par2-pos-paged-run-partitions",
    ]
    .into_iter()
    .flat_map(|id| {
        let (outcome, groups) = judged(&case_source(id));
        assert_eq!(outcome, "accepted", "{id}");
        let functions = concrete_of(groups);
        let judged = functions.iter().flat_map(|record| {
            let permissions = record
                .permissions
                .as_ref()
                .unwrap_or_else(|failure| panic!("{id} is judged: {}", failure.0));
            permissions
                .loops
                .iter()
                .map(|counted| (record.spell(&counted.node), kind(&counted.verdict)))
        });
        let judged = judged.collect::<Vec<_>>();
        assert!(!judged.is_empty(), "{id} has a loop");
        assert!(
            judged.iter().any(|(_, verdict)| verdict == "granted"),
            "{id}: {judged:?}"
        );
        // A loop that fills a window or a set at its end, or that leaves the
        // function, runs in order.
        let ordered = |node: &str, verdict: &str| {
            verdict == "Leaves"
                || verdict == "Refuted"
                    && ["place_back(", "key_set_insert("]
                        .iter()
                        .any(|call| node.contains(call))
        };
        judged
            .into_iter()
            .filter(move |(node, verdict)| verdict != "granted" && !ordered(node, verdict))
            .map(move |(node, verdict)| format!("{id}: {node}: {verdict}"))
    })
    .collect::<Vec<_>>();
    assert_eq!(refused, Vec::<String>::new());
}

/// [PAR-2, OWN-7] a key set's entries formed before the loop are apart by
/// their offsets, and one offset is one entry.
#[test]
fn a_loop_writes_the_entries_formed_before_it_each_at_its_binder() {
    let source = case_source("share-pos-map-key-set-entries-one-object");
    let fixed = replaced(
        &source,
        "      set entries^[at] = Some<u64>(value: payload);\n",
        "      set entries^[0_u64] = Some<u64>(value: payload);\n",
    );
    for (source, expected) in [(source.as_str(), true), (&fixed, false)] {
        let (outcome, groups) = judged(source);
        assert_eq!(outcome, "accepted");
        let functions = concrete_of(groups);
        let (record, permissions) = function(&functions, "main");
        let put = permissions
            .loops
            .iter()
            .find(|counted| record.spell(&counted.node).starts_with("`for @put"))
            .expect("the loop is judged");
        assert_eq!(
            kind(&put.verdict) == "granted",
            expected,
            "{}",
            report(&functions, "main")
        );
    }
}

/// What the judgment of `source`'s permissions costs: the instructions walked
/// and the values copied for members judged alone, and the calls of the
/// derivation's theory step and the literals handed to it.
fn work(source: &str) -> ([usize; 4], Vec<FunctionRecord>) {
    let recording = Recording::start();
    with_semantics(format!("{source}{MAIN}").as_bytes(), |outcome| {
        assert!(
            matches!(outcome, SemanticOutcome::Complete(_)),
            "{outcome:?}\n{source}"
        );
    });
    counted::take();
    theory::counted::take();
    let functions = concrete_of(recording.finish());
    let ([walked, copied], theory) = (counted::take(), theory::counted::take());
    ([walked, copied, theory.calls, theory.literals], functions)
}

/// Each count of [`work`] grows at most five-fold where `sized` doubles, and
/// at each size `alone` has `expected` granted pairs, runs and loops.
fn grows_at_most_five_fold(
    name: &str,
    sizes: [usize; 3],
    sized: impl Fn(usize) -> String,
    expected: impl Fn(usize) -> [usize; 3],
) {
    grows_at_most(name, sizes, [5; 4], sized, expected);
}

/// As above, with the most each count may be multiplied by.
fn grows_at_most(
    name: &str,
    sizes: [usize; 3],
    most: [usize; 4],
    sized: impl Fn(usize) -> String,
    expected: impl Fn(usize) -> [usize; 3],
) {
    let mut report = Vec::new();
    let mut over = false;
    let mut previous: Option<[usize; 4]> = None;
    for size in sizes {
        let (now, functions) = work(&sized(size));
        let (_, permissions) = function(&functions, "alone");
        let granted = |verdict: &Verdict| kind(verdict) == "granted";
        let found = [
            permissions
                .pairs
                .iter()
                .filter(|pair| granted(&pair.verdict))
                .count(),
            permissions.runs.len(),
            permissions
                .loops
                .iter()
                .filter(|counted| granted(&counted.verdict))
                .count(),
        ];
        assert_eq!(
            found,
            expected(size),
            "{name} at {size}: {}",
            super::report(&functions, "alone")
        );
        over |= previous.is_some_and(|before| {
            (0..4).any(|count| now[count] > most[count] * before[count].max(1))
        });
        report.push(format!("{size}\t{now:?}"));
        previous = Some(now);
    }
    let shown = format!(
        "{name}: size, then instructions, values, theory calls, literals:\n{}",
        report.join("\n")
    );
    eprintln!("{shown}");
    assert!(!over, "{shown}");
}

/// `count` parameters or statements, each by its number.
fn each(count: usize, one: impl Fn(usize) -> String) -> String {
    (1..=count).map(one).collect()
}

/// The ends of `depth` blocks one inside the other, the innermost first.
fn closed(depth: usize) -> String {
    each(depth, |at| format!("{}}}\n", "  ".repeat(depth + 1 - at)))
}

/// [PAR-1] statements after one another, each giving a fact the next may not
/// use, and each owing what its own condition gives.
#[test]
fn a_run_s_work_grows_at_most_five_fold_when_its_statements_double() {
    let sized = |count| {
        format!(
            "{SETTLED}fn alone(cells: &[u64]{}) -> result: unit writes(cells) contract {{\n  requires cells^.len == {}_u64;\n}} {{\n{}  return unit;\n}}\n",
            each(count, |at| format!(", x{at}: u64")),
            4 * (count + 1),
            each(count, |at| format!(
                "  if {}_u64 <= x{at} {{\n    if x{at} < {}_u64 {{\n      set cells^[x{at}] = settled(value: x1);\n    }}\n  }}\n",
                4 * at,
                4 * (at + 1)
            )),
        )
    };
    grows_at_most_five_fold("a run", [4, 8, 16], sized, |count| [count - 1, 1, 0]);
}

/// [PAR-1, PAR-2] a statement judged alone begins with what holds at the first
/// of those it is overlapped with, and no fact is copied for it: the record of
/// the judgment counts what joins went through, what blocks added and what was
/// copied, of the facts of points, blocks and edges and of the joins' bounds.
#[test]
fn a_statement_judged_alone_copies_no_fact() {
    for (name, source) in [
        ("a run", format!("{SETTLED}{BOUND}")),
        ("a run after a join", format!("{SETTLED}{BOUND_BEFORE}")),
        ("loops in runs", in_runs(PROVED_TWICE)),
    ] {
        let functions = concrete(&source);
        let (record, _) = function(&functions, "alone");
        let shown = report(&functions, "alone");
        let counts = record.counts;
        assert!(
            counts.values > 0 && counts.joined > 0 && counts.placed > 0,
            "{name}: {shown}"
        );
        assert_eq!(counts.copied, 0, "{name}: {shown}");
    }
}

/// [PAR-1] pairs one inside the other: each call is overlapped with the
/// branch that holds the next.
#[test]
fn nested_pairs_work_grows_at_most_five_fold_when_the_nesting_doubles() {
    let sized = |depth| {
        let opened = each(depth, |at| {
            let within = "  ".repeat(at);
            format!(
                "{within}let a{at} = settled(value: x{at});\n{within}if y{at} {{\n{within}  let b{at} = needs(value: z);\n"
            )
        });
        format!(
            "{SETTLED}{NEEDS}fn alone(z: u64{}) -> result: unit pure contract {{\n  requires z < 4_u64;\n}} {{\n{opened}{}  return unit;\n}}\n",
            each(depth, |at| format!(", x{at}: u64, y{at}: Bool")),
            closed(depth),
        )
    };
    // Two deep, the few values the function begins with are most of those
    // copied.
    grows_at_most_five_fold("nested pairs", [4, 8, 16], sized, |depth| {
        [2 * depth - 1, depth, 0]
    });
}

/// [PAR-1, PAR-2] loops one inside the other, each with a header invariant.
#[test]
fn nested_loops_work_grows_at_most_five_fold_when_the_nesting_doubles() {
    let sized = |depth| {
        let opened = each(depth, |at| {
            let within = "  ".repeat(at);
            format!(
                "{within}let own{at} = box_array_filled::<u64>(count: 16_u64, value: 0_u64);\n{within}for (\n{within}  k{at} in 0_u64..16_u64,\n{within}  invariant bounded{at}: limit <= 9_u64\n{within}) {{\n{within}  set own{at}.inner[k{at}] = limit;\n"
            )
        });
        format!(
            "fn alone(limit: u64) -> result: unit pure contract {{\n  requires limit <= 9_u64;\n}} {{\n{opened}{}  return unit;\n}}\n",
            closed(depth),
        )
    };
    // Each write is overlapped with the making of the next array, which the
    // loop after it fills.
    grows_at_most_five_fold("nested loops", [2, 4, 8], sized, |depth| {
        [depth - 1, depth - 1, depth]
    });
}

/// [PAR-1, PAR-2] loops after one another, each with a header invariant.
#[test]
fn adjacent_loops_work_grows_at_most_five_fold_when_they_double() {
    let sized = |count| {
        format!(
            "fn alone(limit: u64{}) -> result: unit {} contract {{\n  requires limit <= 9_u64;\n{}}} {{\n{}  return unit;\n}}\n",
            each(count, |at| format!(", own{at}: &[u64]")),
            each(count, |at| format!(
                "{}writes(own{at})",
                if at == 1 { "" } else { ", " }
            )),
            each(count, |at| format!("  requires 16_u64 <= own{at}^.len;\n")),
            each(count, |at| format!(
                "  for (\n    k in 0_u64..16_u64,\n    invariant bounded{at}: limit <= 9_u64\n  ) {{\n    set own{at}^[k] = limit;\n  }}\n"
            )),
        )
    };
    grows_at_most_five_fold("adjacent loops", [4, 8, 16], sized, |count| {
        [count - 1, 1, count]
    });
}

/// [PAR-4] the places one iteration accumulates, any two of which may be one
/// cell, each read copied into a binding first. Following what the values
/// read reach walks instructions, in proportion to the places. A read's value
/// names every write before it, and the state that holds these values is
/// copied for each statement judged alone, so the values copied are bounded by
/// the cube of the places.
#[test]
fn accumulated_places_walk_at_most_three_times_as_much_when_they_double() {
    let sized = |count| {
        format!(
            "fn alone(hist: &Array<u64, 8>{}) -> result: unit {}writes(hist) contract {{\n{}}} {{\n  let count = a1^.len;\n  for (k in 0_u64..count) {{\n{}  }}\n  return unit;\n}}\n",
            each(count, |at| format!(", a{at}: &[u64]")),
            each(count, |at| format!("reads(a{at}), ")),
            each(count, |at| format!("  requires a1^.len <= a{at}^.len;\n")),
            each(count, |at| format!(
                "    let x{at} = a{at}^[k];\n    if x{at} < 8_u64 {{\n      let old{at} = hist^[x{at}];\n      set hist^[x{at}] = old{at} +wrap 1_u64;\n    }}\n"
            )),
        )
    };
    let mut report = Vec::new();
    for count in [4, 8, 16] {
        let (now, functions) = work(&sized(count));
        let (_, permissions) = function(&functions, "alone");
        assert_eq!(
            kind(&permissions.loops[0].verdict),
            "granted",
            "{}",
            super::report(&functions, "alone")
        );
        report.push(now);
    }
    eprintln!("accumulated places: instructions, values, theory calls, literals: {report:?}");
    let within = report
        .windows(2)
        .all(|pair| (0..4).all(|at| pair[1][at] <= [3, 8, 5, 5][at] * pair[0][at].max(1)));
    assert!(within, "{report:?}");
}

/// [PAR-1] an outer pair each of whose writes is apart by the call before it
/// alone, which takes from each write its overlap with that call: the layers
/// inside are judged one by one, and the branches still make a run.
#[test]
fn layers_judged_one_by_one_grow_at_most_five_fold_when_they_double() {
    let sized = |count| {
        let (callees, _) = BELOW_ABOVE
            .split_once("fn alone")
            .expect("the callees are first");
        format!(
            "{callees}fn alone(cells: &[u64], x: u64, y: u64, f: Bool, g: Bool{}) -> result: unit writes(cells) contract {{\n  requires x <= 10_u64;\n  requires 10_u64 <= y;\n  requires x < cells^.len;\n  requires y < cells^.len;\n}} {{\n  if f {{\n{}  }}\n  if g {{\n    set cells^[y] = 2_u64;\n  }}\n  return unit;\n}}\n",
            each(count, |at| format!(", h{at}: Bool")),
            each(count, |at| format!(
                "    if h{at} {{\n      let a{at} = below(value: x);\n      set cells^[x] = 1_u64;\n    }}\n"
            )),
        )
    };
    grows_at_most_five_fold("layers one by one", [4, 8, 16], sized, |count| {
        [count, 2, 0]
    });
}

/// [PAR-1] as the nested pairs, inside a statement whose separation rests on
/// the innermost call: each layer is judged beside all those around it.
#[test]
fn nested_layers_judged_one_by_one_grow_at_most_five_fold_when_the_nesting_doubles() {
    let sized = |depth: usize| {
        let (callees, _) = BELOW_ABOVE
            .split_once("fn alone")
            .expect("the callees are first");
        let opened = each(depth, |at| {
            let within = "  ".repeat(at + 1);
            format!(
                "{within}let a{at} = settled(value: x{at});\n{within}if y{at} {{\n{within}  let b{at} = needs(value: z);\n"
            )
        });
        let within = "  ".repeat(depth + 2);
        format!(
            "{SETTLED}{NEEDS}{callees}fn alone(cells: &[u64], x: u64, y: u64, z: u64, f: Bool, g: Bool{}) -> result: unit writes(cells) contract {{\n  requires x <= 10_u64;\n  requires 10_u64 <= y;\n  requires x < cells^.len;\n  requires y < cells^.len;\n  requires z < 4_u64;\n}} {{\n  if f {{\n{opened}{within}let last = below(value: x);\n{within}set cells^[x] = 1_u64;\n{}  }}\n  if g {{\n    set cells^[y] = 2_u64;\n  }}\n  return unit;\n}}\n",
            each(depth, |at| format!(", x{at}: u64, y{at}: Bool")),
            each(depth, |at| format!("{}}}\n", "  ".repeat(depth + 2 - at))),
        )
    };
    // The outer pair, the nested ones, and the innermost two calls.
    grows_at_most_five_fold("nested layers one by one", [2, 4, 8], sized, |depth| {
        [2 * depth + 1, depth + 2, 0]
    });
}

/// [PAR-1, PAR-2] a crossing pair whose second statement holds loops one inside
/// the other: the invariant of each is judged with all those around it alone.
#[test]
fn a_crossing_pair_s_work_grows_at_most_five_fold_when_the_loops_inside_it_double() {
    let sized = |depth| {
        let opened = each(depth, |at| {
            let within = "  ".repeat(at + 1);
            format!(
                "{within}for (\n{within}  k{at} in 0_u64..16_u64,\n{within}  invariant bounded{at}: limit <= 9_u64\n{within}) {{\n"
            )
        });
        format!(
            "fn alone(flag: Bool, limit: u64, cells: &[u64], d: &u64) -> result: unit writes(cells), writes(d) contract {{\n  requires limit <= 9_u64;\n  requires 16_u64 <= cells^.len;\n}} {{\n  set cells^[0_u64] = 1_u64;\n  set d^ = 2_u64;\n  if flag {{\n{opened}{}set cells^[limit] = 3_u64;\n{}  }}\n  return unit;\n}}\n",
            "  ".repeat(depth + 2),
            each(depth, |at| format!("{}}}\n", "  ".repeat(depth + 2 - at))),
        )
    };
    grows_at_most_five_fold("a crossing pair", [2, 4, 8], sized, |depth| [2, 1, depth]);
}

/// `depth` loops one inside the other, each in the second statement of a
/// crossing pair, with `innermost` in the innermost. `head` is the function up
/// to its body.
fn nested_crossing(depth: usize, head: &str, innermost: &str) -> String {
    let head = replaced(
        head,
        "alone(",
        &format!(
            "alone({}",
            each(depth, |at| format!("y{at}: Bool, limit{at}: u64, "))
        ),
    );
    let limits = each(depth, |at| format!("  requires limit{at} <= 9_u64;\n"));
    let opened = each(depth, |at| {
        let within = "  ".repeat(2 * at - 1);
        format!(
            "{within}let a{at} = limit{at};\n{within}let b{at} = limit{at};\n{within}if y{at} {{\n{within}  for (\n{within}    k{at} in 0_u64..16_u64,\n{within}    invariant bounded{at}: limit{at} <= 9_u64\n{within}  ) {{\n{within}    let own{at} = a{at};\n"
        )
    });
    let within = "  ".repeat(2 * depth);
    let innermost = innermost
        .lines()
        .map(|line| format!("{within}{line}\n"))
        .collect::<String>();
    format!(
        "{head}{limits}}} {{\n{opened}{innermost}{}  return unit;\n}}\n",
        closed(2 * depth)
    )
}

/// [PAR-1, PAR-2] as above, with such a pair in each loop. Each layer is walked
/// with all that is inside it, and a question about the bounds of a value is
/// handed every fact in scope [OP-18]. Both grow with the depth, so the walks
/// and the questions stay under five-fold and the facts handed over do not.
#[test]
fn nested_crossing_pairs_ask_at_most_five_times_as_much_when_the_nesting_doubles() {
    let head = "fn alone(last: u64) -> result: unit pure contract {\n  requires last <= 9_u64;\n";
    let sized = |depth| nested_crossing(depth, head, "  let inner = last;\n");
    // Each loop's first statement is in the run of the two after it.
    grows_at_most(
        "nested crossing pairs",
        [2, 4, 8],
        [5, 5, 5, 8],
        sized,
        |depth| [3 * depth, depth + 1, depth],
    );
}

/// [PAR-1, PAR-2] as above, where the innermost pair is refused, so that all of
/// them are not permitted together and each half is judged.
#[test]
fn nested_crossing_pairs_judged_by_halves_grow_at_most_five_fold_when_the_nesting_doubles() {
    let source = in_runs(PROVED_TWICE);
    let (head, body) = source.split_once("} {\n").expect("a function has a body");
    let body = body
        .strip_suffix("  return unit;\n}\n")
        .expect("the function ends with its return");
    let sized = |depth| nested_crossing(depth, head, body);
    grows_at_most_five_fold(
        "nested crossing pairs by halves",
        [1, 2, 4],
        sized,
        |depth| [3 * depth + 4, depth + 3, depth + 3],
    );
}

/// [PAR-1] crossing pairs one inside the other with no loop between them. Where
/// only their calls bound the innermost subscript, the innermost pair is
/// refused beside the others, and each half is judged.
#[test]
fn crossing_pairs_one_inside_another_grow_at_most_five_fold_when_the_nesting_doubles() {
    for (required, refused) in [("  requires x < 4_u64;\n", 0), ("", 1)] {
        let sized = |depth| {
            let opened = each(depth, |at| {
                let within = "  ".repeat(at);
                format!(
                    "{within}set cells^[0_u64] = {at}_u64;\n{within}let a{at} = settled(value: x);\n{within}if y{at} {{\n"
                )
            });
            format!(
                "{SETTLED}fn alone(cells: &[u64], x: u64{}) -> result: unit writes(cells) contract {{\n  requires 4_u64 <= cells^.len;\n{required}}} {{\n{opened}{}set cells^[x] = 1_u64;\n{}  return unit;\n}}\n",
                each(depth, |at| format!(", y{at}: Bool")),
                "  ".repeat(depth + 1),
                closed(depth),
            )
        };
        grows_at_most_five_fold("crossing pairs with no loop", [4, 8, 16], sized, |depth| {
            [2 * depth - refused, depth, 0]
        });
    }
}
