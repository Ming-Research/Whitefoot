//! [PAR-1, PAR-2] each member's accesses and obligations are judged with what
//! the member establishes itself: a branch condition of its own is a fact of
//! an access, and what a statement, an iteration or a permission around it
//! before gives is none.

use super::super::apart_alone::{CONSTRUCTED_AFTER, NESTED_PAIR};
use super::{FunctionRecord, concrete, function, kind, report};
use crate::NodePath;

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

/// The second statement's call requires what the first ensures.
const CALLED: &str = "fn needs(value: u64) -> result: u64 pure contract {
  requires value < 4_u64;
} {
  return value;
}

fn alone(value: u64) -> result: u64 pure {
  let one = settled(value: value);
  let two = needs(value: value);
  return one +wrap two;
}
";

/// The first statement's postcondition places the second's write past its own.
const SEPARATED: &str = "fn keep(part: &[u64], at: u64) -> result: u64 writes(part) contract {
  requires 0_u64 < part^.len;
  ensures result == at;
  ensures 1_u64 <= at;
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
const GUARDS: &str = "fn alone(cells: &[u64], x: u64, y: u64) -> result: unit writes(cells) contract {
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
        .unwrap_or_else(|| panic!("`{first}` and `{second}` are a pair: {}", report(functions, name)));
    kind(&pair.verdict)
}

/// The pair of `alone` in `source` is granted where `expected`.
fn assert_pair(source: &str, statements: (&str, &str), expected: bool) {
    let functions = concrete(source);
    let verdict = pair(&functions, "alone", statements);
    assert_eq!(verdict == "granted", expected, "{verdict}: {}", report(&functions, "alone"));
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
    assert!(verdict.contains("Obligation"), "{verdict}: {}", report(&functions, "built"));
    let required = replaced(
        CONSTRUCTED_AFTER,
        "fn built(value: u64) -> result: u64 pure {",
        "fn built(value: u64) -> result: u64 pure contract {\n  requires value == 0_u64;\n} {",
    );
    let functions = concrete(&required);
    assert_eq!(pair(&functions, "built", statements), "granted", "{}", report(&functions, "built"));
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

/// [PAR-1] a requirement of a call in the second statement.
#[test]
fn a_requirement_the_statement_before_proves_is_not_overlapped() {
    let source = format!("{SETTLED}{CALLED}");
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
    let control = replaced(SEPARATED, "  requires at < cells^.len;\n", "  requires at < cells^.len;\n  requires 1_u64 <= at;\n");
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
        (kind(&permissions.loops[0].verdict) == "granted", report(&functions, "alone"))
    };
    let (own, shown) = granted(GUARDED_LOOP);
    assert!(own, "{shown}");
    let (unguarded, shown) = granted(&replaced(GUARDED_LOOP, "if at == k {", "if at < out^.len {"));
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
    let required = replaced(invariant, "(\n    k in 0_u64..count,\n    invariant forall own(x in 0_u64..k): order^[x] == x\n  )", "(k in 0_u64..count)");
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
    let calls = ("stamp(part: &own.inner[0_u64..a]", "stamp(part: &own.inner[b..16_u64]");
    let (_, permissions) = function(&functions, "nested");
    assert_eq!(kind(&permissions.loops[0].verdict), "granted", "{}", report(&functions, "nested"));
    assert_ne!(pair(&functions, "nested", calls), "granted", "{}", report(&functions, "nested"));
    assert!(permissions.runs.is_empty(), "{permissions:?}");
    let functions = concrete(&replaced(NESTED_PAIR, "  requires a <= b + 1_u64;\n", "  requires a <= b + 1_u64;\n  requires a <= b;\n"));
    let (_, permissions) = function(&functions, "nested");
    assert_eq!(kind(&permissions.loops[0].verdict), "granted", "{}", report(&functions, "nested"));
    assert_eq!(pair(&functions, "nested", calls), "granted", "{}", report(&functions, "nested"));
    assert_eq!(runs(&functions, "nested"), [2], "{permissions:?}");
}

/// [PAR-1] an outer pair stays permitted with one of two inner pairs, since
/// either call before a write separates the two writes, and not with both.
#[test]
fn inner_pairs_that_together_take_the_outer_separation_are_not_all_granted() {
    let verdicts = |source: &str| {
        let functions = concrete(source);
        let verdicts = [("if f", "if g"), ("let a", "set cells"), ("let b", "set cells")]
            .map(|statements| pair(&functions, "alone", statements) == "granted");
        (verdicts, report(&functions, "alone"))
    };
    let (granted, shown) = verdicts(BELOW_ABOVE);
    assert_eq!(granted, [true, true, false], "{shown}");
    let (granted, shown) = verdicts(&replaced(BELOW_ABOVE, "  requires 10_u64 <= y;\n", "  requires 10_u64 <= y;\n  requires x < y;\n"));
    assert_eq!(granted, [true, true, true], "{shown}");
}

/// [PAR-1] a loop is a second member as any other statement is.
#[test]
fn a_loop_whose_bound_the_statement_before_proves_is_not_overlapped() {
    let source = format!(
        "{SETTLED}fn alone(value: u64, cells: &[u64]) -> result: u64 writes(cells) contract {{\n  requires 4_u64 <= cells^.len;\n}} {{\n  let one = settled(value: value);\n  for (i in 0_u64..2_u64) {{\n    set cells^[value] = 1_u64;\n  }}\n  return one;\n}}\n"
    );
    assert_pair(&source, ("let one", "for ("), false);
    let required = replaced(&source, "  requires 4_u64 <= cells^.len;\n", "  requires 4_u64 <= cells^.len;\n  requires value < 4_u64;\n");
    assert_pair(&required, ("let one", "for ("), true);
}

/// [PAR-1] a run holds the statements that are apart from all before them in
/// it, and a pair that is apart by itself is granted where it joins no run.
#[test]
fn a_run_holds_the_statements_apart_from_every_one_before() {
    let source = |third: &str| {
        format!("fn alone(a: &u64, b: &u64, c: &u64) -> result: unit writes(a), writes(b), writes(c) {{\n  set a^ = 1_u64;\n  set b^ = 2_u64;\n  set {third}^ = 3_u64;\n  return unit;\n}}\n")
    };
    for (third, expected) in [("c", 3), ("a", 2)] {
        let functions = concrete(&source(third));
        let later = format!("set {third}^ = 3");
        for statements in [("set a^ = 1", "set b^ = 2"), ("set b^ = 2", later.as_str())] {
            assert_eq!(pair(&functions, "alone", statements), "granted", "{}", report(&functions, "alone"));
        }
        assert_eq!(runs(&functions, "alone"), [expected], "{}", report(&functions, "alone"));
    }
}

/// [PAR-2, OWN-7, REF-4] two pages are apart where their offsets are proved
/// distinct, and one page is one place.
#[test]
fn two_pages_are_apart_by_their_offsets() {
    let source = |offset: &str| {
        format!(
            "fn fill(page: &[u64]) -> result: unit writes(page) {{\n  if 0_u64 < page^.len {{\n    set page^[0_u64] = 9_u64;\n  }}\n  return unit;\n}}\n\nfn alone(order: &[u64], p: &Paged<u64>) -> result: unit reads(order), writes(p) {{\n  let count = p^.pages.len;\n  for (k in 0_u64..count) {{\n    let other = if k < order^.len {{\n      give order^[k];\n    }} else {{\n      give 0_u64;\n    }}\n    if other < count {{\n      fill(page: &p^.pages[{offset}]);\n    }}\n  }}\n  return unit;\n}}\n"
        )
    };
    for (offset, expected) in [("k", true), ("0_u64", false), ("other", false)] {
        let functions = concrete(&source(offset));
        let (_, permissions) = function(&functions, "alone");
        assert_eq!(kind(&permissions.loops[0].verdict) == "granted", expected, "{offset}: {}", report(&functions, "alone"));
    }
}
