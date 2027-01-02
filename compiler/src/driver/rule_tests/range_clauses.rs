//! [REL-3, REL-4, REL-6] Range clauses the checker decides, over the storage a slice, a write, a
//! call, a join and a window row leave. Each program's expected verdict is read off the
//! specification: [REF-4] says which element of its base a slice's element is, [OWN-7] which
//! written places a read meets, [STATE-3] what a write leaves, [MSR-3] the version a contract reads
//! and [REL-4] which reads owe their definedness. Each accepted program stands beside one that
//! breaks the one fact it rests on.

use super::{MAIN, judge};
use crate::semantic::decisions::{Decision, decisions};

const NEED: &str = "struct Cell {
  first: u64;
  second: u64;
}

fn need(v: &[u64]) -> result: unit pure contract {
  requires forall small(k in 0_u64..v^.len): v^[k] < 4_u64;
} {
  return unit;
}

fn need_first(v: &[Cell]) -> result: unit pure contract {
  requires forall small(k in 0_u64..v^.len): v^[k].first < 4_u64;
} {
  return unit;
}

fn at_least(n: u64, least: u64) -> result: unit pure contract {
  requires least <= n;
} {
  return unit;
}

";

/// `probe` with `head` its parameters and `row` its effects.
fn probe(head: &str, row: &str, contract: &str, body: &str) -> String {
    let contract = if contract.is_empty() {
        String::new()
    } else {
        format!(" contract {{\n{contract}\n}}")
    };
    let body = if body.is_empty() {
        String::new()
    } else {
        format!("{body}\n")
    };
    format!("fn probe({head}) -> result: unit {row}{contract} {{\n{body}  return unit;\n}}\n")
}

/// Judges each `(name, items, accepted)` and fails with every program whose verdict, cited rule or
/// decider is not the expected one: `probe` is decided by the checker, and a rejection is of an
/// underived relation [REL-6].
fn assert_verdicts(programs: &[(&str, String, bool)]) {
    let mut wrong = Vec::new();
    for (name, items, accepted) in programs {
        let source = format!("{NEED}{items}{MAIN}");
        let (verdict, made) = decisions(|| judge(&source));
        let made = made
            .iter()
            .filter(|(function, _)| function.starts_with("probe"))
            .map(|(_, made)| made)
            .collect::<Vec<_>>();
        let decided = !made.is_empty()
            && made.iter().all(|made| {
                **made
                    == Decision::Decided {
                        accepted: *accepted,
                    }
            });
        let rule = verdict.as_ref().err().map(|failure| failure.rule_id());
        let expected = if *accepted { None } else { Some(Some("REL-6")) };
        if !decided || rule != expected {
            let text = verdict
                .err()
                .map_or_else(String::new, |failure| failure.to_string());
            wrong.push(format!(
                "== {name}: expected {}, {made:?}\n{text}",
                if *accepted { "accepted" } else { "REL-6" }
            ));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} of {}:\n{}",
        wrong.len(),
        programs.len(),
        wrong.join("\n")
    );
}

const LOW: &str =
    "  requires v^.len == 4_u64;\n  requires forall low(k in 0_u64..v^.len): v^[k] < 4_u64;";

/// [REF-4, OWN-7] A slice's element is its base's at the sum of the start and
/// the subscript, whichever of two slices, the base or a callee writes it.
#[test]
fn a_range_requirement_of_a_slice_meets_each_write_of_its_elements() {
    let v = |contract: &str, body: &str| probe("v: &[u64]", "writes(v)", contract, body);
    let read = |contract: &str, body: &str| probe("v: &[u64]", "pure", contract, body);
    let ends = "v: &[u64], h: u64, i: u64, j: u64";
    let at = |contract: &str, body: &str| probe(ends, "writes(v)", contract, body);
    let filled = |value: &str, contract: &str, body: &str| {
        format!(
            "fn fill(part: &[u64]) -> result: unit writes(part) contract {{
  ensures forall filled(k in 0_u64..part^.len): part^[k] == {value};
}} {{
  let count = part^.len;
  for (
    k in 0_u64..count,
    invariant forall done(q in 0_u64..k): part^[q] == {value}
  ) {{
    set part^[k] = {value};
  }}
  return unit;
}}

{}",
            v(contract, body)
        )
    };
    let within = "  requires i <= j;\n  requires j <= v^.len;\n  requires forall low(k in i..j): v^[k] < 4_u64;";
    assert_verdicts(&[
        (
            "a write through an overlapping slice",
            v(
                LOW,
                "  let part = &v^[1_u64..3_u64];\n  let other = &v^[2_u64..4_u64];\n  set other^[0_u64] = 9_u64;\n  need(v: part);",
            ),
            false,
        ),
        (
            "a write through a slice beside it",
            v(
                LOW,
                "  let part = &v^[1_u64..3_u64];\n  let other = &v^[3_u64..4_u64];\n  set other^[0_u64] = 9_u64;\n  need(v: part);",
            ),
            true,
        ),
        (
            "a write of the base inside",
            v(
                LOW,
                "  let part = &v^[1_u64..3_u64];\n  set v^[2_u64] = 9_u64;\n  need(v: part);",
            ),
            false,
        ),
        (
            "a write of the base outside",
            v(
                LOW,
                "  let part = &v^[1_u64..3_u64];\n  set v^[3_u64] = 9_u64;\n  need(v: part);",
            ),
            true,
        ),
        (
            "symbolic ends, covered",
            probe(ends, "pure", within, "  need(v: &v^[i..j]);"),
            true,
        ),
        (
            "symbolic ends, one short",
            probe(
                ends,
                "pure",
                &format!(
                    "  requires h == i + 1_u64;\n{}",
                    within.replace("in i..j", "in h..j")
                ),
                "  need(v: &v^[i..j]);",
            ),
            false,
        ),
        (
            "a write at the slice's symbolic start",
            at(
                &format!("{within}\n  requires i < j;"),
                "  set v^[i] = 9_u64;\n  need(v: &v^[i..j]);",
            ),
            false,
        ),
        (
            "the slice past a write at its symbolic start",
            at(
                &format!("{within}\n  requires i < j;"),
                "  set v^[i] = 9_u64;\n  let next = i + 1_u64;\n  need(v: &v^[next..j]);",
            ),
            true,
        ),
        (
            "ends captured before the variable changes",
            read(
                "  requires v^.len == 4_u64;\n  requires forall low(k in 1_u64..v^.len): v^[k] < 4_u64;",
                "  let lo = 0_u64;\n  let part = &v^[lo..2_u64];\n  set lo = 1_u64;\n  need(v: part);",
            ),
            false,
        ),
        (
            "ends captured, covered",
            read(
                "  requires v^.len == 4_u64;\n  requires forall low(k in 0_u64..2_u64): v^[k] < 4_u64;",
                "  let lo = 0_u64;\n  let part = &v^[lo..2_u64];\n  set lo = 1_u64;\n  need(v: part);",
            ),
            true,
        ),
        (
            "a callee fills the middle with a small value",
            filled(
                "1_u64",
                LOW,
                "  fill(part: &v^[1_u64..3_u64]);\n  need(v: v);",
            ),
            true,
        ),
        (
            "a callee fills the middle with a large value",
            filled(
                "9_u64",
                LOW,
                "  fill(part: &v^[1_u64..3_u64]);\n  need(v: v);",
            ),
            false,
        ),
        (
            "a filled slice says nothing of its base's rest",
            filled(
                "1_u64",
                "  requires v^.len == 4_u64;",
                "  fill(part: &v^[1_u64..4_u64]);\n  need(v: v);",
            ),
            false,
        ),
        (
            "a filled slice seen through another",
            filled(
                "1_u64",
                "  requires v^.len == 4_u64;",
                "  fill(part: &v^[1_u64..4_u64]);\n  need(v: &v^[2_u64..4_u64]);",
            ),
            true,
        ),
    ]);
}

/// [REF-4, REL-1] Two bound variables, rows of a slice and a length below a slice.
#[test]
fn a_range_requirement_over_parts_of_a_slice_s_elements() {
    let sorted = |row: &str, body: &str| {
        format!(
            "fn need_sorted(v: &[u64]) -> result: unit pure contract {{
  requires forall sorted(a in 0_u64..v^.len, b in a..v^.len): v^[a] <= v^[b];
}} {{
  return unit;
}}

{}",
            probe(
                "v: &[u64]",
                row,
                "  requires v^.len == 4_u64;\n  requires forall up(a in 0_u64..v^.len, b in a..v^.len): v^[a] <= v^[b];",
                body
            )
        )
    };
    let rows = |bound: &str| {
        format!(
            "fn need_rows(m: &[Array<u64, 4>]) -> result: unit pure contract {{
  requires forall small(a in 0_u64..m^.len, b in 0_u64..4_u64): m^[a][b] < 4_u64;
}} {{
  return unit;
}}

{}",
            probe(
                "m: &[Array<u64, 4>]",
                "pure",
                &format!(
                    "  requires m^.len == 4_u64;\n  requires forall low(a in {bound}..m^.len, b in 0_u64..4_u64): m^[a][b] < 4_u64;"
                ),
                "  need_rows(m: &m^[1_u64..3_u64]);"
            )
        )
    };
    let lengths = |row: &str| {
        format!(
            "fn need_lengths(rows: &[Slots<u8, 8>]) -> result: unit pure contract {{
  requires forall long(k in 0_u64..rows^.len): 1_u64 <= rows^[k].len;
}} {{
  return unit;
}}

{}",
            probe(
                "rows: &[Slots<u8, 8>]",
                "writes(rows)",
                "  requires rows^.len == 4_u64;\n  requires forall one(k in 0_u64..rows^.len): rows^[k].len == 1_u64;",
                &format!("  {row}\n  need_lengths(rows: &rows^[1_u64..3_u64]);")
            )
        )
    };
    assert_verdicts(&[
        (
            "a slice of a sorted run",
            sorted("pure", "  need_sorted(v: &v^[1_u64..3_u64]);"),
            true,
        ),
        (
            "a slice of a sorted run after a write",
            sorted(
                "writes(v)",
                "  set v^[2_u64] = 0_u64;\n  need_sorted(v: &v^[1_u64..3_u64]);",
            ),
            false,
        ),
        ("rows of a slice", rows("1_u64"), true),
        (
            "rows of a slice, the first not covered",
            rows("2_u64"),
            false,
        ),
        (
            "a longer row of the slice",
            lengths("place_back(window: &rows^[2_u64], value: 7_u8);"),
            true,
        ),
        (
            "a shorter row of the slice",
            lengths("let gone = take_back(window: &rows^[2_u64]);"),
            false,
        ),
        (
            "a shorter row beside the slice",
            lengths("let gone = take_back(window: &rows^[3_u64]);"),
            true,
        ),
    ]);
}

/// [STATE-3, STATE-4, REF-1] A window's new element, a reference two arms
/// bind apart, and two calls of one callee.
#[test]
fn a_range_requirement_after_window_rows_joins_and_calls() {
    let window = |body: &str| {
        format!(
            "fn need_window(s: &Slots<u64, 8>) -> result: unit pure contract {{
  requires forall small(k in 0_u64..s^.len): s^[k] < 4_u64;
}} {{
  return unit;
}}

{}",
            probe(
                "s: &Slots<u64, 8>",
                "writes(s)",
                "  requires s^.len == 3_u64;\n  requires forall low(k in 0_u64..s^.len): s^[k] < 4_u64;",
                body
            )
        )
    };
    let joined = |second: &str| {
        let need_array = "fn need_array(v: &Array<u64, 4>) -> result: unit pure contract {
  requires forall small(k in 0_u64..4_u64): v^[k] < 4_u64;
} {
  return unit;
}

";
        let body = probe(
            "a: &Array<u64, 4>, b: &Array<u64, 4>, given: Bool",
            "pure",
            &format!(
                "  requires forall low(k in 0_u64..4_u64): a^[k] < 4_u64;\n  requires forall other(k in 0_u64..4_u64): b^[k] < {second};"
            ),
            "  let chosen = &a^;\n  if given {\n    set chosen = &b^;\n  }\n  need_array(v: chosen);",
        );
        format!("{need_array}{body}")
    };
    let arm = |value: &str| {
        probe(
            "v: &[u64], given: Bool",
            "writes(v)",
            LOW,
            &format!(
                "  if given {{\n    set v^[1_u64] = {value};\n  }} else {{\n    set v^[2_u64] = 0_u64;\n  }}\n  need(v: &v^[1_u64..3_u64]);"
            ),
        )
    };
    assert_verdicts(&[
        (
            "a small element placed",
            window("  place_back(window: s, value: 1_u64);\n  need_window(s: s);"),
            true,
        ),
        (
            "a large element placed",
            window("  place_back(window: s, value: 9_u64);\n  need_window(s: s);"),
            false,
        ),
        (
            "a large element placed past the slice",
            window("  place_back(window: s, value: 9_u64);\n  need(v: &s^[0_u64..3_u64]);"),
            true,
        ),
        (
            "a large element placed in the slice",
            window("  place_back(window: s, value: 9_u64);\n  need(v: &s^[1_u64..4_u64]);"),
            false,
        ),
        (
            "a large element placed and taken",
            window(
                "  place_back(window: s, value: 9_u64);\n  let gone = take_back(window: s);\n  need_window(s: s);",
            ),
            true,
        ),
        ("a joined reference, both small", joined("3_u64"), true),
        ("a joined reference, one large", joined("9_u64"), false),
        ("each arm writes a small value", arm("2_u64"), true),
        ("one arm writes a large value", arm("9_u64"), false),
        (
            "the second of two calls",
            probe(
                "v: &[u64]",
                "writes(v)",
                LOW,
                "  need(v: v);\n  set v^[0_u64] = 9_u64;\n  need(v: v);",
            ),
            false,
        ),
        (
            "two calls, the write after both",
            probe(
                "v: &[u64]",
                "writes(v)",
                LOW,
                "  need(v: v);\n  need(v: v);\n  set v^[0_u64] = 9_u64;",
            ),
            true,
        ),
    ]);
}

/// [MSR-3, REL-6] A function's own range postcondition reads a parameter at
/// the value the caller passed and an `entry` read at the entry version.
#[test]
fn an_own_range_postcondition_reads_each_version_the_contract_names() {
    let made = |body: &str| {
        format!(
            "fn probe(n: u64) -> result: Array<u64, 4> pure contract {{
  ensures forall same(k in 0_u64..4_u64): result[k] == n;
}} {{
{body}
}}
"
        )
    };
    let kept = |body: &str| {
        probe(
            "a: &Array<u64, 4>",
            "writes(a)",
            "  ensures forall same(k in 0_u64..4_u64): a^[k] == entry(a)^[k];",
            body,
        )
    };
    assert_verdicts(&[
        (
            "filled with the passed value",
            made(
                "  let cells = array_filled::<u64, 4>(value: n);\n  set n = 0_u64;\n  return cells;",
            ),
            true,
        ),
        (
            "filled with the changed value",
            made(
                "  set n = 0_u64;\n  let cells = array_filled::<u64, 4>(value: n);\n  return cells;",
            ),
            false,
        ),
        (
            "one element replaced by another",
            kept("  set a^[0_u64] = a^[1_u64];"),
            false,
        ),
        (
            "one element saved and restored",
            kept("  let saved = a^[0_u64];\n  set a^[0_u64] = 9_u64;\n  set a^[0_u64] = saved;"),
            true,
        ),
    ]);
}

/// [REL-4, REL-3] A read in a range end of the function's own requirement
/// is owed defined after the requirements before it, whether a
/// written or a range clause bounds it.
#[test]
fn a_range_end_s_read_is_owed_by_the_clauses_before_it() {
    let through = |contract: &str| {
        probe(
            "at: &[u64], rows: &[Slots<u8, 8>], v: &[u64]",
            "pure",
            contract,
            "",
        )
    };
    let bounded = "  requires forall valid(i in 0_u64..at^.len): at^[i] < rows^.len;";
    let reads = "  requires forall low(i in 0_u64..at^.len, k in 0_u64..rows^[at^[i]].len) when k < v^.len: v^[k] < 4_u64;";
    let generic = |before: &str| {
        format!(
            "fn probe<const n: u64>(a: &Array<u64, n>, v: &[u64]) -> result: unit pure contract {{
{before}  requires forall low(k in 0_u64..a^[2_u64]) when k < v^.len: v^[k] < 4_u64;
}} {{
  return unit;
}}
"
        )
    };
    assert_verdicts(&[
        (
            "a stored subscript an earlier range clause bounds",
            through(&format!("{bounded}\n{reads}")),
            true,
        ),
        (
            "a stored subscript a later range clause bounds",
            through(&format!("{reads}\n{bounded}")),
            false,
        ),
        ("a stored subscript no clause bounds", through(reads), false),
        (
            "an element of an array of generic length",
            generic("  requires 2_u64 < n;\n"),
            true,
        ),
        (
            "an element past an array of generic length",
            generic(""),
            false,
        ),
    ]);
}

/// [DER-1 step 3] A bound is strict past each value a set of disequalities
/// or a match's other arms exclude in turn, at either end, for a signed type
/// and between two values, and the bound a join keeps is that one. Both
/// sums need two joins, so no single join's cases prove them.
#[test]
fn a_bound_is_strict_past_each_excluded_end_in_turn() {
    let sum = |head: &str, contract: &str, pick: &dyn Fn(&str, &str) -> String, claim: &str| {
        let body = format!(
            "  let left = 6_u64;\n  let right = 6_u64;\n{}{}  let total = left + right;\n  at_least(n: total, least: {claim});",
            pick("left", "x"),
            pick("right", "y")
        );
        probe(head, "pure", contract, &body)
    };
    let two = "  requires x <= 100_u64;\n  requires y <= 100_u64;\n  requires 4_u64 <= x;\n  requires 4_u64 <= y;";
    let tested = |target: &str, value: &str| {
        format!(
            "  if {value} != 4_u64 {{\n    if {value} != 5_u64 {{\n      set {target} = {value};\n    }}\n  }}\n"
        )
    };
    let matched = |target: &str, value: &str| {
        format!(
            "  match {value} {{\n    4_u64 => {{\n    }}\n    5_u64 => {{\n    }}\n    else => {{\n      set {target} = {value};\n    }}\n  }}\n"
        )
    };
    let head = "x: u64, y: u64";
    assert_verdicts(&[
        ("two disequalities", sum(head, two, &tested, "12_u64"), true),
        (
            "two disequalities, one more claimed",
            sum(head, two, &tested, "13_u64"),
            false,
        ),
        (
            "a match's other arm",
            sum(head, two, &matched, "12_u64"),
            true,
        ),
        (
            "a match's other arm, one more claimed",
            sum(head, two, &matched, "13_u64"),
            false,
        ),
        (
            "a gap below the end",
            sum(
                head,
                two,
                &|target, value| tested(target, value).replace("!= 4_u64", "!= 6_u64"),
                "12_u64",
            ),
            false,
        ),
    ]);
}

/// [STATE-4] A join bounds a length below a subscript that its inputs
/// change, and never by more than they give.
#[test]
fn a_join_bounds_the_length_of_one_row() {
    let row = |change: &str, least: &str| {
        probe(
            "rows: &Array<Slots<u8, 8>, 2>, i: u64, one: Bool, two: Bool",
            "writes(rows)",
            "  requires i < 2_u64;\n  requires rows^[i].len == 3_u64;",
            &format!(
                "  if one {{\n    {change}\n  }}\n  if two {{\n    {change}\n  }}\n  let count = rows^[i].len;\n  at_least(n: count, least: {least});"
            ),
        )
    };
    let place = "place_back(window: &rows^[i], value: 7_u8);";
    let take = "let gone = take_back(window: &rows^[i]);";
    assert_verdicts(&[
        ("a row that may grow", row(place, "3_u64"), true),
        ("a row that may not grow", row(place, "4_u64"), false),
        ("a row that may shrink twice", row(take, "1_u64"), true),
        (
            "a row that may shrink twice, one more claimed",
            row(take, "2_u64"),
            false,
        ),
    ]);
}

/// The value of `field` in a printed rejection.
fn field<'t>(text: &'t str, field: &str) -> &'t str {
    let start = text
        .find(&format!("\n  {field}: "))
        .unwrap_or_else(|| panic!("no {field}: {text}"))
        + field.len()
        + 5;
    text[start..].lines().next().unwrap_or_default()
}

/// The text of the REL-6 rejection of `items`.
fn refused(items: &str) -> String {
    let failure =
        judge(&format!("{items}{MAIN}")).expect_err("the range requirement is not derived");
    assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
    failure.to_string()
}

/// [REL-3, MSR-6] The callee's const generic is no name of the caller: the
/// instance states the constant the call gives it, as it states the
/// arguments. Here the caller has a parameter of the same name, which the
/// callee's clause does not mean.
#[test]
fn a_range_requirement_s_instance_names_no_const_generic_of_the_callee() {
    let text = refused(
        "fn need<const m: u64>(v: &Array<u64, m>) -> result: unit pure contract {
  requires forall small(k in 0_u64..m): v^[k] < 4_u64;
} {
  return unit;
}

fn relay(v: &Array<u64, 8>, m: u64) -> result: unit pure contract {
  requires forall held(k in 0_u64..0_u64): v^[k] < 4_u64;
} {
  need::<8>(v: v);
  return unit;
}
",
    );
    for name in ["instance", "atom", "mechanical_fix"] {
        assert!(!field(&text, name).contains("..m)"), "{name}: {text}");
    }
}

/// [REL-3] A loop header invariant reads the bindings live before the loop
/// and the loop's binder, so no invariant of the enclosing loop can state a
/// clause over a binding of its body, and the repair offers none.
#[test]
fn a_range_requirement_over_a_loop_s_own_binding_offers_no_loop_invariant() {
    let text = refused(
        "fn need(v: &Array<u64, 4>) -> result: unit pure contract {
  requires forall small(k in 0_u64..4_u64): v^[k] < 4_u64;
} {
  return unit;
}

fn relay(limit: u64) -> result: unit pure {
  for (i in 0_u64..limit) {
    let cells = array_filled::<u64, 4>(value: i);
    need(v: &cells);
  }
  return unit;
}
",
    );
    assert!(
        !field(&text, "mechanical_fix").contains("add an invariant"),
        "{text}"
    );
    let text = refused(
        "fn need(v: &Array<u64, 4>) -> result: unit pure contract {
  requires forall small(k in 0_u64..4_u64): v^[k] < 4_u64;
} {
  return unit;
}

fn relay(cells: &Array<u64, 4>, limit: u64) -> result: unit writes(cells) {
  for (i in 0_u64..limit) {
    set cells^[0_u64] = 1_u64;
    need(v: cells);
  }
  return unit;
}
",
    );
    assert!(
        field(&text, "mechanical_fix").contains("add an invariant"),
        "{text}"
    );
}

/// [DER-1, STATE-4] The premises of a range requirement over slices joins
/// chose are tried, and each case of a join's choice gives its slice's
/// length, so no invariant need state one: for one slice passed twice, for
/// two slices and for a slice two joins chose. A longer slice in one arm, or
/// elements one arm leaves unbounded, still reject.
#[test]
fn a_range_requirement_reads_the_lengths_joins_chose() {
    let program = |known: &str, second: &str, again: &str, call: &str| {
        format!(
            "fn close(a: &[u64], b: &[u64]) -> result: unit pure contract {{
  requires forall near(i in 0_u64..a^.len, j in 0_u64..b^.len): a^[i] < b^[j] + 4_u64;
}} {{
  return unit;
}}

fn probe(v: &[u64], given: Bool, more: Bool) -> result: unit pure contract {{
  requires v^.len == 5_u64;
  requires forall low(k in 0_u64..{known}): v^[k] < 4_u64;
}} {{
  let part = &v^[0_u64..2_u64];
  let other = &v^[2_u64..4_u64];
  if given {{
    set part = &v^[{second}];
    set other = &v^[0_u64..2_u64];
  }}
{again}  {call};
  return unit;
}}
"
        )
    };
    let again = "  if more {\n    set part = &v^[1_u64..3_u64];\n  }\n";
    let (once, both) = ("close(a: part, b: part)", "close(a: part, b: other)");
    assert_verdicts(&[
        (
            "one slice passed twice",
            program("4_u64", "2_u64..4_u64", "", once),
            true,
        ),
        (
            "two slices",
            program("4_u64", "2_u64..4_u64", "", both),
            true,
        ),
        (
            "a slice two joins chose",
            program("4_u64", "2_u64..4_u64", again, both),
            true,
        ),
        (
            "a longer slice in one arm",
            program("4_u64", "2_u64..5_u64", "", both),
            false,
        ),
        (
            "elements of one arm unbounded",
            program("3_u64", "2_u64..4_u64", "", once),
            false,
        ),
    ]);
}

/// [STATE-2, MSR-1] A relation reads a measure as a program does, and the
/// read states that the measure is at most the one its cell names: in a local
/// invariant, a loop's, a requirement, the end of a range, a subscript and a
/// payload.
/// Each window here is one of two that earlier joins chose, so only the bound
/// stated at the relation's own read refutes a choice. Each accepted program
/// stands beside one that asks for one less, or of another window.
#[test]
fn a_relation_s_read_of_a_measure_states_its_bound() {
    let chosen = |callee: &str, window: &str, more: &str, body: &str| {
        format!(
            "{callee}fn probe(a: &{window}, b: &{window}, f1: Bool, f2: Bool, f3: Bool{more} {{
  let r = a;
  if f1 {{
    set r = b;
  }}
  let s = a;
  if f2 {{
    set s = b;
  }}
  let w = r;
  if f3 {{
    set w = s;
  }}
{body}  return unit;
}}
"
        )
    };
    let pure = ") -> result: unit pure";
    // [EFF-5] A function names what its callee's contract reads. These name it
    // in postconditions, which give the body no fact.
    let lengths = "  ensures a^.len <= 18446744073709551615_u64;\n  ensures b^.len <= 18446744073709551615_u64;\n";
    let local = |window: &str, relation: &str| {
        chosen(
            "",
            window,
            pure,
            &format!("  invariant last: {relation};\n"),
        )
    };
    let header = |most: &str| {
        chosen(
            "",
            "Slots<u64, 8>",
            pure,
            &format!(
                "  let n = 0_u64;\n  for (\n    i in 0_u64..2_u64,\n    invariant kept: w^.len <= {most}\n  ) {{\n    set n = i;\n  }}\n"
            ),
        )
    };
    let range = |most: &str| {
        chosen(
            &format!(
                "fn within(w: &Slots<u64, 8>) -> result: unit pure contract {{\n  requires forall small(k in 0_u64..w^.len): k < {most};\n}} {{\n  return unit;\n}}\n\n"
            ),
            "Slots<u64, 8>",
            &format!("{pure} contract {{\n{lengths}}}"),
            "  within(w: w);\n",
        )
    };
    let subscript = |length: &str, earlier: &str| {
        chosen(
            &format!(
                "fn within(w: &Slots<u64, 8>, t: &Array<Slots<u64, 8>, {length}>) -> result: unit pure contract {{\n{earlier}  requires t^[w^.len].len <= 8_u64;\n}} {{\n  return unit;\n}}\n\n"
            ),
            "Slots<u64, 8>",
            &format!(
                ", t: &Array<Slots<u64, 8>, {length}>{pure} contract {{\n{lengths}  ensures forall held(k in 0_u64..0_u64): t^[k].len == 0_u64;\n}}"
            ),
            "  within(w: w, t: t);\n",
        )
    };
    let payload = |most: &str| {
        chosen(
            "enum Held {\n  One(window: Ring<u64, 8>);\n  Nothing();\n}\n\n",
            "Held",
            ") -> result: unit reads(a), reads(b)",
            &format!(
                "  match w^ {{\n    One(window: x) => {{\n      invariant last: x^.head <= {most};\n    }}\n    Nothing() => {{\n    }}\n  }}\n"
            ),
        )
    };
    let held = |name: &str| {
        format!(
            "  ensures forall held_{name}(k in 0_u64..1_u64) when {name}^[0_u64] is One: {name}^[0_u64].One.window.len <= 18446744073709551615_u64;\n"
        )
    };
    let element = |most: &str| {
        chosen(
            &format!(
                "enum Held {{\n  One(window: Slots<u64, 8>);\n  Nothing();\n}}\n\nfn within(hs: &Array<Held, 1>) -> result: unit pure contract {{\n  requires forall small(k in 0_u64..1_u64) when hs^[0_u64] is One: hs^[0_u64].One.window.len <= {most};\n}} {{\n  return unit;\n}}\n\n"
            ),
            "Array<Held, 1>",
            &format!("{pure} contract {{\n{}{}}}", held("a"), held("b")),
            "  within(hs: w);\n",
        )
    };
    assert_verdicts(&[
        ("a head", local("Ring<u64, 8>", "w^.head <= 8_u64"), true),
        (
            "a head, one less",
            local("Ring<u64, 8>", "w^.head <= 7_u64"),
            false,
        ),
        (
            "a capacity known when the program runs",
            local("Slots<u64>", "w^.len <= w^.cap"),
            true,
        ),
        (
            "another window's capacity",
            local("Slots<u64>", "w^.len <= a^.cap"),
            false,
        ),
        (
            "a page count",
            local("Paged<u64>", "w^.pages.len <= w^.len"),
            true,
        ),
        (
            "another storage's length",
            local("Paged<u64>", "w^.pages.len <= a^.len"),
            false,
        ),
        ("a loop's invariant", header("8_u64"), true),
        ("a loop's invariant, one less", header("7_u64"), false),
        ("the end of a range", range("8_u64"), true),
        ("the end of a range, one less", range("7_u64"), false),
        ("a subscript", subscript("9", ""), true),
        (
            "a subscript, one less",
            subscript("8", "  requires w^.len < 8_u64;\n"),
            false,
        ),
        ("a payload's head", payload("8_u64"), true),
        ("a payload's head, one less", payload("7_u64"), false),
        (
            "a length below a payload the clause names",
            element("8_u64"),
            true,
        ),
        (
            "a length below a payload the clause names, one less",
            element("7_u64"),
            false,
        ),
    ]);
}

/// [STATE-5, OWN-7, REF-4] At a loop's header each subscript the loop writes
/// at stands for any offset. The ends of a slice formed before the loop are
/// no subscripts and are the same captured values in the loop, so a write of
/// one field of the slice's elements is apart from a read of another field
/// of them.
#[test]
fn a_loop_s_write_through_a_slice_keeps_its_elements_other_field() {
    let looped = |contract: &str, write: &str| {
        probe(
            "v: &[Cell]",
            "writes(v)",
            contract,
            &format!(
                "  let part = &v^[1_u64..3_u64];\n  for (i in 0_u64..2_u64) {{\n    set {write} = 9_u64;\n  }}\n  need_first(v: part);"
            ),
        )
    };
    let low = "  requires v^.len == 4_u64;\n  requires forall low(k in 0_u64..v^.len): v^[k].first < 4_u64;";
    let one = |write: &str| {
        probe(
            "v: &[Cell]",
            "writes(v)",
            "  requires v^.len == 4_u64;",
            &format!(
                "  let part = &v^[1_u64..3_u64];\n  let before = part^[0_u64].first;\n  for (i in 0_u64..2_u64) {{\n    set {write} = 9_u64;\n  }}\n  let after = part^[0_u64].first;\n  at_least(n: before, least: after);"
            ),
        )
    };
    assert_verdicts(&[
        (
            "the other field, every element",
            looped(low, "part^[i].second"),
            true,
        ),
        (
            "the same field, every element",
            looped(low, "part^[i].first"),
            false,
        ),
        (
            "the other field written through the base, every element",
            looped(low, "v^[i].second"),
            true,
        ),
        (
            "the other field, one element and no range clause",
            one("part^[i].second"),
            true,
        ),
        (
            "the same field, one element and no range clause",
            one("part^[i].first"),
            false,
        ),
        (
            "the other field written through the base, one element",
            one("v^[i].second"),
            true,
        ),
    ]);
}

/// [CALL-6, MSR-3] A callee's range postcondition over a slice gives the
/// caller the slice's elements after the call in terms of what they and
/// another argument's held before it.
#[test]
fn a_callee_s_range_postcondition_over_slices_reads_both_versions() {
    let cut = |relation: &str, change: &str| {
        format!(
            "fn cut(part: &[u64]) -> result: unit writes(part) contract {{
  requires 0_u64 < part^.len;
  ensures forall moved(k in 0_u64..part^.len): {relation};
}} {{
  let first = part^[0_u64];
  if {change} {{
    set part^[0_u64] = 5_u64;
  }}
  return unit;
}}

{}",
            probe(
                "v: &[u64]",
                "writes(v)",
                LOW,
                "  cut(part: &v^[1_u64..3_u64]);\n  need(v: v);"
            )
        )
    };
    let copied = |contract: &str| {
        format!(
            "fn copied(target: &[u64], source: &[u64]) -> result: unit reads(source), writes(target) contract {{
  requires target^.len == source^.len;
  ensures forall same(k in 0_u64..target^.len): target^[k] == source^[k];
}} {{
  let count = target^.len;
  for (
    k in 0_u64..count,
    invariant forall done(q in 0_u64..k): target^[q] == source^[q]
  ) {{
    let value = source^[k];
    set target^[k] = value;
  }}
  return unit;
}}

{}",
            probe("v: &[u64], w: &[u64]", "reads(w), writes(v)", contract, "  copied(target: &v^[1_u64..3_u64], source: &w^[0_u64..2_u64]);\n  need(v: &v^[1_u64..3_u64]);")
        )
    };
    let both = "  requires v^.len == 4_u64;\n  requires w^.len == 4_u64;\n";
    assert_verdicts(&[
        (
            "no element grows",
            cut("part^[k] <= entry(part)^[k]", "first > 5_u64"),
            true,
        ),
        (
            "no element shrinks",
            cut("entry(part)^[k] <= part^[k]", "first < 5_u64"),
            false,
        ),
        (
            "copied from small elements",
            copied(&format!(
                "{both}  requires forall low(k in 0_u64..2_u64): w^[k] < 4_u64;"
            )),
            true,
        ),
        (
            "copied from elements beside the small ones",
            copied(&format!(
                "{both}  requires forall low(k in 1_u64..3_u64): w^[k] < 4_u64;"
            )),
            false,
        ),
    ]);
}

/// [REL-1, REL-4, REF-4] A guard on an element's variant and a subscript
/// another store holds, each read through a slice whose start the subscripts
/// take in.
#[test]
fn a_range_requirement_s_guards_and_inner_subscripts_go_through_slices() {
    let guarded = |body: &str| {
        format!(
            "enum Slot {{
  Empty();
  Full(n: u64);
}}

fn need_full(v: &[Slot]) -> result: unit pure contract {{
  requires forall small(k in 0_u64..v^.len) when v^[k] is Full: v^[k].Full.n < 4_u64;
}} {{
  return unit;
}}

{}",
            probe(
                "v: &[Slot]",
                "writes(v)",
                "  requires v^.len == 4_u64;\n  requires forall low(k in 0_u64..v^.len) when v^[k] is Full: v^[k].Full.n < 4_u64;",
                body
            )
        )
    };
    let inverse = |row: &str, body: &str| {
        format!(
            "fn need_inverse(at: &[u64], order: &[u64], first: u64) -> result: unit pure contract {{
  requires forall inverse(k in 0_u64..order^.len): at^[order^[k]] == k + first;
}} {{
  return unit;
}}

{}",
            probe(
                "at: &[u64], order: &[u64]",
                row,
                "  requires at^.len == 4_u64;\n  requires order^.len == 4_u64;\n  requires forall within(k in 0_u64..order^.len): order^[k] < 4_u64;\n  requires forall inverse(k in 0_u64..order^.len): at^[order^[k]] == k;",
                body
            )
        )
    };
    assert_verdicts(&[
        (
            "a full slot of a small value written",
            guarded("  set v^[0_u64] = Slot::Full(n: 1_u64);\n  need_full(v: v);"),
            true,
        ),
        (
            "a full slot of a large value written",
            guarded("  set v^[0_u64] = Slot::Full(n: 9_u64);\n  need_full(v: v);"),
            false,
        ),
        (
            "a full slot of a large value written before the slice",
            guarded("  set v^[0_u64] = Slot::Full(n: 9_u64);\n  need_full(v: &v^[1_u64..3_u64]);"),
            true,
        ),
        (
            "a slot emptied",
            guarded("  set v^[2_u64] = Slot::Empty();\n  need_full(v: &v^[1_u64..3_u64]);"),
            true,
        ),
        (
            "an inverse of a slice from its start",
            inverse(
                "pure",
                "  need_inverse(at: at, order: &order^[1_u64..3_u64], first: 1_u64);",
            ),
            true,
        ),
        (
            "an inverse of a slice from 0",
            inverse(
                "pure",
                "  need_inverse(at: at, order: &order^[1_u64..3_u64], first: 0_u64);",
            ),
            false,
        ),
        (
            "an inverse after a write of the outer store",
            inverse(
                "writes(at)",
                "  set at^[0_u64] = 9_u64;\n  need_inverse(at: at, order: &order^[1_u64..3_u64], first: 1_u64);",
            ),
            false,
        ),
    ]);
}

/// [MSR-3, CALL-6, REF-4] `P unchanged` as a function's own claim under a
/// guard, and as what a callee leaves its caller, over a slice's elements. A
/// write of one element's field is above no other element [STATE-3].
#[test]
fn an_unchanged_claim_holds_of_the_elements_no_write_reaches() {
    let own = |guard: &str, body: &str| {
        probe(
            "v: &[Cell], i: u64",
            "writes(v)",
            &format!(
                "  requires i < v^.len;\n  ensures forall kept(k in 0_u64..v^.len){guard}: v^[k] unchanged;"
            ),
            body,
        )
    };
    let write = "  set v^[i] = Cell(first: 1_u64, second: 9_u64);";
    let called = |kept: &str, ensures: &str, body: &str| {
        format!(
            "fn put(part: &[Cell], i: u64) -> result: unit writes(part) contract {{
  requires i < part^.len;
  ensures forall kept(k in 0_u64..part^.len) when k != i: {kept};
}} {{
  set part^[i] = Cell(first: 9_u64, second: 9_u64);
  return unit;
}}

{}",
            probe(
                "v: &[Cell]",
                "writes(v)",
                &format!(
                    "  requires v^.len == 4_u64;\n  requires forall low(k in 0_u64..v^.len): v^[k].first < 4_u64;{ensures}"
                ),
                body
            )
        )
    };
    let but = |index: &str| {
        format!("\n  ensures forall kept(k in 0_u64..v^.len) when k != {index}: v^[k] unchanged;")
    };
    let through = "  put(part: &v^[1_u64..3_u64], i: 0_u64);";
    let part = "  let part = &v^[1_u64..3_u64];\n  put(part: part, i: 0_u64);";
    let window = |body: &str| {
        probe(
            "s: &Slots<u64, 8>",
            "writes(s)",
            "  requires s^.len == 3_u64;\n  ensures forall kept(k in 0_u64..s^.len): s^[k] unchanged;",
            body,
        )
    };
    assert_verdicts(&[
        (
            "every element but the written one",
            own(" when k != i", write),
            true,
        ),
        ("every element", own("", write), false),
        (
            "every element but the one whose field is written",
            own(" when k != i", "  set v^[i].second = 9_u64;"),
            true,
        ),
        (
            "every element, the field of one written",
            own("", "  set v^[i].second = 9_u64;"),
            false,
        ),
        (
            "the written element alone, one field of it",
            own(" when k == i", "  set v^[i].second = 9_u64;"),
            false,
        ),
        (
            "every element past the written one",
            own(" when i < k", write),
            true,
        ),
        (
            "every element from the written one on",
            own(" when i <= k", write),
            false,
        ),
        (
            "the slice's written element is the base's second",
            called("part^[k] unchanged", &but("1_u64"), through),
            true,
        ),
        (
            "the slice's written element is not the base's first",
            called("part^[k] unchanged", &but("0_u64"), through),
            false,
        ),
        (
            "the callee's other element",
            called(
                "part^[k].first unchanged",
                "",
                &format!("{part}\n  need_first(v: &part^[1_u64..2_u64]);"),
            ),
            true,
        ),
        (
            "the callee's written element",
            called(
                "part^[k].first unchanged",
                "",
                &format!("{part}\n  need_first(v: &part^[0_u64..1_u64]);"),
            ),
            false,
        ),
        (
            "a slice past the callee's",
            called(
                "part^[k].first unchanged",
                "",
                &format!("{through}\n  need_first(v: &v^[3_u64..4_u64]);"),
            ),
            true,
        ),
        // Elements of two slices are told apart by the slices alone [OWN-7].
        (
            "a slice that overlaps the callee's",
            called(
                "part^[k].first unchanged",
                "",
                &format!("{through}\n  need_first(v: &v^[2_u64..4_u64]);"),
            ),
            false,
        ),
        (
            "a window that lost its last element",
            window("  let gone = take_back(window: s);"),
            true,
        ),
        (
            "a window whose last element was replaced",
            window("  let gone = take_back(window: s);\n  place_back(window: s, value: 9_u64);"),
            false,
        ),
    ]);
}

/// [STATE-5, REL-6] A search whose exits each owe the claim, and a loop that
/// uses up its invariant's range from the front.
#[test]
fn a_loop_s_range_invariant_reaches_its_exits_and_its_calls() {
    let search = |found: &str, zero: &str| {
        format!(
            "fn probe(v: &[u64]) -> result: u64 reads(v) contract {{
  ensures forall before(k in 0_u64..result): v^[k] != 0_u64;
}} {{
  let n = v^.len;
  for (
    i in 0_u64..n,
    invariant forall seen(q in 0_u64..i): v^[q] != 0_u64
  ) {{
    let value = v^[i];
    if value == {zero} {{
      return {found};
    }}
  }}
  return n;
}}
"
        )
    };
    let front = |at: &str| {
        probe(
            "v: &[u64]",
            "writes(v)",
            "  requires v^.len == 4_u64;\n  requires forall low(k in 0_u64..v^.len): v^[k] < 4_u64;",
            &format!(
                "  for (\n    i in 0_u64..3_u64,\n    invariant forall rest(q in i..4_u64): v^[q] < 4_u64\n  ) {{\n    need(v: &v^[i..4_u64]);\n    let next = i + 1_u64;\n    set v^[{at}] = 9_u64;\n  }}\n  need(v: &v^[3_u64..4_u64]);"
            ),
        )
    };
    assert_verdicts(&[
        ("the first zero's index", search("i", "0_u64"), true),
        (
            "the first zero's index and one",
            search("i + 1_u64", "0_u64"),
            false,
        ),
        ("the first one's index", search("i", "1_u64"), false),
        ("each element spoiled after its last use", front("i"), true),
        ("each element spoiled before its use", front("next"), false),
    ]);
}

/// [FN-2, REL-3] A callee's range requirement and a loop's range invariant at
/// a generic function's symbolic instance, and a clause that states nothing
/// at one concrete instance and something at another.
#[test]
fn a_generic_function_s_range_clauses_are_judged_at_each_instance() {
    let same = |from: &str, row: &str, body: &str| {
        format!(
            "fn need_same<T: copy>(v: &[T], value: T) -> result: unit pure contract {{
  requires forall same(k in 0_u64..v^.len): v^[k] == value;
}} {{
  return unit;
}}

fn probe<T: copy>(v: &[T], value: T, other: T) -> result: unit {row} contract {{
  requires v^.len == 4_u64;
  requires forall same(k in {from}..v^.len): v^[k] == value;
}} {{
{body}
  return unit;
}}
"
        )
    };
    let filled = |value: &str| {
        format!(
            "fn probe<T: copy>(v: &[T], value: T, other: T) -> result: unit writes(v) contract {{
  ensures forall same(k in 0_u64..v^.len): v^[k] == value;
}} {{
  let n = v^.len;
  for (
    i in 0_u64..n,
    invariant forall done(q in 0_u64..i): v^[q] == value
  ) {{
    set v^[i] = {value};
  }}
  return unit;
}}
"
        )
    };
    let ordered = |element: &str, head: &str, limit: &str| {
        format!(
            "fn need_below<T: copy>(v: &[T], limit: T) -> result: unit pure contract {{
  requires forall below(k in 0_u64..v^.len): v^[k] < limit;
}} {{
  return unit;
}}

{}",
            probe(
                &format!("v: &[{element}], limit: {element}"),
                "pure",
                head,
                &format!("  need_below::<{element}>(v: v, limit: {limit});")
            )
        )
    };
    let below = "  requires forall low(k in 0_u64..v^.len): v^[k] < 4_u64;";
    let call = "  need_same::<T>(v: v, value: value);";
    assert_verdicts(&[
        (
            "a symbolic requirement passed on",
            same("0_u64", "pure", call),
            true,
        ),
        (
            "a symbolic requirement, the first element not covered",
            same("1_u64", "pure", call),
            false,
        ),
        (
            "a symbolic requirement of the slice covered",
            same(
                "1_u64",
                "pure",
                "  need_same::<T>(v: &v^[1_u64..4_u64], value: value);",
            ),
            true,
        ),
        (
            "a symbolic requirement after a write",
            same(
                "0_u64",
                "writes(v)",
                &format!("  set v^[2_u64] = other;\n{call}"),
            ),
            false,
        ),
        ("a symbolic invariant", filled("value"), true),
        (
            "a symbolic invariant of another value",
            filled("other"),
            false,
        ),
        (
            "an order at an integer, derived",
            ordered("u64", below, "5_u64"),
            true,
        ),
        (
            "an order at an integer, not derived",
            ordered("u64", below, "3_u64"),
            false,
        ),
        (
            "an order at a struct states nothing",
            ordered("Cell", "", "limit"),
            true,
        ),
    ]);
}

/// [REF-1, REL-6, STATE-2] A write through a slice two arms bind apart may be
/// either's, a slice reads the elements its own arm gives, and a range's end
/// is the parameter's value at entry, whatever is assigned to it later.
#[test]
fn a_range_requirement_reads_joined_slices_and_changed_ends() {
    let joined = |low: &str, row: &str, body: &str| {
        probe(
            "v: &[u64], given: Bool",
            row,
            &format!(
                "  requires v^.len == 4_u64;\n  requires forall low(k in 0_u64..{low}): v^[k] < 4_u64;"
            ),
            &format!(
                "  let part = &v^[0_u64..2_u64];\n  if given {{\n    set part = &v^[2_u64..4_u64];\n  }}\n{body}"
            ),
        )
    };
    let ended = |row: &str, body: &str| {
        probe(
            "v: &[u64], n: u64",
            row,
            "  requires n <= v^.len;\n  requires forall low(k in 0_u64..n): v^[k] < 4_u64;",
            body,
        )
    };
    let excluded = |most: &str| {
        probe(
            "x: u64",
            "pure",
            &format!("  requires 4_u64 <= x;\n  requires x <= {most};"),
            "  match x {\n    4_u64 => {\n    }\n    5_u64 => {\n    }\n    else => {\n      at_least(n: 0_u64, least: 1_u64);\n    }\n  }",
        )
    };
    // A join bounds a measure where an input reads it [STATE-4], and neither
    // does, so the source states the length both slices have.
    let stated = "  invariant two: part^.len == 2_u64;\n  need(v: part);";
    assert_verdicts(&[
        (
            "either slice, both small",
            joined("4_u64", "pure", stated),
            true,
        ),
        (
            "either slice, one not known small",
            joined("2_u64", "pure", stated),
            false,
        ),
        (
            "a write through either, the first read",
            joined(
                "4_u64",
                "writes(v)",
                "  set part^[0_u64] = 9_u64;\n  need(v: &v^[0_u64..1_u64]);",
            ),
            false,
        ),
        (
            "a write through either, the second read",
            joined(
                "4_u64",
                "writes(v)",
                "  set part^[0_u64] = 9_u64;\n  need(v: &v^[2_u64..3_u64]);",
            ),
            false,
        ),
        (
            "the end as passed",
            ended("pure", "  need(v: &v^[0_u64..n]);"),
            true,
        ),
        (
            "the end as changed",
            ended(
                "reads(v.len)",
                "  set n = v^.len;\n  need(v: &v^[0_u64..n]);",
            ),
            false,
        ),
        ("no value is left", excluded("5_u64"), true),
        ("one value is left", excluded("6_u64"), false),
    ]);
}

/// [STATE-3, REF-4] An array written whole through a reference two arms bind
/// apart is read back through it, element by element and through a slice: the
/// requirement holds of the elements the written array has.
#[test]
fn a_range_requirement_reads_back_an_array_written_through_a_joined_reference() {
    let written = |limit: &str, body: &str| {
        let head = probe(
            "a: &Array<u64, 4>, b: &Array<u64, 4>, w: Array<u64, 4>, given: Bool",
            "writes(a), writes(b)",
            &format!("  requires forall low(k in 0_u64..4_u64): w[k] < {limit};"),
            &format!(
                "  let chosen = &a^;\n  if given {{\n    set chosen = &b^;\n  }}\n  set chosen^ = w;\n{body}"
            ),
        );
        format!(
            "fn need_array(v: &Array<u64, 4>) -> result: unit pure contract {{
  requires forall small(k in 0_u64..4_u64): v^[k] < 4_u64;
}} {{
  return unit;
}}

{head}"
        )
    };
    let slice = "  need(v: &chosen^[1_u64..3_u64]);";
    assert_verdicts(&[
        (
            "the array read back, small",
            written("4_u64", "  need_array(v: chosen);"),
            true,
        ),
        (
            "the array read back, one value too large",
            written("5_u64", "  need_array(v: chosen);"),
            false,
        ),
        ("a slice of it, small", written("4_u64", slice), true),
        (
            "a slice of it, one value too large",
            written("5_u64", slice),
            false,
        ),
        (
            "a slice after a write beside it",
            written("4_u64", &format!("  set chosen^[3_u64] = 9_u64;\n{slice}")),
            true,
        ),
        (
            "a slice after a write inside it",
            written("4_u64", &format!("  set chosen^[2_u64] = 9_u64;\n{slice}")),
            false,
        ),
    ]);
}

/// [STATE-3, OP-17, REF-4] `split_off` keeps the elements below its index,
/// read through a slice of the source as well as directly.
#[test]
fn a_range_requirement_of_a_slice_keeps_the_elements_a_split_leaves() {
    let split = |known: &str| {
        probe(
            "s: &Slots<u64, 8>, d: &Slots<u64, 8>",
            "writes(s), writes(d)",
            &format!(
                "  requires s^.len == 3_u64;\n  requires d^.len == 0_u64;\n  requires forall low(k in 0_u64..{known}): s^[k] < 4_u64;"
            ),
            "  split_off(source: s, index: 2_u64, destination: d);\n  need(v: &s^[0_u64..2_u64]);",
        )
    };
    assert_verdicts(&[
        ("both elements left are small", split("2_u64"), true),
        ("one element left is not known small", split("1_u64"), false),
    ]);
}

/// [STATE-3] A whole element copied after a write of one field, or of one
/// inner element, holds the written value where the subscripts agree and what
/// it held before elsewhere.
#[test]
fn a_whole_element_read_past_a_field_s_write_holds_what_was_written() {
    let two = |more: &str, body: &str| {
        probe(
            "v: &[Cell], i: u64, j: u64",
            "writes(v)",
            &format!(
                "  requires i < v^.len;\n  requires j < v^.len;\n  requires forall low(k in 0_u64..v^.len): v^[k].first < 4_u64;{more}"
            ),
            body,
        )
    };
    let apart = "\n  requires i != j;";
    let copied =
        "  set v^[i].first = 9_u64;\n  let c = v^[j];\n  at_least(n: 3_u64, least: c.first);";
    let row = |index: &str| {
        probe(
            "m: &[Array<u64, 4>], i: u64, j: u64",
            "writes(m)",
            "  requires i < m^.len;\n  requires j < m^.len;\n  requires forall low(a in 0_u64..m^.len, b in 0_u64..4_u64): m^[a][b] < 4_u64;",
            &format!(
                "  set m^[i][0_u64] = 9_u64;\n  let r = m^[j];\n  at_least(n: 3_u64, least: r[{index}]);"
            ),
        )
    };
    let moved = |body: &str| {
        probe(
            "v: &[Cell]",
            "writes(v)",
            "  requires v^.len == 4_u64;\n  requires forall low(k in 0_u64..v^.len): v^[k].first < 4_u64;",
            body,
        )
    };
    let back = |slice: &str| {
        moved(&format!(
            "  set v^[0_u64].first = 9_u64;\n  let c = v^[0_u64];\n  set v^[1_u64] = c;\n  need_first(v: {slice});"
        ))
    };
    let kept = |guard: &str| {
        probe(
            "v: &[Cell], i: u64, j: u64",
            "writes(v)",
            &format!(
                "  requires i < v^.len;\n  requires j < v^.len;\n  ensures forall kept(k in 0_u64..v^.len) when {guard}: v^[k] unchanged;"
            ),
            "  set v^[i].first = 9_u64;\n  set v^[j].second = 9_u64;",
        )
    };
    let shifted = |spoil: &str| {
        moved(&format!(
            "  for (\n    i in 0_u64..3_u64,\n    invariant forall still(q in 0_u64..4_u64): v^[q].first < 4_u64\n  ) {{\n    let next = i + 1_u64;\n    let c = v^[next];\n    set v^[i] = c;\n{spoil}  }}\n  need_first(v: v);"
        ))
    };
    let looped = |claim: &str| {
        probe(
            "v: &[Cell]",
            "writes(v)",
            &format!("  ensures forall kept(k in 0_u64..v^.len): {claim} unchanged;"),
            "  let n = v^.len;\n  for (i in 0_u64..n) {\n    set v^[i].second = 9_u64;\n  }",
        )
    };
    assert_verdicts(&[
        ("the copy of another element", two(apart, copied), true),
        (
            "the copy of an element that may be the written one",
            two("", copied),
            false,
        ),
        (
            "the copy made before the write",
            two(
                "",
                "  let c = v^[j];\n  set v^[i].first = 9_u64;\n  at_least(n: 3_u64, least: c.first);",
            ),
            true,
        ),
        (
            "the copy's other field",
            two(
                "",
                "  set v^[i].second = 9_u64;\n  let c = v^[j];\n  at_least(n: 3_u64, least: c.first);",
            ),
            true,
        ),
        ("a copied row beside the written slot", row("1_u64"), true),
        ("a copied row at the written slot", row("0_u64"), false),
        (
            "a written element copied into the slice",
            back("&v^[1_u64..2_u64]"),
            false,
        ),
        (
            "a written element copied before the slice",
            back("&v^[2_u64..4_u64]"),
            true,
        ),
        (
            "the elements beside both written ones",
            kept("k != i, k != j"),
            true,
        ),
        (
            "the elements beside one of two written ones",
            kept("k != i"),
            false,
        ),
        ("elements moved down in a loop", shifted(""), true),
        (
            "elements moved down and one spoiled",
            shifted("    set v^[next].first = 9_u64;\n"),
            false,
        ),
        (
            "the field a loop does not write",
            looped("v^[k].first"),
            true,
        ),
        (
            "the elements whose field a loop writes",
            looped("v^[k]"),
            false,
        ),
    ]);
}

/// [OP-17, OP-10, REF-4] `swap`, `insert_at`, `remove_at` and `append` leave
/// each element where the row's Result value cell says, seen through a slice.
#[test]
fn a_range_requirement_of_a_slice_follows_the_elements_a_row_moves() {
    // `swap` takes no copyable place [OP-11], so the elements are windows.
    let swapped = |slice: &str| {
        format!(
            "fn need_long(rows: &[Slots<u8, 8>]) -> result: unit pure contract {{
  requires forall long(k in 0_u64..rows^.len): 1_u64 <= rows^[k].len;
}} {{
  return unit;
}}

{}",
            probe(
                "rows: &[Slots<u8, 8>]",
                "writes(rows)",
                "  requires rows^.len == 4_u64;\n  requires forall one(k in 0_u64..3_u64): rows^[k].len == 1_u64;",
                &format!(
                    "  swap(first: &rows^[0_u64], second: &rows^[3_u64]);\n  need_long(rows: &rows^[{slice}]);"
                )
            )
        )
    };
    let window = |known: &str, body: &str| {
        probe(
            "s: &Slots<u64, 8>, i: u64",
            "writes(s)",
            &format!(
                "  requires s^.len == 3_u64;\n  requires i <= 3_u64;\n  requires forall low(k in 0_u64..3_u64){known}: s^[k] < 4_u64;"
            ),
            body,
        )
    };
    let insert = |at: &str, value: &str, slice: &str| {
        window(
            "",
            &format!(
                "  insert_at(window: s, index: {at}, value: {value});\n  need(v: &s^[{slice}]);"
            ),
        )
    };
    let remove = |unknown: &str| {
        window(
            &format!(" when k != {unknown}"),
            "  let gone = remove_at(window: s, index: 1_u64);\n  need(v: &s^[0_u64..2_u64]);",
        )
    };
    // The prelude's `append` bounds the length from below, so a slice past
    // the destination's own elements stands under a test of it.
    let append = |known: &str, slice: &str, most: &str| {
        probe(
            "d: &Slots<u64, 8>, s: &Slots<u64, 8>",
            "writes(d), writes(s)",
            &format!(
                "  requires d^.len == 3_u64;\n  requires s^.len <= 2_u64;\n  requires forall low(k in 0_u64..{known}): d^[k] < 4_u64;"
            ),
            &format!(
                "  append(destination: d, source: s);\n  let n = d^.len;\n  if {most} <= n {{\n    need(v: &d^[{slice}]);\n  }}"
            ),
        )
    };
    assert_verdicts(&[
        ("the long end swapped in", swapped("1_u64..4_u64"), true),
        ("the unknown end swapped in", swapped("0_u64..2_u64"), false),
        (
            "before the inserted element",
            insert("1_u64", "9_u64", "0_u64..1_u64"),
            true,
        ),
        (
            "at the inserted element",
            insert("1_u64", "9_u64", "1_u64..3_u64"),
            false,
        ),
        (
            "past the inserted element",
            insert("1_u64", "9_u64", "2_u64..4_u64"),
            true,
        ),
        (
            "a small element inserted anywhere",
            insert("i", "1_u64", "0_u64..4_u64"),
            true,
        ),
        (
            "a large element inserted anywhere",
            insert("i", "9_u64", "0_u64..4_u64"),
            false,
        ),
        ("the unknown element removed", remove("1_u64"), true),
        ("an unknown element moved down", remove("2_u64"), false),
        (
            "the destination's own elements",
            append("3_u64", "0_u64..3_u64", "4_u64"),
            true,
        ),
        (
            "the destination's own elements, one unknown",
            append("2_u64", "0_u64..3_u64", "4_u64"),
            false,
        ),
        (
            "an element appended",
            append("3_u64", "2_u64..4_u64", "4_u64"),
            false,
        ),
    ]);
}

/// [CALL-6, REL-6] A routed range postcondition is owed where its variant is
/// returned and taken in the arm that selects it alone.
#[test]
fn a_routed_range_postcondition_is_owed_and_taken_on_its_route() {
    let find = |name: &str, past: &str| {
        format!(
            "fn {name}(v: &[u64]) -> result: Option<u64> reads(v) contract {{
  ensures when Some(value: at): at <= v^.len;
  ensures when Some(value: at): forall before(k in 0_u64..at): v^[k] != 0_u64;
}} {{
  let n = v^.len;
  for (
    i in 0_u64..n,
    invariant forall seen(q in 0_u64..i): v^[q] != 0_u64
  ) {{
    let value = v^[i];
    if value == 0_u64 {{
      let found = i + {past};
      return Some<u64>(value: found);
    }}
  }}
  return None<u64>();
}}
"
        )
    };
    let taken = |row: &str, none: &str, some: &str| {
        format!(
            "fn need_nonzero(v: &[u64]) -> result: unit pure contract {{
  requires forall nonzero(k in 0_u64..v^.len): v^[k] != 0_u64;
}} {{
  return unit;
}}

{}
{}",
            find("find", "0_u64"),
            probe(
                "v: &[u64]",
                row,
                "  requires 1_u64 <= v^.len;",
                &format!(
                    "  match find(v: v) {{\n    None() => {{\n{none}    }}\n    Some(value: at) => {{\n{some}    }}\n  }}"
                )
            )
        )
    };
    let use_it = "      need_nonzero(v: &v^[0_u64..at]);\n";
    assert_verdicts(&[
        (
            "the first zero's index in Some",
            find("probe", "0_u64"),
            true,
        ),
        (
            "one past the first zero in Some",
            find("probe", "1_u64"),
            false,
        ),
        ("the fact in its arm", taken("reads(v)", "", use_it), true),
        (
            "no fact in the other arm",
            taken("reads(v)", "      need_nonzero(v: v);\n", ""),
            false,
        ),
        (
            "the fact after a write",
            taken(
                "writes(v)",
                "",
                &format!("      set v^[0_u64] = 0_u64;\n{use_it}"),
            ),
            false,
        ),
    ]);
}

/// [REL-3, CALL-6, REF-4] A function that calls itself on the slice past its
/// first element owes the call its own requirement and takes its own
/// postcondition of that slice only.
#[test]
fn a_range_clause_of_a_function_that_calls_itself_on_a_slice() {
    let fill = |first: &str, rest: &str| {
        format!(
            "fn probe(v: &[u64]) -> result: unit writes(v) contract {{
  ensures forall ones(k in 0_u64..v^.len): v^[k] == 1_u64;
}} {{
  let n = v^.len;
  if n != 0_u64 {{
    set v^[0_u64] = {first};
    probe(v: &v^[1_u64..{rest}]);
  }}
  return unit;
}}
"
        )
    };
    let walk = |spoil: &str| {
        format!(
            "fn probe(v: &[u64]) -> result: unit writes(v) contract {{
  requires forall low(k in 0_u64..v^.len): v^[k] < 4_u64;
}} {{
  let n = v^.len;
  if n > 1_u64 {{
    set v^[{spoil}] = 9_u64;
    probe(v: &v^[1_u64..n]);
  }}
  return unit;
}}
"
        )
    };
    assert_verdicts(&[
        ("each element filled", fill("1_u64", "n"), true),
        ("the first element filled with another value", fill("2_u64", "n"), false),
        ("the last element not filled", fill("1_u64", "n - 1_u64").replace("    probe(v: &v^[1_u64..n - 1_u64]);", "    let last = n - 1_u64;\n    if 1_u64 <= last {\n      probe(v: &v^[1_u64..last]);\n    }"), false),
        ("the element behind the slice spoiled", walk("0_u64"), true),
        ("an element of the slice spoiled", walk("1_u64"), false),
    ]);
}
