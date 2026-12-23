//! [REL-3, REL-4, REL-6] Range clauses the new checker decides under the
//! draft's rules, over the storage a slice, a write, a call, a join and a
//! window row leave. Each program's expected verdict is read off the draft:
//! [REF-4] says which element of its base a slice's element is, [OWN-7] which
//! written places a read meets, [STATE-3] what a write leaves, [MSR-3] the
//! version a contract reads and [REL-4] which reads owe their definedness.
//! Each accepted program stands beside one that breaks the one fact it rests
//! on.

use super::{MAIN, judge};
use crate::RuleSet;
use crate::semantic::draft_decisions::{Decision, decisions};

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
    let contract = if contract.is_empty() { String::new() } else { format!(" contract {{\n{contract}\n}}") };
    let body = if body.is_empty() { String::new() } else { format!("{body}\n") };
    format!("fn probe({head}) -> result: unit {row}{contract} {{\n{body}  return unit;\n}}\n")
}

/// Judges each `(name, items, accepted)` under the draft's rules and fails
/// with every program whose verdict, cited rule or decider is not the
/// expected one: `probe` is decided by the new checker, and a rejection is
/// of an underived relation [REL-6].
fn assert_verdicts(programs: &[(&str, String, bool)]) {
    let mut wrong = Vec::new();
    for (name, items, accepted) in programs {
        let source = format!("{NEED}{items}{MAIN}");
        let (verdict, made) = decisions(|| judge(&source, RuleSet::Draft));
        let made = made.iter().filter(|(function, _)| function.starts_with("probe")).map(|(_, made)| made).collect::<Vec<_>>();
        let decided = !made.is_empty() && made.iter().all(|made| **made == Decision::Decided { accepted: *accepted });
        let rule = verdict.as_ref().err().map(|failure| failure.rule_id());
        let expected = if *accepted { None } else { Some(Some("REL-6")) };
        if !decided || rule != expected {
            let text = verdict.err().map_or_else(String::new, |failure| failure.to_string());
            wrong.push(format!("== {name}: expected {}, {made:?}\n{text}", if *accepted { "accepted" } else { "REL-6" }));
        }
    }
    assert!(wrong.is_empty(), "{} of {}:\n{}", wrong.len(), programs.len(), wrong.join("\n"));
}

const LOW: &str = "  requires v^.len == 4_u64;\n  requires forall low(k in 0_u64..v^.len): v^[k] < 4_u64;";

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
        ("a write through an overlapping slice", v(LOW, "  let part = &v^[1_u64..3_u64];\n  let other = &v^[2_u64..4_u64];\n  set other^[0_u64] = 9_u64;\n  need(v: part);"), false),
        ("a write through a slice beside it", v(LOW, "  let part = &v^[1_u64..3_u64];\n  let other = &v^[3_u64..4_u64];\n  set other^[0_u64] = 9_u64;\n  need(v: part);"), true),
        ("a write of the base inside", v(LOW, "  let part = &v^[1_u64..3_u64];\n  set v^[2_u64] = 9_u64;\n  need(v: part);"), false),
        ("a write of the base outside", v(LOW, "  let part = &v^[1_u64..3_u64];\n  set v^[3_u64] = 9_u64;\n  need(v: part);"), true),
        ("symbolic ends, covered", probe(ends, "pure", within, "  need(v: &v^[i..j]);"), true),
        ("symbolic ends, one short", probe(ends, "pure", &format!("  requires h == i + 1_u64;\n{}", within.replace("in i..j", "in h..j")), "  need(v: &v^[i..j]);"), false),
        ("a write at the slice's symbolic start", at(&format!("{within}\n  requires i < j;"), "  set v^[i] = 9_u64;\n  need(v: &v^[i..j]);"), false),
        ("the slice past a write at its symbolic start", at(&format!("{within}\n  requires i < j;"), "  set v^[i] = 9_u64;\n  let next = i + 1_u64;\n  need(v: &v^[next..j]);"), true),
        ("ends captured before the variable changes", read("  requires v^.len == 4_u64;\n  requires forall low(k in 1_u64..v^.len): v^[k] < 4_u64;", "  let lo = 0_u64;\n  let part = &v^[lo..2_u64];\n  set lo = 1_u64;\n  need(v: part);"), false),
        ("ends captured, covered", read("  requires v^.len == 4_u64;\n  requires forall low(k in 0_u64..2_u64): v^[k] < 4_u64;", "  let lo = 0_u64;\n  let part = &v^[lo..2_u64];\n  set lo = 1_u64;\n  need(v: part);"), true),
        ("a callee fills the middle with a small value", filled("1_u64", LOW, "  fill(part: &v^[1_u64..3_u64]);\n  need(v: v);"), true),
        ("a callee fills the middle with a large value", filled("9_u64", LOW, "  fill(part: &v^[1_u64..3_u64]);\n  need(v: v);"), false),
        ("a filled slice says nothing of its base's rest", filled("1_u64", "  requires v^.len == 4_u64;", "  fill(part: &v^[1_u64..4_u64]);\n  need(v: v);"), false),
        ("a filled slice seen through another", filled("1_u64", "  requires v^.len == 4_u64;", "  fill(part: &v^[1_u64..4_u64]);\n  need(v: &v^[2_u64..4_u64]);"), true),
    ]);
}

/// [REF-4, REL-1] Two bound variables, rows of a slice, a field below a slice
/// a loop writes and a length below a slice.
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
            probe("v: &[u64]", row, "  requires v^.len == 4_u64;\n  requires forall up(a in 0_u64..v^.len, b in a..v^.len): v^[a] <= v^[b];", body)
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
            probe("m: &[Array<u64, 4>]", "pure", &format!("  requires m^.len == 4_u64;\n  requires forall low(a in {bound}..m^.len, b in 0_u64..4_u64): m^[a][b] < 4_u64;"), "  need_rows(m: &m^[1_u64..3_u64]);")
        )
    };
    let field = |field: &str| {
        probe(
            "v: &[Cell]",
            "writes(v)",
            "  requires v^.len == 4_u64;\n  requires forall low(k in 0_u64..v^.len): v^[k].first < 4_u64;",
            &format!("  let part = &v^[1_u64..3_u64];\n  for (i in 0_u64..2_u64) {{\n    set part^[i].{field} = 9_u64;\n  }}\n  need_first(v: part);"),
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
            probe("rows: &[Slots<u8, 8>]", "writes(rows)", "  requires rows^.len == 4_u64;\n  requires forall one(k in 0_u64..rows^.len): rows^[k].len == 1_u64;", &format!("  {row}\n  need_lengths(rows: &rows^[1_u64..3_u64]);"))
        )
    };
    assert_verdicts(&[
        ("a slice of a sorted run", sorted("pure", "  need_sorted(v: &v^[1_u64..3_u64]);"), true),
        ("a slice of a sorted run after a write", sorted("writes(v)", "  set v^[2_u64] = 0_u64;\n  need_sorted(v: &v^[1_u64..3_u64]);"), false),
        ("rows of a slice", rows("1_u64"), true),
        ("rows of a slice, the first not covered", rows("2_u64"), false),
        ("a loop writes the other field through the slice", field("second"), true),
        ("a loop writes the field through the slice", field("first"), false),
        ("a longer row of the slice", lengths("place_back(window: &rows^[2_u64], value: 7_u8);"), true),
        ("a shorter row of the slice", lengths("let gone = take_back(window: &rows^[2_u64]);"), false),
        ("a shorter row beside the slice", lengths("let gone = take_back(window: &rows^[3_u64]);"), true),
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
            probe("s: &Slots<u64, 8>", "writes(s)", "  requires s^.len == 3_u64;\n  requires forall low(k in 0_u64..s^.len): s^[k] < 4_u64;", body)
        )
    };
    let joined = |second: &str| {
        probe(
            "a: &Array<u64, 4>, b: &Array<u64, 4>, given: Bool",
            "pure",
            &format!("  requires forall low(k in 0_u64..4_u64): a^[k] < 4_u64;\n  requires forall other(k in 0_u64..4_u64): b^[k] < {second};"),
            "  let chosen = &a^[0_u64..4_u64];\n  if given {\n    set chosen = &b^[0_u64..4_u64];\n  }\n  need(v: chosen);",
        )
    };
    let arm = |value: &str| {
        probe("v: &[u64], given: Bool", "writes(v)", LOW, &format!("  if given {{\n    set v^[1_u64] = {value};\n  }} else {{\n    set v^[2_u64] = 0_u64;\n  }}\n  need(v: &v^[1_u64..3_u64]);"))
    };
    assert_verdicts(&[
        ("a small element placed", window("  place_back(window: s, value: 1_u64);\n  need_window(s: s);"), true),
        ("a large element placed", window("  place_back(window: s, value: 9_u64);\n  need_window(s: s);"), false),
        ("a large element placed past the slice", window("  place_back(window: s, value: 9_u64);\n  need(v: &s^[0_u64..3_u64]);"), true),
        ("a large element placed in the slice", window("  place_back(window: s, value: 9_u64);\n  need(v: &s^[1_u64..4_u64]);"), false),
        ("a large element placed and taken", window("  place_back(window: s, value: 9_u64);\n  let gone = take_back(window: s);\n  need_window(s: s);"), true),
        ("a joined reference, both small", joined("3_u64"), true),
        ("a joined reference, one large", joined("9_u64"), false),
        ("each arm writes a small value", arm("2_u64"), true),
        ("one arm writes a large value", arm("9_u64"), false),
        ("the second of two calls", probe("v: &[u64]", "writes(v)", LOW, "  need(v: v);\n  set v^[0_u64] = 9_u64;\n  need(v: v);"), false),
        ("two calls, the write after both", probe("v: &[u64]", "writes(v)", LOW, "  need(v: v);\n  need(v: v);\n  set v^[0_u64] = 9_u64;"), true),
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
        probe("a: &Array<u64, 4>", "writes(a)", "  ensures forall same(k in 0_u64..4_u64): a^[k] == entry(a)^[k];", body)
    };
    assert_verdicts(&[
        ("filled with the passed value", made("  let cells = array_filled::<u64, 4>(value: n);\n  set n = 0_u64;\n  return cells;"), true),
        ("filled with the changed value", made("  set n = 0_u64;\n  let cells = array_filled::<u64, 4>(value: n);\n  return cells;"), false),
        ("one element replaced by another", kept("  set a^[0_u64] = a^[1_u64];"), false),
        ("one element saved and restored", kept("  let saved = a^[0_u64];\n  set a^[0_u64] = 9_u64;\n  set a^[0_u64] = saved;"), true),
    ]);
}

/// [REL-4, REL-3] A read in a range end of the function's own requirement
/// is owed defined after the requirements before it, whatever kind of read
/// it is and whichever clause bounds it.
#[test]
fn a_range_end_s_read_is_owed_by_the_clauses_before_it() {
    let payload = |end: &str| {
        probe("o: &Option<u64>, v: &[u64]", "pure", &format!("  requires forall low(k in 0_u64..{end}) when k < v^.len: v^[k] < 4_u64;"), "")
    };
    let through = |contract: &str| probe("at: &[u64], rows: &[Slots<u8, 8>], v: &[u64]", "pure", contract, "");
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
        ("a payload whose variant is not known", payload("o^.Some.value"), false),
        ("a stored subscript an earlier range clause bounds", through(&format!("{bounded}\n{reads}")), true),
        ("a stored subscript a later range clause bounds", through(&format!("{reads}\n{bounded}")), false),
        ("a stored subscript no clause bounds", through(reads), false),
        ("an element of an array of generic length", generic("  requires 2_u64 < n;\n"), true),
        ("an element past an array of generic length", generic(""), false),
    ]);
}

/// [DER-1 step 3] A bound is strict past each value a set of disequalities
/// or a match's other arms exclude in turn, at either end, for a signed type
/// and between two values, and the bound a join keeps is that one. Both
/// sums need two joins, so no single join's cases prove them.
#[test]
fn a_bound_is_strict_past_each_excluded_end_in_turn() {
    let sum = |head: &str, contract: &str, pick: &dyn Fn(&str, &str) -> String, claim: &str| {
        let body = format!("  let left = 6_u64;\n  let right = 6_u64;\n{}{}  let total = left + right;\n  at_least(n: total, least: {claim});", pick("left", "x"), pick("right", "y"));
        probe(head, "pure", contract, &body)
    };
    let two = "  requires x <= 100_u64;\n  requires y <= 100_u64;\n  requires 4_u64 <= x;\n  requires 4_u64 <= y;";
    let tested = |target: &str, value: &str| {
        format!("  if {value} != 4_u64 {{\n    if {value} != 5_u64 {{\n      set {target} = {value};\n    }}\n  }}\n")
    };
    let matched = |target: &str, value: &str| {
        format!("  match {value} {{\n    4_u64 => {{\n    }}\n    5_u64 => {{\n    }}\n    else => {{\n      set {target} = {value};\n    }}\n  }}\n")
    };
    let head = "x: u64, y: u64";
    assert_verdicts(&[
        ("two disequalities", sum(head, two, &tested, "12_u64"), true),
        ("two disequalities, one more claimed", sum(head, two, &tested, "13_u64"), false),
        ("a match's other arm", sum(head, two, &matched, "12_u64"), true),
        ("a match's other arm, one more claimed", sum(head, two, &matched, "13_u64"), false),
        ("a gap below the end", sum(head, two, &|target, value| tested(target, value).replace("!= 4_u64", "!= 6_u64"), "12_u64"), false),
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
            &format!("  if one {{\n    {change}\n  }}\n  if two {{\n    {change}\n  }}\n  let count = rows^[i].len;\n  at_least(n: count, least: {least});"),
        )
    };
    let place = "place_back(window: &rows^[i], value: 7_u8);";
    let take = "let gone = take_back(window: &rows^[i]);";
    assert_verdicts(&[
        ("a row that may grow", row(place, "3_u64"), true),
        ("a row that may not grow", row(place, "4_u64"), false),
        ("a row that may shrink twice", row(take, "1_u64"), true),
        ("a row that may shrink twice, one more claimed", row(take, "2_u64"), false),
    ]);
}

/// The value of `field` in a printed rejection.
fn field<'t>(text: &'t str, field: &str) -> &'t str {
    let start = text.find(&format!("\n  {field}: ")).unwrap_or_else(|| panic!("no {field}: {text}")) + field.len() + 5;
    text[start..].lines().next().unwrap_or_default()
}

/// The text of the REL-6 rejection of `items`.
fn refused(items: &str) -> String {
    let failure = judge(&format!("{items}{MAIN}"), RuleSet::Draft).expect_err("the range requirement is not derived");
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

fn relay(v: &Array<u64, 8>, m: u64) -> result: unit pure {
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
    assert!(!field(&text, "mechanical_fix").contains("add an invariant"), "{text}");
}

#[test]
fn explore_joined_references_and_loops_through_slices() {
    let arrays = |head: &str, first: &str, second: &str, need: &str| {
        format!("fn need_array(v: &Array<u64, 4>) -> result: unit pure contract {{
  requires forall small(k in 0_u64..4_u64): v^[k] < 4_u64;
}} {{
  return unit;
}}

{}", probe(head, "pure", "  requires forall low(k in 0_u64..4_u64): a^[k] < 4_u64;\n  requires forall other(k in 0_u64..4_u64): b^[k] < 3_u64;",
            &format!("  let chosen = {first};\n  if given {{\n    set chosen = {second};\n  }}\n  {need}")))
    };
    let head = "a: &Array<u64, 4>, b: &Array<u64, 4>, given: Bool";
    let loops = |before: &str, write: &str, after: &str| probe("v: &[Cell]", "writes(v)", "  requires v^.len == 4_u64;\n  requires v^[1_u64].first < 4_u64;",
        &format!("{before}  for (i in 0_u64..2_u64) {{\n    set {write} = 9_u64;\n  }}\n  let x = {after};\n  at_least(n: 3_u64, least: x);"));
    let part = "  let part = &v^[1_u64..3_u64];\n";
    assert_verdicts(&[
        ("joined arrays, range", arrays(head, "&a^", "&b^", "need_array(v: chosen);"), true),
        ("joined slices, range", arrays(head, "&a^[0_u64..4_u64]", "&b^[0_u64..4_u64]", "need(v: chosen);"), true),
        ("joined slices of one length, one base", arrays(head, "&a^[0_u64..2_u64]", "&a^[2_u64..4_u64]", "need(v: chosen);").replace(", b: &Array<u64, 4>", "").replace("  requires forall other(k in 0_u64..4_u64): b^[k] < 3_u64;\n", "").replace("\n  requires forall other(k in 0_u64..4_u64): b^[k] < 3_u64;", ""), true),
        ("joined arrays, element", arrays(head, "&a^", "&b^", "let x = chosen^[0_u64];\n  at_least(n: 3_u64, least: x);").replace(" pure contract {\n  requires forall low", " reads(a), reads(b) contract {\n  requires forall low"), true),
        ("loop, slice write, slice read", loops(part, "part^[i].second", "part^[0_u64].first"), true),
        ("loop, base write, slice read", loops(part, "v^[i].second", "part^[0_u64].first"), true),
        ("loop, base write, base read", loops("", "v^[i].second", "v^[1_u64].first"), true),
        ("loop, slice formed in the loop", loops("", "v^[1_u64].second", "v^[1_u64].first").replace("    set v^", "    let part = &v^[1_u64..3_u64];\n    set part^").replace("part^[1_u64].second", "part^[i].second"), true),
    ]);
}
