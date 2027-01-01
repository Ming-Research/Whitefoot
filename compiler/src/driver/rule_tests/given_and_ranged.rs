//! What a program knows of a construction's result [OP-13, STATE-3], of the state a close hands
//! back [STATE-2], of the run a range reference names [INV-2, REL-3, REF-4] and of an element a
//! callee keeps `unchanged` [DER-1], away from the shapes the conformance cases have: ranges that
//! start past 0, values that change after they are given, and constructions behind joins, loops and
//! other constructions. Each verdict expected here is read from the specification's rules its test
//! names, never from what the checker gave.

use super::{MAIN, judge};

const TYPES: &str = "struct Index {
  value: u64;
  spare: u64;
  invariant bounded(it): it.value < 16_u64;
}

struct Mark {
  value: u64;
  spare: u64;
  weight: f64;
}

struct Zeroes {
  cells: Array<u64, 2>;
  invariant(it): forall zero(k in 0_u64..2_u64): it^.cells[k] == 0_u64;
}

fn look(part: &[Index]) -> result: unit pure {
  return unit;
}

fn edit(part: &[Index]) -> result: unit writes(part) contract {
  requires 0_u64 < part^.len;
} {
  set part^[0_u64].value = 1_u64;
  return unit;
}

";

/// A program's name, its functions after [`TYPES`], and the rule that rejects it, or `None` where
/// the specification accepts it.
type Program<'a> = (&'a str, String, Option<&'a str>);

/// Lists every program whose verdict under the specification is not the one wanted.
fn each(programs: &[Program<'_>]) {
    let mut wrong = Vec::new();
    for (name, functions, want) in programs {
        let verdict = judge(&format!("{TYPES}{functions}{MAIN}"));
        let right = match (&verdict, want) {
            (Ok(()), None) => true,
            (Err(failure), Some(rule)) => failure.rule_id() == Some(*rule),
            _ => false,
        };
        if !right {
            let got = verdict
                .err()
                .map_or_else(|| "accepted".to_owned(), |failure| failure.to_string());
            wrong.push(format!("{name}: wanted {want:?}, got {got}"));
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

/// A function over a window of four elements that does `body`.
fn over_four(body: &str) -> String {
    format!(
        "fn over(w: &Slots<Index, 4>) -> result: unit writes(w) contract {{
  requires w^.len == 4_u64;
}} {{
{body}  return unit;
}}
"
    )
}

/// A function that knows `m.value < 16` and does `body`, which reads `table`.
fn over_mark(body: &str) -> String {
    format!(
        "fn over(m: Mark, n: Mark, i: u64, j: u64, table: &Array<u64, 16>) -> result: u64 reads(table) contract {{
  requires m.value < 16_u64;
  requires i < 4_u64;
  requires j < 4_u64;
}} {{
{body}}}
"
    )
}

/// [INV-2, REL-3, REF-4] A call owes and gives the invariants of the elements
/// between the ends of the range it is handed, and of no other.
#[test]
fn a_range_carries_the_invariants_of_its_own_elements_only() {
    let broken = |at: u64, call: &str| {
        over_four(&format!(
            "  set w^[{at}_u64].value = 31_u64;\n  {call}\n  set w^[{at}_u64].value = 1_u64;\n"
        ))
    };
    let stays =
        |at: u64, call: &str| over_four(&format!("  set w^[{at}_u64].value = 31_u64;\n  {call}\n"));
    let split = |requires: &str| {
        format!(
            "fn over(w: &Slots<Index, 4>, mid: u64) -> result: unit writes(w) contract {{
  requires mid {requires} w^.len;
}} {{
  let n = w^.len;
  if mid < n {{
    edit(part: &w^[mid..n]);
  }}
  return unit;
}}
"
        )
    };
    let within = |at: u64| {
        format!(
            "fn over(part: &[Index]) -> result: unit writes(part) contract {{
  requires part^.len == 4_u64;
}} {{
  set part^[{at}_u64].value = 31_u64;
  look(part: &part^[1_u64..3_u64]);
  set part^[{at}_u64].value = 1_u64;
  return unit;
}}
"
        )
    };
    each(&[
        (
            "the element before the range is broken",
            broken(0, "look(part: &w^[1_u64..4_u64]);"),
            None,
        ),
        (
            "the element after the range is broken",
            broken(3, "look(part: &w^[1_u64..3_u64]);"),
            None,
        ),
        (
            "the first element of the range is broken",
            broken(1, "look(part: &w^[1_u64..3_u64]);"),
            Some("REL-6"),
        ),
        (
            "the last element of the range is broken",
            broken(2, "look(part: &w^[1_u64..3_u64]);"),
            Some("REL-6"),
        ),
        (
            "an empty range at a broken element",
            broken(1, "look(part: &w^[1_u64..1_u64]);"),
            None,
        ),
        (
            "a call that writes a range beside a broken element",
            stays(0, "edit(part: &w^[1_u64..4_u64]);"),
            Some("REL-6"),
        ),
        (
            "a call that writes a range past 0",
            over_four("  edit(part: &w^[2_u64..4_u64]);\n"),
            None,
        ),
        (
            "a call that writes a range from a value on",
            split("<="),
            None,
        ),
        (
            "an element of a range outside a range of it is broken",
            within(0),
            None,
        ),
        (
            "an element of a range of a range is broken",
            within(1),
            Some("REL-6"),
        ),
    ]);
}

/// [INV-2, REL-3] What a function does with its own run: recursion, two runs,
/// loops, an exchange, and an element type that is generic.
#[test]
fn a_function_owes_its_run_at_its_exit() {
    let looped = |header: &str, body: &str| {
        format!(
            "fn over(part: &[Index]) -> result: unit writes(part) {{
  let n = part^.len;
  for ({header}) {{
    {body}
  }}
  return unit;
}}
"
        )
    };
    let copied = |before: &str| {
        format!(
            "fn copy_first(from: &[Index], to: &[Index]) -> result: unit reads(from), writes(to) contract {{
  requires 0_u64 < from^.len;
  requires 0_u64 < to^.len;
}} {{
  set to^[0_u64] = from^[0_u64];
  return unit;
}}

{}",
            over_four(&format!("{before}  copy_first(from: &w^[0_u64..2_u64], to: &w^[2_u64..4_u64]);\n  set w^[0_u64].value = 1_u64;\n"))
        )
    };
    let kept = "\n    i in 0_u64..n,\n    invariant forall kept(k in 0_u64..n): part^[k].value < 16_u64\n  ";
    each(&[
        (
            "a function that calls itself on the rest",
            "fn over(part: &[Index]) -> result: unit writes(part) {
  let n = part^.len;
  if 0_u64 < n {
    set part^[0_u64].value = 2_u64;
    over(part: &part^[1_u64..n]);
  }
  return unit;
}
"
            .to_owned(),
            None,
        ),
        ("a copy between two runs", copied(""), None),
        (
            "a copy from a broken element",
            copied("  set w^[0_u64].value = 31_u64;\n"),
            Some("REL-6"),
        ),
        (
            "a loop that writes a field no invariant reads",
            looped("i in 0_u64..n", "set part^[i].spare = i;"),
            None,
        ),
        (
            "a loop that breaks the elements",
            looped("i in 0_u64..n", "set part^[i].value = i;"),
            Some("REL-6"),
        ),
        (
            "a loop that states the invariant",
            looped(kept, "set part^[i].value = 3_u64;"),
            None,
        ),
        (
            "a generic exchange in a run",
            "fn turn<T>(part: &[T], left: u64, right: u64) -> result: unit writes(part) contract {
  requires left < part^.len;
  requires right < part^.len;
} {
  swap(first: &part^[left], second: &part^[right]);
  return unit;
}

fn over(w: &Slots<Index, 4>) -> result: unit writes(w) contract {
  requires w^.len == 4_u64;
} {
  turn::<Index>(part: &w^[1_u64..4_u64], left: 0_u64, right: 2_u64);
  return unit;
}
"
            .to_owned(),
            None,
        ),
    ]);
}

/// [INV-2] The elements of a run carry what their own type carries: a payload's
/// invariant, one below another subscript, and a range invariant, up to two
/// bound variables; and a run is one wherever it is formed.
#[test]
fn a_run_carries_what_its_elements_carry() {
    let zeroes = |ty: &str, element: &str, slot: &str| {
        format!(
            "fn need(part: &[{element}]) -> result: unit pure {{
  return unit;
}}

fn over(w: &{ty}) -> result: unit writes(w) {{
  set w^{slot}.cells[0_u64] = 1_u64;
  need(part: &w^[0_u64..2_u64]);
  set w^{slot}.cells[0_u64] = 0_u64;
  return unit;
}}
"
        )
    };
    let paged = |element: &str, parameter: &str, argument: &str, row: &str| {
        format!(
            "fn need(part: {parameter}) -> result: unit pure {{
  return unit;
}}

fn over(p: &Paged<{element}>, k: u64) -> result: unit {row} contract {{
  requires k < p^.pages.len;
}} {{
  need(part: {argument});
  return unit;
}}
"
        )
    };
    let segment =
        |spoil: &str, want: Option<&'static str>, name: &'static str| -> Program<'static> {
            (
                name,
                format!(
                    "fn over(s: &Box<Segments<Index>>) -> result: unit writes(s) contract {{
  requires 1_u64 < s^.inner.len;
}} {{
  let n = s^.inner[1_u64].len;
  if 2_u64 < n {{
    set s^.inner[1_u64][{spoil}].value = 31_u64;
    let segment = &s^.inner[1_u64];
    look(part: &segment^[1_u64..n]);
    set s^.inner[1_u64][{spoil}].value = 1_u64;
  }}
  return unit;
}}
"
                ),
                want,
            )
        };
    each(&[
        (
            "a payload of an element",
            "fn over(part: &[Option<Index>], table: &Array<u64, 16>) -> result: u64 reads(part), reads(table) {
  if 0_u64 < part^.len {
    let first = part^[0_u64];
    match first {
      Some(value: it) => {
        return table^[it.value];
      }
      None() => {
        return 0_u64;
      }
    }
  }
  return 0_u64;
}
"
            .to_owned(),
            None,
        ),
        (
            "an element of an element is broken",
            "fn need(part: &[Array<Index, 2>]) -> result: unit pure {
  return unit;
}

fn over(w: &Array<Array<Index, 2>, 2>) -> result: unit writes(w) {
  set w^[1_u64][1_u64].value = 31_u64;
  need(part: &w^[0_u64..2_u64]);
  set w^[1_u64][1_u64].value = 1_u64;
  return unit;
}
"
            .to_owned(),
            Some("REL-6"),
        ),
        ("a range invariant of an element is broken", zeroes("Array<Zeroes, 2>", "Zeroes", "[1_u64]"), Some("REL-6")),
        (
            "a range invariant past two bound variables",
            zeroes("Array<Array<Zeroes, 2>, 2>", "Array<Zeroes, 2>", "[1_u64][1_u64]"),
            None,
        ),
        ("a run of paged storage", paged("Index", "&Run<Index>", "&p^[0_u64..k]", "pure"), None),
        // [OWN-7] No fact relates an element's offset to a page index, so
        // what the parameter carries of its elements says nothing of a
        // page's, and the call's obligation is open.
        ("a page of paged storage", paged("Index", "&[Index]", "&p^.pages[k]", "reads(p.len)"), Some("REL-6")),
        ("a page whose elements carry nothing", paged("Mark", "&[Mark]", "&p^.pages[k]", "reads(p.len)"), None),
        segment("0_u64", None, "an element of a segment before the range is broken"),
        segment("2_u64", Some("REL-6"), "an element of a segment in the range is broken"),
        (
            "a range of a frozen array",
            "fn over(values: Array<Index, 2>) -> result: unit pure {
  let f = frozen_new::<Array<Index, 2>>(value: values);
  look(part: &f.inner[0_u64..2_u64]);
  return unit;
}
"
            .to_owned(),
            None,
        ),
    ]);
}

/// [EFF-5, INV-2] A callee's contract-read footprint has the type invariants
/// its parameters take, those a run's elements or a referent's parts carry
/// among them. A position the invariant's path binds widens to the whole run
/// there, whatever field is read below it, so another argument that may write
/// any part of an element of the run is refused, as it is beside the same
/// relation written as a range clause, and one outside the run is not. A path
/// that ends above the first subscript leaves the referent's other fields free.
#[test]
fn a_runs_invariants_are_contract_reads_of_a_call() {
    let program = |parameter: &str, argument: &str, written: &str, at: u64| {
        format!(
            "fn helper(part: &{parameter}, other: &Index) -> result: unit writes(other.{written}) {{
  set other^.{written} = 1_u64;
  return unit;
}}

{}",
            over_four(&format!("  helper(part: {argument}, other: &w^[{at}_u64]);\n"))
        )
    };
    let run = "&w^[0_u64..2_u64]";
    let held = |written: &str| {
        format!(
            "struct Holder {{
  part: Index;
}}

fn helper(holder: &Holder, other: &u64) -> result: unit writes(other) {{
  set other^ = 1_u64;
  return unit;
}}

fn over(h: &Holder) -> result: unit writes(h) {{
  helper(holder: h, other: &h^.part.{written});
  return unit;
}}
"
        )
    };
    let sheet = |other: &str| {
        format!(
            "struct Sheet {{
  cells: Array<Index, 4>;
  count: u64;
}}

fn helper(sheet: &Sheet, other: &u64) -> result: unit writes(other) {{
  set other^ = 1_u64;
  return unit;
}}

fn over(s: &Sheet) -> result: unit writes(s) {{
  helper(sheet: s, {other});
  return unit;
}}
"
        )
    };
    let payload = |written: &str| {
        format!(
            "fn helper(whole: &Option<Index>, other: &u64) -> result: unit writes(other) {{
  set other^ = 1_u64;
  return unit;
}}

fn over(o: &Option<Index>) -> result: unit writes(o) {{
  match &o^ {{
    Some(value: it) => {{
      helper(whole: o, other: &it^.{written});
    }}
    None() => {{
    }}
  }}
  return unit;
}}
"
        )
    };
    each(&[
        ("the other argument is in the run", program("[Index]", run, "value", 1), Some("EFF-5")),
        ("the other argument is outside the run", program("[Index]", run, "value", 2), None),
        ("another field of an element of the run", program("[Index]", run, "spare", 1), Some("EFF-5")),
        (
            "another field beside the relation as a clause",
            format!(
                "fn helper(part: &[Mark], other: &Mark) -> result: unit writes(other.spare) contract {{
  requires forall low(k in 0_u64..part^.len): part^[k].value < 16_u64;
}} {{
  set other^.spare = 1_u64;
  return unit;
}}

fn over(w: &Array<Mark, 4>) -> result: unit writes(w) contract {{
  requires forall low(k in 0_u64..4_u64): w^[k].value < 16_u64;
}} {{
  helper(part: {run}, other: &w^[1_u64]);
  return unit;
}}
"
            ),
            Some("EFF-5"),
        ),
        ("a field no invariant of a part reads", held("spare"), None),
        ("a field an invariant of a part reads", held("value"), Some("EFF-5")),
        ("a field beside a part's run", sheet("other: &s^.count"), None),
        ("a part's run and one of its elements", sheet("other: &s^.cells[1_u64].value"), Some("EFF-5")),
        ("a payload's field beside its invariant", payload("value"), Some("EFF-5")),
        ("a payload's other field beside its invariant", payload("spare"), None),
        ("one element twice", program("Index", "&w^[1_u64]", "value", 1), Some("EFF-5")),
        ("a whole window beside its element", program("Slots<Index, 4>", "w", "value", 1), Some("EFF-5")),
    ]);
}

/// [EFF-5] A contract reads each place its requirements read through a
/// reference parameter: one whose terms cancel too, and the whole of a value
/// whose variant it tests, so a payload written beside it overlaps that read.
/// A field no clause reads is free.
#[test]
fn cancelled_reads_and_tested_values_are_contract_reads_of_a_call() {
    let cancelled = |written: &str| {
        format!(
            "fn helper(part: &Mark, other: &u64) -> result: unit writes(other) contract {{
  requires part^.value - part^.value <= 1_u64;
}} {{
  set other^ = 1_u64;
  return unit;
}}

fn over(m: &Mark) -> result: unit writes(m) {{
  helper(part: m, other: &m^.{written});
  return unit;
}}
"
        )
    };
    let tested = |contract: &str| {
        format!(
            "fn helper(whole: &Option<Mark>, other: &u64) -> result: unit writes(other) {contract}{{
  set other^ = 1_u64;
  return unit;
}}

fn over(o: &Option<Mark>) -> result: unit writes(o) {{
  match &o^ {{
    Some(value: it) => {{
      helper(whole: o, other: &it^.value);
    }}
    None() => {{
    }}
  }}
  return unit;
}}
"
        )
    };
    each(&[
        (
            "the field a cancelled term reads",
            cancelled("value"),
            Some("EFF-5"),
        ),
        (
            "a field beside the cancelled term's",
            cancelled("spare"),
            None,
        ),
        (
            "a payload of the value tested",
            tested("contract {\n  requires whole^ is Some;\n} "),
            Some("EFF-5"),
        ),
        ("a payload with no test", tested(""), None),
    ]);
}

/// [OP-13, STATE-3] A construction holds the value it is given as it is at the
/// call: what is known of it then stays known, and nothing learned or written
/// of the argument later is known of the result.
#[test]
fn a_construction_holds_the_value_of_its_call() {
    let boxed = "  let b = box_new::<Mark>(value: m);\n";
    let array = "  let a = array_filled::<Mark, 4>(value: m);\n";
    let read = |place: &str| format!("  let at = {place}.value;\n  return table^[at];\n");
    each(&[
        (
            "the argument is written afterwards",
            over_mark(&format!(
                "  let x = m;\n  let b = box_new::<Mark>(value: x);\n  set x.value = 99_u64;\n{}",
                read("b.inner")
            )),
            None,
        ),
        (
            "the argument is bounded by a later write",
            over_mark(&format!(
                "  let x = n;\n  let b = box_new::<Mark>(value: x);\n  set x.value = 3_u64;\n{}",
                read("b.inner")
            )),
            Some("OP-4"),
        ),
        (
            "the argument was bounded before an earlier write",
            over_mark(&format!(
                "  let x = m;\n  set x.value = 99_u64;\n  let b = box_new::<Mark>(value: x);\n{}",
                read("b.inner")
            )),
            Some("OP-4"),
        ),
        (
            "another field of the content is written",
            over_mark(&format!(
                "{boxed}  set b.inner.spare = 99_u64;\n{}",
                read("b.inner")
            )),
            None,
        ),
        (
            "the field of the content is written",
            over_mark(&format!(
                "{boxed}  set b.inner.value = 99_u64;\n{}",
                read("b.inner")
            )),
            Some("OP-4"),
        ),
        (
            "a reference to the content",
            over_mark(&format!("{boxed}  let r = &b.inner;\n{}", read("r^"))),
            None,
        ),
        (
            "another element of a filled array is written",
            over_mark(&format!(
                "{array}  set a[1_u64].value = 99_u64;\n{}",
                read("a[0_u64]")
            )),
            None,
        ),
        (
            "the element of a filled array is written",
            over_mark(&format!(
                "{array}  set a[1_u64].value = 99_u64;\n{}",
                read("a[1_u64]")
            )),
            Some("OP-4"),
        ),
        (
            "an element that may be the one written",
            over_mark(&format!(
                "{array}  set a[i].value = 99_u64;\n{}",
                read("a[j]")
            )),
            Some("OP-4"),
        ),
        (
            "an element that is not the one written",
            over_mark(&format!(
                "{array}  set a[i].value = 99_u64;\n  if i != j {{\n    let at = a[j].value;\n    return table^[at];\n  }}\n  return 0_u64;\n"
            )),
            None,
        ),
        (
            "a field the construct writes",
            over_mark(&format!(
                "  let x = Mark(value: 3_u64, spare: 99_u64, weight: 1.0e2_f64);\n  let b = box_new::<Mark>(value: x);\n{}",
                read("b.inner")
            )),
            None,
        ),
        (
            "another field the construct writes",
            over_mark(
                "  let x = Mark(value: 3_u64, spare: 99_u64, weight: 1.0e2_f64);\n  let b = box_new::<Mark>(value: x);\n  let at = b.inner.spare;\n  return table^[at];\n",
            ),
            Some("OP-4"),
        ),
    ]);
}

/// [OP-13, STATE-3, STATE-4, STATE-5] A construction's result keeps what it
/// holds through another construction, a join and a loop.
#[test]
fn a_constructions_content_is_known_through_other_steps() {
    let read = |place: &str| format!("  let at = {place}.value;\n  return table^[at];\n");
    let joined = |second: &str| {
        over_mark(&format!(
            "  let b = box_new::<Mark>(value: m);\n  if i < j {{\n    set b = box_new::<Mark>(value: {second});\n  }}\n{}",
            read("b.inner")
        ))
    };
    let looped = |next: &str| {
        over_mark(&format!(
            "  let a = array_filled::<Mark, 4>(value: m);
  let sum = 0_u64;
  for (
    k in 0_u64..4_u64,
    invariant forall low(q in 0_u64..4_u64): a[q].value < 16_u64
  ) {{
    let at = a[k].value;
    set sum = table^[at];
    set a = array_filled::<Mark, 4>(value: {next});
  }}
  return sum;
"
        ))
    };
    let window = |place: &str| {
        format!(
            "fn over(values: Array<Mark, 2>, table: &Array<u64, 16>) -> result: u64 reads(table) {{
  if values[1_u64].value >= 16_u64 {{
    return 0_u64;
  }}
  let w = slots_from_array::<Mark, 2>(values: values);
  set w[0_u64].value = 99_u64;
  let a = slots_into_array::<Mark, 2>(values: move w);
{}}}
",
            read(place)
        )
    };
    let nested = |inner: u64| {
        format!(
            "fn over(values: Array<Mark, 2>, count: u64, i: u64, table: &Array<u64, 16>) -> result: u64 reads(table) contract {{
  requires i < count;
}} {{
  if values[1_u64].value >= 16_u64 {{
    return 0_u64;
  }}
  let b = box_array_filled::<Array<Mark, 2>>(count: count, value: values);
{}}}
",
            read(&format!("b.inner[i][{inner}_u64]"))
        )
    };
    let measured = |at: u64| {
        format!(
            "fn over(w: Slots<u64, 4>) -> result: u64 pure contract {{
  requires w.len == 2_u64;
}} {{
  let b = box_new::<Slots<u64, 4>>(value: move w);
  return b.inner[{at}_u64];
}}
"
        )
    };
    each(&[
        (
            "a box in a box",
            over_mark(&format!(
                "  let inner = box_new::<Mark>(value: m);\n  let outer = box_new::<Box<Mark>>(value: move inner);\n{}",
                read("outer.inner.inner")
            )),
            None,
        ),
        ("both arms give a known value", joined("m"), None),
        ("one arm gives another value", joined("n"), Some("OP-4")),
        ("a loop that puts a known value back", looped("m"), None),
        ("a loop that puts another value in", looped("n"), Some("REL-6")),
        ("the element kept through two conversions", window("a[1_u64]"), None),
        ("the element written between two conversions", window("a[0_u64]"), Some("OP-4")),
        ("the known element of every filled element", nested(1), None),
        ("the other element of a filled element", nested(0), Some("OP-4")),
        ("a window's length in a box", measured(1), None),
        ("past a window's length in a box", measured(2), Some("OP-4")),
        (
            "the last element of a window made from an array",
            format!(
                "fn over(values: Array<Mark, 2>, table: &Array<u64, 16>) -> result: u64 reads(table) {{
  if values[1_u64].value >= 16_u64 {{
    return 0_u64;
  }}
  let w = slots_from_array::<Mark, 2>(values: values);
  let last = take_back(window: &w);
{}}}
",
                read("last")
            ),
            None,
        ),
        (
            "a payload in a box",
            over_mark(
                "  let some = Some<Mark>(value: m);
  let b = box_new::<Option<Mark>>(value: some);
  let content = b.inner;
  match content {
    Some(value: it) => {
      let at = it.value;
      return table^[at];
    }
    None() => {
      return 0_u64;
    }
  }
",
            ),
            None,
        ),
        (
            "a generic function's box",
            "fn hold<T>(value: T) -> result: Box<T> pure {
  let made = box_new::<T>(value: move value);
  return move made;
}

fn over(it: Index, table: &Array<u64, 16>) -> result: u64 reads(table) {
  let b = hold::<Index>(value: it);
  let at = b.inner.value;
  return table^[at];
}
"
            .to_owned(),
            None,
        ),
    ]);
}

/// [STATE-2, INV-2] The state a close hands back carries its type's
/// invariants, a part's among them, wherever its `Some` is selected, and
/// nothing else is known of it.
#[test]
fn a_closed_state_carries_what_its_type_carries() {
    let closed = |state: &str, place: &str| {
        format!(
            "fn over(cell: Shared<{state}>, table: &Array<u64, 16>) -> result: u64 reads(table) waits {{
  let ended = shared_close::<{state}>(shared: move cell);
  match ended {{
    Some(value: it) => {{
      let at = {place};
      return table^[at];
    }}
    None() => {{
      return 0_u64;
    }}
  }}
}}
"
        )
    };
    each(&[
        (
            "a field an invariant bounds",
            closed("Index", "it.value"),
            None,
        ),
        (
            "a field no invariant reads",
            closed("Index", "it.spare"),
            Some("OP-4"),
        ),
        (
            "an element of the state",
            closed("Array<Index, 2>", "it[1_u64].value"),
            None,
        ),
        (
            "a range invariant of the state",
            closed("Zeroes", "it.cells[1_u64]"),
            None,
        ),
        (
            "a close in a generic function",
            "fn finish<T>(cell: Shared<T>) -> result: Option<T> pure waits {
  let ended = shared_close::<T>(shared: move cell);
  return move ended;
}

fn over(cell: Shared<Index>, table: &Array<u64, 16>) -> result: u64 reads(table) waits {
  match finish::<Index>(cell: move cell) {
    Some(value: it) => {
      let at = it.value;
      return table^[at];
    }
    None() => {
      return 0_u64;
    }
  }
}
"
            .to_owned(),
            None,
        ),
    ]);
}

/// [DER-1 steps 1 and 2] A caller reads below an element its callee keeps
/// `unchanged`: another subscript, a measure, a payload where its variant is
/// known; and nothing of the element the callee does not keep.
#[test]
fn a_caller_reads_below_an_unchanged_element() {
    let kept = |element: &str, write: &str, clause: &str| {
        format!(
            "struct Cell {{
  slot: u64;
  some: Option<u64>;
  cells: Array<u64, 2>;
}}

fn keep(w: &Array<{element}, 4>, i: u64, with: &{element}) -> result: unit reads(with), writes(w) contract {{
  requires i < 4_u64;
  ensures forall kept(k in 0_u64..4_u64) when k != i: w^[k] unchanged;
}} {{
  set w^[i]{write};
  return unit;
}}

fn over(w: &Array<{element}, 4>, with: &{element}) -> result: unit reads(with), writes(w) contract {{
  requires forall low{clause};
  ensures forall still{clause};
}} {{
  keep(w: w, i: 0_u64, with: with);
  return unit;
}}
"
        )
    };
    let whole = " = with^";
    // The callee writes the first element of the run it is handed, element 1
    // of the window.
    let ranged = |from: u64| {
        format!(
            "fn keep(part: &[Mark], with: &Mark) -> result: unit reads(with), writes(part) contract {{
  requires 0_u64 < part^.len;
  ensures forall kept(k in 1_u64..part^.len): part^[k] unchanged;
}} {{
  set part^[0_u64] = with^;
  return unit;
}}

fn over(w: &Array<Mark, 4>, with: &Mark) -> result: unit reads(with), writes(w) contract {{
  requires forall low(k in {from}_u64..4_u64): w^[k].value < 16_u64;
  ensures forall still(k in {from}_u64..4_u64): w^[k].value < 16_u64;
}} {{
  keep(part: &w^[1_u64..4_u64], with: with);
  return unit;
}}
"
        )
    };
    each(&[
        (
            "the elements past the one written of a run past 0",
            ranged(2),
            None,
        ),
        (
            "the first element of a run past 0, which is written",
            ranged(1),
            Some("REL-6"),
        ),
        (
            "an element below the element",
            kept(
                "Cell",
                whole,
                "(k in 1_u64..4_u64, q in 0_u64..2_u64): w^[k].cells[q] < 16_u64",
            ),
            None,
        ),
        (
            "an element below the one written",
            kept(
                "Cell",
                whole,
                "(k in 0_u64..4_u64, q in 0_u64..2_u64): w^[k].cells[q] < 16_u64",
            ),
            Some("REL-6"),
        ),
        (
            "one written index below the element",
            kept(
                "Cell",
                whole,
                "(k in 1_u64..4_u64): w^[k].cells[1_u64] < w^[k].slot",
            ),
            None,
        ),
        (
            "a payload under its variant",
            kept(
                "Cell",
                whole,
                "(k in 1_u64..4_u64) when w^[k].some is Some: w^[k].some.Some.value < 16_u64",
            ),
            None,
        ),
        (
            "a payload of the one written",
            kept(
                "Cell",
                whole,
                "(k in 0_u64..4_u64) when w^[k].some is Some: w^[k].some.Some.value < 16_u64",
            ),
            Some("REL-6"),
        ),
    ]);
}

/// [EFF-5, FN-2, FN-4] The invariants a parameter takes are those of the
/// instance called, whether the call is in a generic body or through a
/// function parameter, and of either kind of range reference; a length an
/// invariant reads is apart from the elements beside it.
#[test]
fn a_calls_contract_reads_are_those_of_the_instance_called() {
    let generic = |argument: &str, element: &str| {
        format!(
            "fn helper<T: copy>(part: &[T], other: &T, with: &T) -> result: unit reads(with), writes(other) {{
  set other^ = with^;
  return unit;
}}

fn middle<T: copy>(w: &Array<T, 4>, with: &T) -> result: unit reads(with), writes(w) {{
  helper::<T>(part: &w^[0_u64..2_u64], other: &w^[{argument}], with: with);
  return unit;
}}

fn over(w: &Array<{element}, 4>, with: &{element}) -> result: unit reads(with), writes(w) {{
  middle::<{element}>(w: w, with: with);
  return unit;
}}
"
        )
    };
    // The call outside the run has no
    // program here: what its caller owes at the exit stops as unsupported.
    let formal = {
        let signature = "(part: &[Index], other: &Index) -> result: unit writes(other.value)";
        format!(
            "fn helper{signature} {{
  set other^.value = 1_u64;
  return unit;
}}

fn drive<fn act{signature}>(w: &Array<Index, 4>) -> result: unit writes(w) {{
  if w^[1_u64].value < 16_u64 {{
    act(part: &w^[0_u64..2_u64], other: &w^[1_u64]);
  }}
  return unit;
}}

fn over(w: &Array<Index, 4>) -> result: unit writes(w) {{
  drive::<fn helper>(w: w);
  return unit;
}}
"
        )
    };
    let paged = |from: u64| {
        format!(
            "fn helper(part: &Run<Index>, other: &Index) -> result: unit writes(other.value) {{
  set other^.value = 1_u64;
  return unit;
}}

fn over(p: &Paged<Index>) -> result: unit writes(p) contract {{
  requires p^.len == 4_u64;
}} {{
  helper(part: &p^[{from}_u64..4_u64], other: &p^[1_u64]);
  return unit;
}}
"
        )
    };
    let measured = |parameter: &str, argument: &str, other: &str| {
        format!(
            "nocopy struct Cursor {{
  at: u64;
  items: Slots<u64, 4>;
  invariant within(it): it.at <= it.items.len;
}}

nocopy struct Reader {{
  cursor: Cursor;
}}

fn helper(whole: &{parameter}, other: &u64) -> result: unit writes(other) {{
  set other^ = 0_u64;
  return unit;
}}

fn over(r: &Reader) -> result: unit writes(r.cursor) contract {{
  requires 1_u64 <= r^.cursor.items.len;
}} {{
  helper(whole: {argument}, other: &r^.cursor.{other});
  return unit;
}}
"
        )
    };
    each(&[
        (
            "a generic call at a type with an invariant",
            generic("1_u64", "Index"),
            Some("EFF-5"),
        ),
        (
            "a generic call outside the run",
            generic("2_u64", "Index"),
            None,
        ),
        (
            "a generic call at a type with none",
            generic("1_u64", "u64"),
            None,
        ),
        ("a call through a function parameter", formal, Some("EFF-5")),
        (
            "an element of a run of paged storage",
            paged(1),
            Some("EFF-5"),
        ),
        ("an element before a run of paged storage", paged(2), None),
        (
            "an element beside its window's length",
            measured("Cursor", "&r^.cursor", "items[0_u64]"),
            None,
        ),
        (
            "an element beside its window's length in a part",
            measured("Reader", "r", "items[0_u64]"),
            None,
        ),
        (
            "a field an invariant of a part compares with a length",
            measured("Reader", "r", "at"),
            Some("EFF-5"),
        ),
    ]);
}
