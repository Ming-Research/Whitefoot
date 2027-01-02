//! Corners of the subscripts a contract or an invariant reads. Each expected verdict is read off
//! the specification: [REL-6] says which exits and calls owe a clause and which failure is named
//! first, [MSR-3] which version a read has, [REL-4] what its definedness is, [REL-5] when a clause
//! needs an exit, and [EFF-5, OWN-7] which reads a call's writes meet. Each accepted program stands
//! beside one that breaks the one fact it rests on.

use super::{MAIN, judge, span};
use crate::CompilationFailureKind;
use crate::semantic::decisions::{Decision, decisions};

#[derive(Clone, Copy, Debug)]
pub(super) enum Expected {
    /// Accepted, `probe` decided by the checker.
    Accepted,
    /// Rejected under the rule at the source text, wherever it is where the
    /// text is empty.
    Rejected(&'static str, &'static str),
    /// Stopped as an unsupported capability.
    Stops,
}
use Expected::{Accepted, Rejected, Stops};

/// What is wrong with the specification's verdict on `items`, if anything.
fn wrong(items: &str, expected: Expected) -> Option<String> {
    let source = format!("{items}{MAIN}");
    let (verdict, mut made) = decisions(|| judge(&source));
    made.retain(|(name, _)| name.starts_with("probe"));
    let right = match (expected, &verdict) {
        (Accepted, Ok(())) => made
            .iter()
            .any(|(_, decision)| *decision == Decision::Decided { accepted: true }),
        (Rejected(rule, cited), Err(failure)) => {
            failure.rule_id() == Some(rule)
                && failure.source_coordinate().is_some()
                && (cited.is_empty() || &source[span(failure)] == cited)
        }
        (Stops, Err(failure)) => failure.kind() == CompilationFailureKind::Unsupported,
        _ => false,
    };
    let text = verdict
        .err()
        .map_or_else(|| "accepted".to_owned(), |failure| failure.to_string());
    (!right).then(|| format!("expected {expected:?}, {made:?}\n{text}\n{items}"))
}

pub(super) fn assert_verdicts(programs: &[(&str, String, Expected)]) {
    let found = programs
        .iter()
        .filter_map(|(name, items, expected)| {
            wrong(items, *expected).map(|text| format!("== {name}: {text}"))
        })
        .collect::<Vec<_>>();
    assert!(
        found.is_empty(),
        "{} of {}:\n{}",
        found.len(),
        programs.len(),
        found.join("\n")
    );
}

/// [`assert_verdicts`] of programs written in any layout.
pub(super) fn assert_programs(programs: Vec<(&str, String, Expected)>) {
    let programs = programs
        .into_iter()
        .map(|(name, items, expected)| (name, laid_out(&items), expected))
        .collect::<Vec<_>>();
    assert_verdicts(&programs);
}

/// `items` in the one layout a program has [FORM-1].
pub(super) fn laid_out(items: &str) -> String {
    let rendered = crate::canonical_format(
        &[crate::SourceInput::new("probe.wf", items.as_bytes())],
        crate::FormatGrammar::Program,
        crate::CompilerLimits::default(),
    )
    .unwrap_or_else(|failure| panic!("{failure}\n{items}"));
    String::from_utf8(rendered[0].bytes.to_vec()).expect("text")
}

const FIXED: &str = "rows: &Array<Slots<u8, 8>, 4>, i: u64";
const RUNS: &str = "a: &[Slots<u8, 8>], b: &[Slots<u8, 8>], i: u64";
const BOUNDS: &str = "  requires i < b^.len;\n  requires b^[i].len < a^.len;\n";
const AT_MOST: &str = "  requires a^[b^[i].len].len <= 3_u64;\n";
const RESULT: &str = "  ensures r <= a^[b^[i].len].len;\n";
const INNER: &str = "[b^[i].len]";

fn function(name: &str, head: &str, result: &str, row: &str, contract: &str, body: &str) -> String {
    format!("fn {name}({head}) -> r: {result} {row} contract {{\n{contract}}} {{\n{body}}}\n")
}

/// `lines` one block further in.
fn indented(lines: &str) -> String {
    lines.lines().map(|line| format!("  {line}\n")).collect()
}

/// A callee whose error is 0 and whose value is 0.
const STEP: &str = "fn step(x: u64) -> r: Result<u64, u64> pure contract {
  ensures when Ok(value: v): v == 0_u64;
  ensures when Err(error: e): e == 0_u64;
} {
  if x > 9_u64 {
    return Err<u64, u64>(error: 0_u64);
  }
  return Ok<u64, u64>(value: 0_u64);
}

";

/// [REL-6, ERR-3] the error edge of a propagation owes a clause routed to
/// `Err` and nothing of one routed to `Ok`; a loop's own return owes at what
/// the loop has established there.
#[test]
fn a_routed_read_is_owed_at_the_exits_that_hold_its_variant() {
    let routed = |route: &str, bound: &str, body: &str| {
        STEP.to_owned()
            + &function(
                "probe",
                FIXED,
                "Result<u64, u64>",
                "pure",
                &format!("{bound}  ensures when {route}: x <= rows^[i].len;\n"),
                body,
            )
    };
    let forward = "  let got = propagate step(x: i);\n  return Ok<u64, u64>(value: got);\n";
    let guarded = |limit: &str| {
        format!(
            "  let got = propagate step(x: i);\n  if i < {limit} {{\n    return Ok<u64, u64>(value: got);\n  }}\n  return Err<u64, u64>(error: 1_u64);\n"
        )
    };
    let looped = |test: &str| {
        function(
            "probe",
            FIXED,
            "Option<u64>",
            "pure",
            "  ensures when Some(value: x): x <= rows^[i].len;\n",
            &format!(
                "  for (k in 0_u64..4_u64) {{\n    let next = k + 1_u64;\n    if i {test} {{\n      return Some<u64>(value: 0_u64);\n    }}\n  }}\n  return None<u64>();\n"
            ),
        )
    };
    assert_verdicts(&[
        (
            "the error edge, bounded",
            routed("Err(error: x)", "  requires i < 4_u64;\n", forward),
            Accepted,
        ),
        (
            "the error edge, open",
            routed("Err(error: x)", "", forward),
            Rejected("REL-6", "[i]"),
        ),
        (
            "an Ok route past the error edge",
            routed("Ok(value: x)", "", &guarded("4_u64")),
            Accepted,
        ),
        (
            "an Ok route, one too far",
            routed("Ok(value: x)", "", &guarded("5_u64")),
            Rejected("REL-6", "[i]"),
        ),
        ("a return in a loop", looped("< next"), Accepted),
        (
            "a return in a loop, one too far",
            looped("<= next"),
            Rejected("REL-6", "[i]"),
        ),
    ]);
}

/// [MSR-3] a read through a parameter names the referent it had at entry,
/// whatever the body binds the parameter to, at the version of the exit, and
/// one under the entry former at the version of the entry.
#[test]
fn a_postcondition_s_base_is_read_at_the_version_the_clause_names() {
    let rebound = |row: &str, body: &str| {
        function(
            "probe",
            "rows: &[Slots<u8, 8>], other: &[Slots<u8, 8>], i: u64",
            "Option<u64>",
            row,
            "  ensures when Some(value: v): v <= rows^[i].len;\n",
            body,
        )
    };
    let shrunk = |base: &str| {
        function(
            "probe",
            "rows: &Slots<Slots<u8, 8>, 4>, i: u64",
            "u64",
            "writes(rows.last), writes(rows.len)",
            &format!("  requires i < rows^.len;\n  ensures r <= {base}^[i].len;\n"),
            "  let last = take_back(window: rows);\n  return 0_u64;\n",
        )
    };
    let tail = "    return Some<u64>(value: 0_u64);\n  }\n  return None<u64>();\n";
    assert_verdicts(&[
        (
            "tested before the rebinding",
            rebound(
                "reads(rows.len)",
                &format!(
                    "  let inside = i < rows^.len;\n  set rows = &other^[0_u64..0_u64];\n  if inside {{\n{tail}"
                ),
            ),
            Accepted,
        ),
        (
            "tested through the rebound name",
            rebound(
                "reads(other)",
                &format!("  set rows = &other^[0_u64..other^.len];\n  if i < rows^.len {{\n{tail}"),
            ),
            Rejected("REL-6", "[i]"),
        ),
        (
            "the entry read after the last row is taken",
            shrunk("entry(rows)"),
            Accepted,
        ),
        (
            "the exit read after the last row is taken",
            shrunk("rows"),
            Rejected("REL-6", "[i]"),
        ),
    ]);
}

/// [MSR-3, REL-4] the inner read of a nested subscript has its own version:
/// a body that lengthens the inner row leaves a bound over its entry length
/// saying nothing of its exit length.
#[test]
fn a_nested_offset_is_read_at_its_own_version() {
    let grown = |bound: &str, inner: &str| {
        function(
            "probe",
            RUNS,
            "u64",
            "writes(b)",
            &format!(
                "  requires i < b^.len;\n  requires b^[i].len < 7_u64;\n{bound}  ensures r <= a^[{inner}^[i].len].len;\n"
            ),
            "  place_back(window: &b^[i], value: 0_u8);\n  return 0_u64;\n",
        )
    };
    let below = "  requires b^[i].len < a^.len;\n";
    assert_verdicts(&[
        (
            "the exit length, bounded at entry alone",
            grown(below, "b"),
            Rejected("REL-6", INNER),
        ),
        (
            "the exit length, bounded by the most it reaches",
            grown("  requires 7_u64 < a^.len;\n", "b"),
            Accepted,
        ),
        ("the entry length", grown(below, "entry(b)"), Accepted),
        (
            "the entry length, unbounded",
            grown("", "entry(b)"),
            Rejected("REL-6", "[entry(b)^[i].len]"),
        ),
    ]);
}

/// [CALL-6, MSR-3] a caller learns the nested postcondition of the lengths
/// the call left, not of those it began with.
#[test]
fn a_caller_reads_a_nested_postcondition_after_the_call() {
    let lengthen = function(
        "lengthen",
        RUNS,
        "u64",
        "writes(b)",
        "  requires i < b^.len;\n  requires b^[i].len < 7_u64;\n  requires 7_u64 < a^.len;\n  ensures r <= a^[b^[i].len].len;\n",
        "  place_back(window: &b^[i], value: 0_u8);\n  return 0_u64;\n",
    );
    let caller = |before: &str, after: &str| {
        lengthen.clone()
            + "\n"
            + &function(
                "probe",
                RUNS,
                "u64",
                "reads(a), writes(b)",
                "  requires i < b^.len;\n  requires b^[i].len < 7_u64;\n  requires 7_u64 < a^.len;\n",
                &format!("{before}  let w = lengthen(a: a, b: b, i: i);\n{after}"),
            )
    };
    let read = "  let n = b^[i].len;\n";
    assert_verdicts(&[
        (
            "the length after the call",
            caller(
                "",
                &format!(
                    "{read}  if n < a^.len {{\n    return a^[n].len - w;\n  }}\n  return 0_u64;\n"
                ),
            ),
            Accepted,
        ),
        (
            "the length before the call",
            caller(read, "  return a^[n].len - w;\n"),
            Rejected("OP-17", "a^[n].len - w"),
        ),
    ]);
}

/// A requirement that names every element of `runs` and bounds none, so that a
/// call may read one in its contract [EFF-5].
fn held(runs: &str) -> String {
    format!("  requires forall held_{runs}(k in 0_u64..0_u64): {runs}^[k].len <= 3_u64;\n")
}

/// [REL-3, REL-6] a recursive call, a spawned call and each concrete
/// instance of a generic function owe the nested requirement.
#[test]
fn every_kind_of_call_owes_a_nested_requirement() {
    let recursive = |next: &str| {
        function(
            "probe",
            &format!("{RUNS}, n: u64"),
            "u64",
            "pure",
            &format!("{BOUNDS}{AT_MOST}{}{}", held("a"), held("b")),
            &format!(
                "  if 0_u64 < n {{\n    let m = n - 1_u64;\n    return probe(a: a, b: b, i: {next}, n: m);\n  }}\n  return 0_u64;\n"
            ),
        )
    };
    let owned = "a: Array<Slots<u8, 8>, 9>, b: Array<Slots<u8, 8>, 4>";
    let short = "  requires a[b[0_u64].len].len <= 3_u64;\n";
    let spawned = |width: &str| {
        let waiting = function(
            "narrow",
            owned,
            "u64",
            "pure waits",
            short,
            "  return 0_u64;\n",
        );
        let body =
            "  let w = spawn narrow(a: move a, b: move b);\n  let seen = w;\n  return seen;\n";
        format!(
            "{waiting}\n{}",
            function(
                "probe",
                owned,
                "u64",
                "pure waits",
                &short.replace("3_u64", width),
                body
            )
        )
    };
    let sized = |width: &str| {
        format!(
            "fn narrow<const n: u64>(a: &Array<Slots<u8, 8>, n>, b: &[Slots<u8, 8>], i: u64) -> r: u64 pure contract {{\n  requires i < b^.len;\n  requires b^[i].len < n;\n{AT_MOST}}} {{\n  return 0_u64;\n}}\n\nfn probe(a: &Array<Slots<u8, 8>, 5>, b: &[Slots<u8, 8>], i: u64) -> r: u64 pure contract {{\n  requires i < b^.len;\n  requires b^[i].len < 5_u64;\n  requires a^[b^[i].len].len <= {width};\n}} {{\n  return narrow::<5>(a: a, b: b, i: i);\n}}\n"
        )
    };
    let call = "narrow::<5>(a: a, b: b, i: i)";
    assert_verdicts(&[
        (
            "a recursive call at the same place",
            recursive("i"),
            Accepted,
        ),
        (
            "a recursive call at another place",
            recursive("0_u64"),
            Rejected("REL-6", "probe(a: a, b: b, i: 0_u64, n: m)"),
        ),
        ("a spawned call", spawned("3_u64"), Accepted),
        (
            "a spawned call, one too long",
            spawned("4_u64"),
            Rejected("REL-6", ""),
        ),
        ("a generic instance", sized("3_u64"), Accepted),
        (
            "a generic instance, one too long",
            sized("4_u64"),
            Rejected("REL-6", call),
        ),
    ]);
}

/// [REL-3, TYPE-12] a nested requirement that is the whole contract, bounded
/// by what the types say: a window of capacity 8 holds at most 8.
#[test]
fn a_nested_requirement_stands_on_what_the_types_say() {
    let sized = |mode: &str, deref: &str, count: &str| {
        format!(
            "fn probe(a: {mode}Array<Slots<u8, 8>, {count}>, b: {mode}Array<Slots<u8, 8>, 4>) -> r: u64 pure contract {{\n  requires a{deref}[b{deref}[0_u64].len].len <= 3_u64;\n}} {{\n  return 0_u64;\n}}\n"
        )
    };
    let paged = |bound: &str| {
        format!(
            "fn probe(p: &Paged<u64>, b: &[Slots<u8, 8>], i: u64) -> r: u64 pure contract {{\n  requires i < b^.len;\n{bound}  ensures r <= p^.pages[b^[i].len].len;\n}} {{\n  return 0_u64;\n}}\n"
        )
    };
    assert_verdicts(&[
        ("references, nine rows", sized("&", "^", "9"), Accepted),
        (
            "references, eight rows",
            sized("&", "^", "8"),
            Rejected("REL-6", "[b^[0_u64].len]"),
        ),
        ("values, nine rows", sized("", "", "9"), Accepted),
        (
            "values, eight rows",
            sized("", "", "8"),
            Rejected("REL-6", "[b[0_u64].len]"),
        ),
        (
            "a page, bounded",
            paged("  requires b^[i].len < p^.pages.len;\n"),
            Accepted,
        ),
        ("a page, unbounded", paged(""), Rejected("REL-6", INNER)),
    ]);
}

/// [REL-5, STATE-1] condition 7 asks no exit of a function whose entry state
/// a nested requirement makes contradictory, and asks one where it does not.
#[test]
fn a_nested_requirement_can_make_the_entry_contradictory() {
    let source = |least: &str| {
        function(
            "probe",
            RUNS,
            "Option<u64>",
            "pure",
            &format!(
                "{BOUNDS}  requires {least} <= a^[b^[i].len].len;\n{AT_MOST}  ensures when Some(value: v): v == 0_u64;\n"
            ),
            "  return None<u64>();\n",
        )
    };
    let failure = judge(&format!("{}{MAIN}", source("3_u64"))).expect_err("no exit returns Some");
    assert_eq!(failure.rule_id(), Some("REL-5"), "{failure}");
    assert_verdicts(&[("a contradictory entry", source("4_u64"), Accepted)]);
}

/// [REL-3] a range requirement and a nested one of one contract each hold for
/// those written after them.
#[test]
fn a_nested_requirement_follows_a_range_requirement() {
    let every = "  requires forall every(j in 0_u64..b^.len): b^[j].len < a^.len;\n";
    let within = "  requires i < b^.len;\n";
    let source =
        |contract: &str| function("probe", RUNS, "u64", "pure", contract, "  return 0_u64;\n");
    let narrow = function(
        "narrow",
        RUNS,
        "u64",
        "pure",
        &format!("{every}{within}{AT_MOST}"),
        "  return 0_u64;\n",
    );
    let caller = |contract: &str| {
        format!(
            "{narrow}\n{}",
            function(
                "probe",
                RUNS,
                "u64",
                "pure",
                contract,
                "  return narrow(a: a, b: b, i: i);\n"
            )
        )
    };
    assert_verdicts(&[
        (
            "bounded by the range before it",
            source(&format!("{every}{within}{AT_MOST}")),
            Accepted,
        ),
        (
            "bounded by the range after it",
            source(&format!("{within}{AT_MOST}{every}")),
            Rejected("REL-6", INNER),
        ),
        (
            "a caller with both",
            caller(&format!("{every}{within}{AT_MOST}")),
            Accepted,
        ),
        (
            "a caller without the nested one",
            caller(&format!("{every}{within}{}", held("a"))),
            Rejected("REL-6", "narrow(a: a, b: b, i: i)"),
        ),
        (
            "a caller without the range",
            caller(&format!("{BOUNDS}{AT_MOST}{}", held("b"))),
            Rejected("REL-6", "narrow(a: a, b: b, i: i)"),
        ),
    ]);
}

/// [EFF-5, OWN-7] the inner read of a nested requirement is a read of its own
/// row alone, at the position the call gives, so a write of another row is
/// apart from it and a write of that row is not. A row no fact tells apart is
/// named as the callee's clause reads it, with the caller's arguments.
#[test]
fn a_written_row_meets_the_inner_read_of_a_nested_requirement() {
    let types = "struct Cursor {\n  slot: u64;\n}\n\n";
    let source = |read: &str, field: bool, tested: bool, given: &str, row: &str| {
        let (head, offset, name, reads) = if field {
            ("at: &Cursor", "at^.slot", "at", "reads(at.slot), ")
        } else {
            ("i: u64", "i", "i", "")
        };
        let reads = if tested { reads } else { "" };
        let mark = function(
            "mark",
            &format!(
                "a: &Array<Slots<u8, 8>, 9>, b: &Array<Slots<u8, 8>, 8>, {head}, row: &Slots<u8, 8>"
            ),
            "u64",
            "writes(row.len), writes(row.next)",
            &format!(
                "  requires {offset} < 8_u64;\n  requires {};\n  requires row^.len < row^.cap;\n",
                read.replace("OFFSET", offset)
            ),
            "  place_back(window: row, value: 0_u8);\n  return 0_u64;\n",
        );
        let call = format!(
            "  if rows^[{row}].len < 8_u64 {{\n    return mark(a: &a, b: rows, {name}: {given}, row: &rows^[{row}]);\n  }}\n"
        );
        let body = if tested {
            format!("  if {offset} < 5_u64 {{\n{}  }}\n", indented(&call))
        } else {
            call
        };
        let of_rows = |offset: &str| {
            format!(
                "  requires {};\n",
                read.replace("a^", "a")
                    .replace("b^", "rows^")
                    .replace("OFFSET", offset)
            )
        };
        let probe = function(
            "probe",
            &format!("a: Array<Slots<u8, 8>, 9>, rows: &Array<Slots<u8, 8>, 8>, {head}"),
            "u64",
            &format!("{reads}writes(rows)"),
            &format!(
                "  requires {offset} < 8_u64;\n{}{}",
                of_rows(offset),
                of_rows("0_u64")
            ),
            &format!("{body}  return 0_u64;\n"),
        );
        format!("{types}{mark}\n{probe}")
    };
    let nested = "a^[b^[OFFSET].len].len <= 3_u64";
    // The same reads of `b` in a clause with no nested read.
    let flat = "b^[OFFSET].len <= 7_u64";
    // [EFF-5] `probe` owns `a`, so only the read of its rows lies below one of
    // its reference parameters.
    let owned = |source: String| {
        assert!(source.contains("probe(a: Array<") && source.contains("mark(a: &a,"));
        source
    };
    // With `a` its own reference parameter the call asks whether `probe`'s
    // contract names the nested read.
    let passed_on = owned(source(nested, false, false, "0_u64", "5_u64"))
        .replace("probe(a: Array<", "probe(a: &Array<")
        .replace("a[rows^", "a^[rows^")
        .replace("mark(a: &a,", "mark(a: a,");
    let named = "requires a^[rows^[0_u64].len].len";
    assert!(passed_on.contains(named));
    let another_row = passed_on.replace(named, "requires a^[rows^[1_u64].len].len");
    // The row the contract speaks of is not the one the call passes.
    let written_before = passed_on.replacen(
        "  if rows^[5_u64].len < 8_u64 {",
        "  if rows^[0_u64].len < 8_u64 {\n    place_back(window: &rows^[0_u64], value: 0_u8);\n  }\n  if rows^[5_u64].len < 8_u64 {",
        1,
    );
    assert_ne!(written_before, passed_on);
    assert_verdicts(&[
        (
            "flat, a tested row",
            source(flat, false, true, "i", "5_u64"),
            Accepted,
        ),
        (
            "flat, a row a field selects, tested",
            source(flat, true, true, "at", "5_u64"),
            Accepted,
        ),
        (
            "two literal rows",
            source(nested, false, false, "0_u64", "5_u64"),
            Accepted,
        ),
        (
            "two literal rows, the outer rows passed on",
            passed_on,
            Accepted,
        ),
        (
            "the contract names another row",
            another_row,
            Rejected("EFF-5", ""),
        ),
        ("the row is written before the call", written_before, Stops),
        (
            "one literal row",
            source(nested, false, false, "0_u64", "0_u64"),
            Rejected("EFF-5", ""),
        ),
        (
            "a tested row",
            source(nested, false, true, "i", "5_u64"),
            Accepted,
        ),
        (
            "an untested row",
            source(nested, false, false, "i", "5_u64"),
            Rejected("EFF-5", ""),
        ),
        (
            "a row a field selects, tested",
            source(nested, true, true, "at", "5_u64"),
            Accepted,
        ),
        (
            "a row a field selects, untested",
            source(nested, true, false, "at", "5_u64"),
            Rejected("EFF-5", ""),
        ),
    ]);
    let untested = format!("{}{MAIN}", source(nested, true, false, "at", "5_u64"));
    let failure = judge(&untested)
        .expect_err("nothing tells the two rows apart")
        .to_string();
    assert!(
        failure.contains("residual: rows^[5_u64].len and rows^[at^.slot].len require their captured indices to be distinct"),
        "{failure}"
    );
}

/// [REL-6] of the clauses one exit or one call owes and does not derive, the
/// first in written order is named, nested or not.
#[test]
fn the_first_clause_in_written_order_is_named() {
    let flat = "  ensures r <= 8_u64;\n";
    let exit =
        |contract: &str| function("probe", RUNS, "u64", "pure", contract, "  return 9_u64;\n");
    let nested_first = exit(&format!("{BOUNDS}{RESULT}{flat}"));
    let nested_last = exit(&format!("{BOUNDS}{flat}{RESULT}"));
    let fixed = "a: &Array<Slots<u8, 8>, 9>, b: &Array<Slots<u8, 8>, 4>, n: u64";
    let nested = "  requires a^[b^[0_u64].len].len <= 3_u64;\n";
    let plain = "  requires n <= 5_u64;\n";
    let ranged = "  requires forall low(j in 0_u64..4_u64): b^[j].len <= 3_u64;\n";
    let call = |contract: &str| {
        format!(
            "{}\n{}",
            function(
                "narrow",
                fixed,
                "u64",
                "pure",
                contract,
                "  return 0_u64;\n"
            ),
            function(
                "probe",
                fixed,
                "u64",
                "pure",
                &format!("{}{}  ensures r <= 8_u64;\n", held("a"), held("b")),
                "  let w = narrow(a: a, b: b, n: n);\n  return 0_u64;\n"
            )
        )
    };
    let mut found = Vec::new();
    for (name, items, clause) in [
        (
            "an exit, nested first",
            nested_first,
            "ensures r <= a^[b^[i].len].len",
        ),
        ("an exit, nested last", nested_last, "ensures r <= 8_u64"),
        (
            "a call, nested first",
            call(&format!("{nested}{plain}")),
            "requires a^[b^[0_u64].len].len <= 3_u64",
        ),
        (
            "a call, range first",
            call(&format!("{ranged}{plain}")),
            "requires forall low",
        ),
        (
            "a call, nested last",
            call(&format!("{plain}{nested}")),
            "requires n <= 5_u64",
        ),
    ] {
        let failure = judge(&format!("{items}{MAIN}")).expect_err(&items);
        let text = failure.to_string();
        let named = text
            .lines()
            .find(|line| line.starts_with("  clause: "))
            .unwrap_or_default();
        if failure.rule_id() != Some("REL-6") || !named.contains(clause) {
            found.push(format!("== {name}: expected {clause}\n{text}"));
        }
    }
    assert!(found.is_empty(), "{}", found.join("\n"));
}

/// [STATE-5, STATE-3] a loop header's nested read is owed at each input, over
/// the lengths that input brings: a body that lengthens the inner row leaves
/// it unproved.
#[test]
fn a_header_s_nested_read_follows_the_writes_of_its_body() {
    let source = |body: &str, row: &str| {
        function(
            "probe",
            RUNS,
            "u64",
            row,
            &format!("{BOUNDS}{AT_MOST}"),
            &format!(
                "  let n = 0_u64;\n  loop @l (\n    invariant low: a^[b^[i].len].len <= 3_u64\n  ) {{\n    set n = n +wrap 1_u64;\n    if n > 4_u64 {{\n      break @l;\n    }}\n{body}  }}\n  return 0_u64;\n"
            ),
        )
    };
    let grow = |at: &str| {
        format!(
            "    if b^[{at}].len < 8_u64 {{\n      place_back(window: &b^[{at}], value: 0_u8);\n    }}\n"
        )
    };
    assert_verdicts(&[
        ("a body that writes nothing", source("", "pure"), Accepted),
        (
            "a body that lengthens the row",
            source(&grow("i"), "writes(b)"),
            Rejected("REL-6", INNER),
        ),
        (
            "a body that lengthens some row",
            source(
                &format!("    if n < b^.len {{\n{}    }}\n", indented(&grow("n"))),
                "writes(b)",
            ),
            Rejected("REL-6", INNER),
        ),
    ]);
}

/// [REL-1, MSR-1, PRF-1] no shape of a measured place whose offset is read
/// below a subscript ends the compiler, in each place a relation is written.
/// A local invariant over one is judged, owing that the outer
/// subscript is in bounds [REL-6], which the types of `x` and `y` show; a
/// step scaled by a literal or naming a plain invariant is no form of the
/// grammar [GRAM-4].
#[test]
fn no_shape_of_a_nested_measure_offset_ends_the_compiler() {
    let head = "a: &[Slots<u8, 8>], b: &[Slots<u8, 8>], c: &[u64], p: &Paged<u64>, x: Array<Slots<u8, 8>, 9>, y: Array<Slots<u8, 8>, 4>";
    let bounds = "  requires 0_u64 < a^.len;\n  requires 0_u64 < b^.len;\n  requires 0_u64 < c^.len;\n  requires 0_u64 < p^.pages.len;\n";
    let mut found = Vec::new();
    let unbounded = Rejected("REL-6", "");
    for (read, judged) in [
        ("a^[c^[0_u64]].len", unbounded),
        ("a^[b^[0_u64].len].cap", unbounded),
        ("a^[b^[a^[0_u64].len].len].len", unbounded),
        ("a^[p^.pages[0_u64].len].len", unbounded),
        ("x[y[0_u64].len].len", Accepted),
    ] {
        for (statement, expected) in [
            (format!("  invariant low: 0_u64 <= {read};\n"), judged),
            (
                format!("  invariant low: 0_u64 <= 2_u64 * {read} + 1_u64;\n"),
                judged,
            ),
            (
                format!(
                    "  invariant low: 0_u64 <= 1_u64 {{\n    use 2 times (0_u64 <= {read});\n  }}\n"
                ),
                Rejected("GRAM-4", "2"),
            ),
            (
                format!(
                    "  for (\n    k in 0_u64..4_u64,\n    invariant low: 0_u64 <= {read}\n  ) {{\n    invariant again: 0_u64 <= k {{\n      use low;\n    }}\n  }}\n"
                ),
                Rejected("GRAM-4", ";"),
            ),
        ] {
            let source = format!(
                "{}{MAIN}",
                function(
                    "probe",
                    head,
                    "u64",
                    "pure",
                    bounds,
                    &format!("{statement}  return 0_u64;\n")
                )
            );
            let verdict = std::panic::catch_unwind(|| judge(&source));
            let right = match (expected, &verdict) {
                (Accepted, Ok(Ok(()))) => true,
                (Rejected(rule, _), Ok(Err(failure))) => failure.rule_id() == Some(rule),
                (Stops, Ok(Err(failure))) => failure.kind() == CompilationFailureKind::Unsupported,
                _ => false,
            };
            if !right {
                let text = verdict.map_or_else(
                    |_| "panicked".to_owned(),
                    |verdict| {
                        verdict
                            .map_or_else(|failure| failure.to_string(), |()| "accepted".to_owned())
                    },
                );
                found.push(format!("== {statement}{text}"));
            }
        }
    }
    assert!(found.is_empty(), "{}:\n{}", found.len(), found.join("\n"));
}

/// A type invariant is a contract clause of its type: one with a nested
/// subscript holds of each value the type takes [INV-2]. The inner
/// length is at most 8, below the outer array's 9.
#[test]
fn a_type_invariant_s_nested_subscript_is_judged() {
    let source = |bound: &str| {
        format!(
            "struct Pair {{\n  a: Array<Slots<u8, 8>, 9>;\n  b: Array<Slots<u8, 8>, 4>;\n  invariant low(pair): pair.a[pair.b[0_u64].len].len <= {bound}_u64;\n}}\n\nfn probe(pair: Pair) -> r: unit pure {{\n  invariant inner: pair.a[pair.b[0_u64].len].len <= 3_u64;\n  return unit;\n}}\n{MAIN}"
        )
    };
    super::assert_accepted(&source("3"));
    let source = source("4");
    let (failure, _) = super::rejected(&source);
    assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
}

/// [REL-4, REL-3] a page's length below a nested selector is read in a local
/// invariant with the value its selector has there: unbounded it is refused,
/// and what held of the page selected before a write of the selector's row
/// says nothing of the one selected after.
#[test]
fn a_page_below_a_nested_selector_is_bounded_and_read_where_it_is_written() {
    let page = "p^.pages[b^[0_u64].len].len";
    let source = |bound: &str, body: &str| {
        let row = if body.contains("place_back") {
            "reads(p), writes(b)"
        } else {
            "pure"
        };
        function(
            "probe",
            "p: &Paged<u64>, b: &[Slots<u8, 8>]",
            "u64",
            row,
            &format!("  requires 0_u64 < b^.len;\n{bound}"),
            &format!("{body}  return 0_u64;\n"),
        )
    };
    let bound = "  requires b^[0_u64].len < p^.pages.len;\n";
    let low = format!("  invariant low: 0_u64 <= {page};\n");
    let across = |write: &str| {
        format!(
            "  let n = b^[0_u64].len;\n  if n < 7_u64 {{\n    if p^.pages[n].len <= 3_u64 {{\n      invariant low: {page} <= 3_u64;\n{write}      invariant again: {page} <= 3_u64;\n      return n;\n    }}\n  }}\n"
        )
    };
    let write = "      place_back(window: &b^[0_u64], value: 0_u8);\n";
    let wide = "  requires b^[0_u64].len < 8_u64;\n  requires 8_u64 < p^.pages.len;\n";
    let mut found = Vec::new();
    for (name, items, accepted) in [
        ("bounded", source(bound, &low), true),
        ("unbounded", source("", &low), false),
        (
            "read again after a write",
            source(wide, &across(write)),
            false,
        ),
    ] {
        let verdict = judge(&format!("{items}{MAIN}"));
        let right = match &verdict {
            Ok(()) => accepted,
            Err(failure) => !accepted && failure.rule_id() == Some("REL-6"),
        };
        if !right {
            found.push(format!(
                "== {name}: {}\n{items}",
                verdict.map_or_else(|failure| failure.to_string(), |()| "accepted".to_owned())
            ));
        }
    }
    assert!(found.is_empty(), "{}", found.join("\n"));
}

/// [DIAG-1, DIAG-5, REL-3] where the argument is a borrow of a place, a
/// borrow held, a value moved or a position, the guard the rejection of a call
/// offers is source the caller can write there, and the call it encloses is
/// accepted.
#[test]
fn the_guard_a_rejected_call_offers_can_be_written_around_it() {
    let row = "Array<Slots<u8, 8>, 9>";
    let rows = "  requires forall held(k in 0_u64..0_u64): rows^[k][0_u64].len <= 3_u64;\n";
    let mut found = Vec::new();
    for (name, generics, parameters, contract, head, bound, reads, call) in [
        (
            "an element borrowed",
            "",
            format!("a: &{row}"),
            "  requires a^[0_u64].len <= 3_u64;\n",
            format!("rows: &Array<{row}, 4>, j: u64"),
            format!("  requires j < 4_u64;\n{rows}"),
            "reads(rows)",
            "narrow(a: &rows^[j])",
        ),
        (
            "a nested read of an element borrowed",
            "",
            format!("a: &{row}"),
            "  requires a^[a^[0_u64].len].len <= 3_u64;\n",
            format!("rows: &Array<{row}, 4>, j: u64"),
            format!("  requires j < 4_u64;\n{rows}"),
            "reads(rows)",
            "narrow(a: &rows^[j])",
        ),
        (
            "a value moved",
            "",
            format!("a: {row}"),
            "  requires a[0_u64].len <= 3_u64;\n",
            format!("b: {row}"),
            String::new(),
            "pure",
            "narrow(a: move b)",
        ),
        (
            "a definition",
            "",
            format!("a: &{row}"),
            "  define first = a^[0_u64].len;\n  requires first <= 3_u64;\n",
            format!("b: &{row}"),
            held("b"),
            "reads(b)",
            "narrow(a: b)",
        ),
        (
            "a const generic",
            "<const n: u64>",
            format!("a: &{row}"),
            "  requires a^[0_u64].len <= n;\n",
            format!("b: &{row}"),
            held("b"),
            "reads(b)",
            "narrow::<5>(a: b)",
        ),
        (
            "a position given",
            "",
            format!("a: &{row}, i: u64"),
            "  requires i < 9_u64;\n  requires a^[i].len <= 3_u64;\n",
            format!("b: &{row}, k: u64"),
            format!("  requires k < 9_u64;\n{}", held("b")),
            "reads(b)",
            "narrow(a: b, i: k)",
        ),
    ] {
        let source = |row: &str, body: &str| {
            let contract_of = if bound.is_empty() {
                String::new()
            } else {
                format!(" contract {{\n{bound}}}")
            };
            format!(
                "fn narrow{generics}({parameters}) -> r: u64 pure contract {{\n{contract}}} {{\n  return 0_u64;\n}}\n\nfn probe({head}) -> r: u64 {row}{contract_of} {{\n{body}  return 0_u64;\n}}\n{MAIN}"
            )
        };
        let plain = format!("  let w = {call};\n");
        let first = source("pure", &plain);
        let text = judge(&first).expect_err(&first).to_string();
        let guard = text
            .split_once("with `if ")
            .and_then(|(_, rest)| rest.split_once(" { ... }`"))
            .map(|(guard, _)| guard);
        let Some(guard) = guard.filter(|_| text.contains("error[REL-6]")) else {
            found.push(format!("== {name}: no guard\n{text}"));
            continue;
        };
        // The block returns, so that a value moved in it is not live on one
        // of two paths that meet.
        let guarded = source(
            reads,
            &format!(
                "  if {guard} {{\n{}    return 0_u64;\n  }}\n",
                indented(&plain)
            ),
        );
        if let Err(failure) = judge(&guarded) {
            found.push(format!("== {name}: {text}\nguarded: {failure}\n{guarded}"));
        }
    }
    assert!(
        found.is_empty(),
        "{} of 6:\n{}",
        found.len(),
        found.join("\n")
    );
}

/// [DIAG-4, REL-6] the order of one call's requirements does not reach over
/// another call: of two calls that fail, the first in source order is named.
#[test]
fn the_first_failing_call_is_named_whichever_of_its_requirements_fails() {
    let fixed = "a: &Array<Slots<u8, 8>, 9>, b: &Array<Slots<u8, 8>, 4>, n: u64";
    let narrow = function(
        "narrow",
        fixed,
        "u64",
        "pure",
        "  requires n <= 5_u64;\n  requires a^[b^[0_u64].len].len <= 3_u64;\n",
        "  return 0_u64;\n",
    );
    let (nested, plain) = ("narrow(a: a, b: b, n: 0_u64)", "narrow(a: a, b: b, n: n)");
    let source = |first: &str, second: &str| {
        format!(
            "{narrow}\n{}",
            function(
                "probe",
                fixed,
                "u64",
                "pure",
                &format!("{}{}  ensures r <= 8_u64;\n", held("a"), held("b")),
                &format!("  let v = {first};\n  let w = {second};\n  return 0_u64;\n")
            )
        )
    };
    assert_verdicts(&[
        (
            "the nested requirement first",
            source(nested, plain),
            Rejected("REL-6", nested),
        ),
        (
            "the plain requirement first",
            source(plain, nested),
            Rejected("REL-6", plain),
        ),
    ]);
}
