//! [EFF-5] a function names each place below its reference parameters that a
//! callee's contract reads, whatever the call writes.
//!
//! The reference is the specification. Clause 1 of [EFF-5] asks for a path at
//! or above the place in the row or the contract; [OWN-7] makes two steps
//! identical when their offsets "are the same values", fixed where the place
//! was formed [REF-1]; [STATE-6] and [MSR-3] read a requirement's places at
//! the entry. So an index names a place by the value it has, however the body
//! came to hold it, and never by a value it had before or has later.

use super::{CompilationFailureKind, CompilerLimits, SourceInput, check};

const MAIN: &str = "
fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

/// What the specification says of a program.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Verdict {
    Accepted,
    /// Refused under [EFF-5].
    Unnamed,
    /// Refused under [EFF-5] too, where the checker may also stop because it
    /// cannot read the position; accepting it is the one wrong answer.
    NeverAccepted,
}
use Verdict::{Accepted, NeverAccepted, Unnamed};

fn assert_verdicts(programs: Vec<(&str, String, Verdict)>) {
    let count = programs.len();
    let wrong = programs
        .into_iter()
        .filter_map(|(name, items, expected)| {
            let written = format!("{items}{MAIN}");
            let source = crate::canonical_format(
                &[SourceInput::new("names.wf", written.as_bytes())],
                crate::FormatGrammar::Program,
                CompilerLimits::default(),
            )
            .unwrap_or_else(|failure| panic!("{name}: {failure}\n{written}"));
            let verdict = check(
                &[SourceInput::new("names.wf", &source[0].bytes)],
                CompilerLimits::default(),
            );
            let right = match (&verdict, expected) {
                (Ok(()), Accepted) => true,
                (Err(failure), Unnamed) => failure.rule_id() == Some("EFF-5"),
                (Err(failure), NeverAccepted) => {
                    failure.rule_id() == Some("EFF-5")
                        || failure.kind() == CompilationFailureKind::Unsupported
                }
                _ => false,
            };
            let found = verdict.map_or_else(|failure| failure.to_string(), |()| "accepted".into());
            (!right).then(|| format!("== {name}: expected {expected:?}, found {found}\n{items}"))
        })
        .collect::<Vec<_>>();
    assert!(
        wrong.is_empty(),
        "{} of {count}:\n{}",
        wrong.len(),
        wrong.join("\n")
    );
}

/// `need` reads the element `at` in its contract alone, and `cell` the one it
/// is given.
const CALLEES: &str = "fn need(v: &Array<u64, 8>, at: u64) -> r: u64 pure contract {
  requires at < 8_u64;
  requires v^[at] <= 18446744073709551615_u64;
} {
  return 0_u64;
}

fn cell(x: &u64) -> r: u64 pure contract {
  requires x^ <= 18446744073709551615_u64;
} {
  return 0_u64;
}

fn clear_it(x: &u64) -> r: unit writes(x) {
  set x^ = 0_u64;
  return unit;
}

";

/// A function of the parameters `head` and the row `row`, which names the
/// element of `v` at `named` and nothing else of it.
fn naming(head: &str, row: &str, named: &str, body: &str) -> String {
    format!(
        "{CALLEES}fn probe({head}) -> r: u64 {row} contract {{
  define at = {named};
  requires at < 8_u64;
  requires v^[at] <= 18446744073709551615_u64;
}} {{
{body}}}
"
    )
}

const TWO: &str = "v: &Array<u64, 8>, w: &Array<u64, 8>, i: u64, j: u64, f: Bool";

/// A write reaches the index a place is named by through a reference, a
/// callee or an exchange; the place passed on afterwards is another one.
#[test]
fn an_index_written_through_another_name_names_no_place() {
    let source = |body: &str| naming(TWO, "pure", "i + 0_u64", body);
    let bounded = |at: &str| {
        format!(
            "  if {at} < 8_u64 {{
    let seen = need(v: v, at: {at});
  }}
  return 0_u64;
"
        )
    };
    let refused = [
        (
            "through a reference",
            "  let q = &i;
  set q^ = 0_u64;
",
            "i",
        ),
        (
            "by a callee",
            "  clear_it(x: &i);
",
            "i",
        ),
        (
            "by an exchange",
            "  swap(first: &i, second: &j);
",
            "i",
        ),
        (
            "a copy, through a reference",
            "  let spot = i;
  let q = &spot;
  set q^ = 0_u64;
",
            "spot",
        ),
        (
            "a copy, by a callee",
            "  let spot = i;
  clear_it(x: &spot);
",
            "spot",
        ),
        (
            "a copy, by an exchange",
            "  let spot = i;
  swap(first: &spot, second: &j);
",
            "spot",
        ),
        (
            "a copy, through a joined reference",
            "  let spot = i;
  let other = 0_u64;
  let q = &other;
  if f {
    set q = &spot;
  }
  set q^ = 0_u64;
",
            "spot",
        ),
        (
            "a copy, on one path",
            "  let spot = i;
  if f {
    set spot = j;
  }
",
            "spot",
        ),
    ];
    let mut programs = refused
        .iter()
        .map(|(name, body, at)| (*name, source(&format!("{body}{}", bounded(at))), Unnamed))
        .collect::<Vec<_>>();
    programs.push((
        "the place formed before the write",
        source(
            "  let spot = i;
  let x = &v^[spot];
  clear_it(x: &spot);
  return cell(x: x);
",
        ),
        Accepted,
    ));
    assert_verdicts(programs);
}

/// What a reference parameter's place held at the call is not what it holds
/// after a write of it, nor what a reference that may name another place reads.
#[test]
fn a_value_read_after_a_write_or_a_join_is_not_the_named_one() {
    let source = |row: &str, body: &str| {
        naming(
            "v: &Array<u64, 8>, p: &u64, f: Bool",
            row,
            "p^ + 0_u64",
            &format!(
                "{body}  if spot < 8_u64 {{
    let seen = need(v: v, at: spot);
  }}
  return 0_u64;
"
            ),
        )
    };
    assert_verdicts(vec![
        (
            "after a callee's write",
            source(
                "writes(p)",
                "  clear_it(x: p);
  let spot = p^;
",
            ),
            NeverAccepted,
        ),
        (
            "after a write through a copy",
            source(
                "writes(p)",
                "  let q = &p^;
  set q^ = 0_u64;
  let spot = p^;
",
            ),
            NeverAccepted,
        ),
        (
            "through a reference that may name a local",
            source(
                "reads(p)",
                "  let zero = 0_u64;
  let q = &p^;
  if f {
    set q = &zero;
  }
  let spot = q^;
",
            ),
            NeverAccepted,
        ),
        (
            "through a reference rebound to a local",
            source(
                "reads(p)",
                "  let zero = 0_u64;
  let first = p^;
  let q = &p^;
  set q = &zero;
  let spot = q^;
",
            ),
            NeverAccepted,
        ),
        (
            "before the write",
            source(
                "writes(p)",
                "  let spot = p^;
  clear_it(x: p);
",
            ),
            Accepted,
        ),
    ]);
}

/// Every place a reference may name is passed on [REF-1], so each needs a
/// name, on each path and in each round.
#[test]
fn every_place_a_joined_reference_passes_on_is_named() {
    let source = |body: &str| naming(TWO, "pure", "0_u64", body);
    assert_verdicts(vec![
        (
            "a parameter rebound to another",
            source(
                "  set v = &w^;
  return need(v: v, at: 0_u64);
",
            ),
            Unnamed,
        ),
        (
            "a parameter rebound on one path",
            source(
                "  if f {
    set v = &w^;
  }
  return need(v: v, at: 0_u64);
",
            ),
            Unnamed,
        ),
        (
            "a parameter rebound for the next round",
            source(
                "  for (k in 0_u64..2_u64) {
    let seen = need(v: v, at: 0_u64);
    set v = &w^;
  }
  return 0_u64;
",
            ),
            Unnamed,
        ),
        (
            "two elements, the second unnamed",
            source(
                "  let x = &v^[0_u64];
  if f {
    set x = &v^[1_u64];
  }
  return cell(x: x);
",
            ),
            Unnamed,
        ),
        (
            "two elements, the first unnamed",
            source(
                "  let x = &v^[1_u64];
  if f {
    set x = &v^[0_u64];
  }
  return cell(x: x);
",
            ),
            Unnamed,
        ),
        (
            "another parameter rebound to the named one",
            source(
                "  set w = &v^;
  return need(v: w, at: 0_u64);
",
            ),
            Accepted,
        ),
        (
            "a local on the other path",
            source(
                "  let own = 3_u64;
  let x = &v^[0_u64];
  if f {
    set x = &own;
  }
  return cell(x: x);
",
            ),
            Accepted,
        ),
    ]);
}

/// A name of a part names nothing above it or beside it [OWN-7], and a place
/// a postcondition reads at its result is the whole run [EFF-5].
#[test]
fn a_named_part_names_neither_the_whole_nor_its_neighbour() {
    let pair = |row: &str, contract: &str, body: &str| {
        format!(
            "struct Pair {{
  left: u64;
  right: u64;
}}

fn whole(p: &Pair) -> r: unit pure contract {{
  requires p^.left <= 18446744073709551615_u64;
  requires p^.right <= 18446744073709551615_u64;
}} {{
  return unit;
}}

fn probe(p: &Pair) -> r: unit {row}{contract} {{
{body}  whole(p: p);
  return unit;
}}
"
        )
    };
    let left = " contract {
  requires p^.left <= 18446744073709551615_u64;
}";
    let found = |contract: &str| {
        format!(
            "fn find(v: &Array<u64, 8>) -> r: u64 pure contract {{
  ensures r < 8_u64;
  ensures v^[r] <= 18446744073709551615_u64;
}} {{
  return 0_u64;
}}

fn probe(v: &Array<u64, 8>) -> r: u64 pure contract {{
{contract}}} {{
  let at = find(v: v);
  return at;
}}
"
        )
    };
    let seen = "  let seen = p^.right;
";
    assert_verdicts(vec![
        ("one field of two", pair("pure", left, ""), Unnamed),
        (
            "the other field in the row",
            pair("reads(p.right)", left, seen),
            Accepted,
        ),
        ("one field read", pair("reads(p.right)", "", seen), Unnamed),
        (
            "one field written",
            pair(
                "writes(p.right)",
                "",
                "  set p^.right = 0_u64;
",
            ),
            Unnamed,
        ),
        (
            "both fields written",
            pair(
                "writes(p.left), writes(p.right)",
                "",
                "  set p^.left = 0_u64;
  set p^.right = 0_u64;
",
            ),
            Accepted,
        ),
        (
            "an element for a result's position",
            found(
                "  requires v^[0_u64] <= 18446744073709551615_u64;
",
            ),
            Unnamed,
        ),
        (
            "every element for a result's position",
            found(
                "  requires forall all_held(k in 0_u64..8_u64): v^[k] <= 18446744073709551615_u64;
",
            ),
            Accepted,
        ),
    ]);
}

/// A row's index stands for its parameter's value at the call [EFF-1].
#[test]
fn a_row_entry_names_the_element_at_the_value_passed() {
    let source = |body: &str| {
        format!(
            "{CALLEES}fn probe(v: &Array<u64, 8>, i: u64, j: u64) -> r: u64 reads(v[i]) contract {{
  requires i < 8_u64;
  requires j < 8_u64;
}} {{
  let first = v^[i];
{body}}}
"
        )
    };
    assert_verdicts(vec![
        (
            "the index",
            source(
                "  return need(v: v, at: i);
",
            ),
            Accepted,
        ),
        (
            "a copy of it",
            source(
                "  let spot = i;
  set i = 0_u64;
  return need(v: v, at: spot);
",
            ),
            Accepted,
        ),
        (
            "the index rewritten",
            source(
                "  set i = 0_u64;
  return need(v: v, at: i);
",
            ),
            Unnamed,
        ),
        (
            "another index",
            source(
                "  return need(v: v, at: j);
",
            ),
            Unnamed,
        ),
        (
            "a sum that is another",
            source(
                "  let spot = 7_u64 - i;
  return need(v: v, at: spot);
",
            ),
            Unnamed,
        ),
        (
            "a sum that is it",
            source(
                "  let less = 7_u64 - i;
  let spot = 7_u64 - less;
  return need(v: v, at: spot);
",
            ),
            Accepted,
        ),
    ]);
}

/// [OWN-7, CONST-2] one value is one position however it is written: a
/// constant, a conversion, or a sum over a const parameter.
#[test]
fn an_index_of_the_same_value_names_the_place() {
    let constant = |named: &str, body: &str| {
        let probe = naming("v: &Array<u64, 8>", "pure", named, body);
        format!(
            "struct Masks {{
  low: u64;
  high: u64;
}}

const two: u64 = 2_u64;

const masks: Masks = Masks(low: 2_u64, high: 3_u64);

fn next(v: &Array<u64, 8>, at: u64) -> r: u64 pure contract {{
  define after = at + 1_u64;
  requires at < 7_u64;
  requires v^[after] <= 18446744073709551615_u64;
}} {{
  return 0_u64;
}}

{probe}"
        )
    };
    let small = |named: &str, body: &str| {
        naming("v: &Array<u64, 8>, i: u8", "pure", named, body).replace(
            "  define at",
            "  define wide = cvt::<u8, u64>(i);
  define at",
        )
    };
    let generic = |body: &str| {
        format!(
            "{CALLEES}fn probe<const n: u64>(v: &Array<u64, 8>) -> r: u64 pure contract {{
  define at = n - 1_u64;
  requires 1_u64 <= n;
  requires n <= 8_u64;
  requires v^[at] <= 18446744073709551615_u64;
}} {{
{body}}}

fn instance(v: &Array<u64, 8>) -> r: u64 reads(v) {{
  let first = v^[0_u64];
  return probe::<4>(v: v);
}}
"
        )
    };
    let literal = "  return need(v: v, at: 2_u64);
";
    let named = "  return need(v: v, at: two);
";
    let after_literal = "  return next(v: v, at: 2_u64);
";
    let after_named = "  return next(v: v, at: two);
";
    assert_verdicts(vec![
        (
            "a constant for a literal",
            constant("2_u64", named),
            Accepted,
        ),
        (
            "a literal for a constant",
            constant("two", literal),
            Accepted,
        ),
        ("a constant's field", constant("masks.low", named), Accepted),
        (
            "another constant's field",
            constant("masks.high", named),
            Unnamed,
        ),
        (
            "a constant in the callee's sum",
            constant("3_u64", after_named),
            Accepted,
        ),
        (
            "a literal in the callee's sum",
            constant("two + 1_u64", after_literal),
            Accepted,
        ),
        (
            "another element by the callee's sum",
            constant("two", after_named),
            Unnamed,
        ),
        (
            "a constant in the body's sum",
            constant(
                "5_u64",
                "  let spot = two + masks.high;
  return need(v: v, at: spot);
",
            ),
            Accepted,
        ),
        (
            "a converted index",
            small(
                "wide + 0_u64",
                "  let spot = cvt::<u8, u64>(i);
  return need(v: v, at: spot);
",
            ),
            Accepted,
        ),
        (
            "a converted index in a sum",
            small(
                "wide + 1_u64",
                "  let grown = cvt::<u8, u64>(i);
  let spot = 1_u64 + grown;
  return need(v: v, at: spot);
",
            ),
            Accepted,
        ),
        (
            "a const parameter's sum",
            generic(
                "  let spot = n - 1_u64;
  return need(v: v, at: spot);
",
            ),
            Accepted,
        ),
        (
            "an element a const parameter does not name",
            generic(
                "  return need(v: v, at: 0_u64);
",
            ),
            Unnamed,
        ),
    ]);
}

/// The same value reaches the call through a variable assigned it, a field of
/// a value formed with it, or an element selected by a copy of its index.
#[test]
fn an_index_kept_in_other_storage_names_the_place() {
    let value = |body: &str| {
        format!(
            "struct Pos {{
  k: u64;
  n: u64;
}}

fn at_pos(v: &Array<u64, 8>, pos: Pos) -> r: u64 pure contract {{
  requires pos.k < 8_u64;
  requires v^[pos.k] <= 18446744073709551615_u64;
}} {{
  return 0_u64;
}}

fn probe(v: &Array<u64, 8>, pos: Pos) -> r: u64 pure contract {{
  requires pos.k < 8_u64;
  requires v^[pos.k] <= 18446744073709551615_u64;
}} {{
{body}}}
"
        )
    };
    let table = |body: &str| {
        format!(
            "{CALLEES}fn probe(v: &Array<u64, 8>, t: &Array<u64, 8>, i: u64) -> r: u64 reads(t[i]) contract {{
  define at = t^[i];
  requires i < 8_u64;
  requires at < 8_u64;
  requires v^[at] <= 18446744073709551615_u64;
}} {{
{body}}}
"
        )
    };
    assert_verdicts(vec![
        (
            "assigned",
            naming(
                TWO,
                "pure",
                "i + 0_u64",
                "  let spot = 0_u64;
  set spot = i;
  return need(v: v, at: spot);
",
            ),
            Accepted,
        ),
        (
            "a value copied whole",
            value(
                "  let other = pos;
  return at_pos(v: v, pos: other);
",
            ),
            Accepted,
        ),
        (
            "a value with another field written",
            value(
                "  set pos.n = 0_u64;
  return at_pos(v: v, pos: pos);
",
            ),
            Accepted,
        ),
        (
            "a value formed of the field",
            value(
                "  let other = Pos(k: pos.k, n: 0_u64);
  return at_pos(v: v, pos: other);
",
            ),
            Accepted,
        ),
        (
            "an element",
            table(
                "  let spot = t^[i];
  return need(v: v, at: spot);
",
            ),
            Accepted,
        ),
        (
            "an element by a copied index",
            table(
                "  let j = i;
  let spot = t^[j];
  return need(v: v, at: spot);
",
            ),
            Accepted,
        ),
    ]);
}
