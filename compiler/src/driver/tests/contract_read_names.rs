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

/// A write reaches the index a place is named by through a reference or a
/// callee; the place passed on afterwards is another one.
#[test]
fn an_index_written_through_another_name_names_no_place() {
    let source = |body: &str| naming(TWO, "pure", "i + 0_u64", body);
    let bounded = "  if spot < 8_u64 {
    let seen = need(v: v, at: spot);
  }
  return 0_u64;
";
    let pass = "  return need(v: v, at: spot);
";
    assert_verdicts(vec![
        (
            "through a reference",
            source(
                "  let q = &i;
  set q^ = 0_u64;
  return need(v: v, at: i);
",
            ),
            Unnamed,
        ),
        (
            "by a callee",
            source(
                "  clear_it(x: &i);
  if i < 8_u64 {
    let seen = need(v: v, at: i);
  }
  return 0_u64;
",
            ),
            Unnamed,
        ),
        (
            "a copy, through a reference",
            source(&format!(
                "  let spot = i;
  let q = &spot;
  set q^ = 0_u64;
{pass}"
            )),
            Unnamed,
        ),
        (
            "a copy, by a callee",
            source(&format!(
                "  let spot = i;
  clear_it(x: &spot);
{bounded}"
            )),
            Unnamed,
        ),
        (
            "a copy, through a joined reference",
            source(&format!(
                "  let spot = i;
  let other = 0_u64;
  let q = &other;
  if f {{
    set q = &spot;
  }}
  set q^ = 0_u64;
{pass}"
            )),
            Unnamed,
        ),
        (
            "a copy, on one path",
            source(&format!(
                "  let spot = i;
  if f {{
    set spot = j;
  }}
{bounded}"
            )),
            Unnamed,
        ),
        (
            "the place formed before the write",
            source(
                "  let spot = i;
  let x = &v^[spot];
  clear_it(x: &spot);
  return cell(x: x);
",
            ),
            Accepted,
        ),
    ]);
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
            body,
        )
    };
    let bounded = "  if spot < 8_u64 {
    let seen = need(v: v, at: spot);
  }
  return 0_u64;
";
    let pass = "  return need(v: v, at: spot);
";
    assert_verdicts(vec![
        (
            "after a callee's write",
            source(
                "writes(p)",
                &format!(
                    "  clear_it(x: p);
  let spot = p^;
{bounded}"
                ),
            ),
            NeverAccepted,
        ),
        (
            "after a write through a copy",
            source(
                "writes(p)",
                &format!(
                    "  let q = &p^;
  set q^ = 0_u64;
  let spot = p^;
{pass}"
                ),
            ),
            NeverAccepted,
        ),
        (
            "through a reference that may name a local",
            source(
                "reads(p)",
                &format!(
                    "  let zero = 0_u64;
  let q = &p^;
  if f {{
    set q = &zero;
  }}
  let spot = q^;
{bounded}"
                ),
            ),
            NeverAccepted,
        ),
        (
            "through a reference rebound to a local",
            source(
                "reads(p)",
                &format!(
                    "  let zero = 0_u64;
  let first = p^;
  let q = &p^;
  set q = &zero;
  let spot = q^;
{pass}"
                ),
            ),
            NeverAccepted,
        ),
        (
            "before the write",
            source(
                "writes(p)",
                &format!(
                    "  let spot = p^;
  clear_it(x: p);
{pass}"
                ),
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

/// A copy of a value holds the same field, and so does one of which another
/// field was written or one formed of it.
#[test]
fn a_field_of_a_copied_value_names_the_place() {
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
    assert_verdicts(vec![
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
    ]);
}

/// A variable holds the value a `set` gave it, as it does one its `let` gave.
#[test]
fn an_index_assigned_to_a_variable_names_the_place() {
    let source = |body: &str| naming(TWO, "pure", "i + 0_u64", body);
    let pass = "  return need(v: v, at: spot);
";
    assert_verdicts(vec![
        (
            "assigned",
            source(&format!(
                "  let spot = 0_u64;
  set spot = i;
{pass}"
            )),
            Accepted,
        ),
        (
            "another index assigned",
            source(
                "  let spot = i;
  set spot = j;
  if spot < 8_u64 {
    let seen = need(v: v, at: spot);
  }
  return 0_u64;
",
            ),
            Unnamed,
        ),
    ]);
}

/// A table's element at a copy of an index is the element at the index.
#[test]
fn an_index_read_at_a_copied_index_names_the_place() {
    let source = |body: &str| {
        format!(
            "{CALLEES}fn probe(v: &Array<u64, 8>, t: &Array<u64, 8>, i: u64) -> r: u64 reads(t) contract {{
  define at = t^[i];
  requires i < 8_u64;
  requires at < 8_u64;
  requires v^[at] <= 18446744073709551615_u64;
}} {{
{body}  return need(v: v, at: spot);
}}
"
        )
    };
    assert_verdicts(vec![
        (
            "the index",
            source(
                "  let first = t^[0_u64];
  let spot = t^[i];
",
            ),
            Accepted,
        ),
        (
            "a copy",
            source(
                "  let j = i;
  let spot = t^[j];
",
            ),
            Accepted,
        ),
    ]);
}

/// [CONST-2] a named constant in a sum is the integer it holds, as a literal
/// is, whether the callee's clause or the body adds it.
#[test]
fn a_named_constant_in_a_sum_names_the_place() {
    let source = |named: &str, body: &str| {
        let named = format!("{named};\n  requires i <= 2_u64");
        let probe = naming("v: &Array<u64, 8>, i: u64", "pure", &named, body);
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
    let literal = "  let spot = i + 2_u64;
  return need(v: v, at: spot);
";
    let constant = "  let spot = i + two;
  return need(v: v, at: spot);
";
    let scaled = "  let spot = i * two;
  return need(v: v, at: spot);
";
    let field = "  let spot = two + masks.high;
  return need(v: v, at: spot);
";
    let after = "  return next(v: v, at: two);
";
    assert_verdicts(vec![
        ("in the callee's sum", source("3_u64", after), Accepted),
        ("in the body's sum", source("i + 2_u64", constant), Accepted),
        ("in both sums", source("i + two", constant), Accepted),
        (
            "in the contract's sum",
            source("i + two", literal),
            Accepted,
        ),
        ("in a product", source("i * 2_u64", scaled), Accepted),
        ("a field of one", source("5_u64", field), Accepted),
        ("another sum", source("i + 1_u64", constant), Unnamed),
    ]);
}

/// A position computed by an operation that is no sum reads one place in both
/// contracts [EFF-5], whether it is kept or widened to the run: a function that
/// states its callee's own clause over the arguments it passes on names it.
#[test]
fn the_callee_s_own_clause_names_its_place() {
    let source = |define: &str| {
        format!(
            "fn low(v: &Array<u64, 8>, i: u64) -> r: u64 pure contract {{
  define at = {define};
  requires at < 8_u64;
  requires v^[at] <= 18446744073709551615_u64;
}} {{
  return 0_u64;
}}

fn probe(v: &Array<u64, 8>, i: u64) -> r: u64 pure contract {{
  define at = {define};
  requires at < 8_u64;
  requires v^[at] <= 18446744073709551615_u64;
}} {{
  return low(v: v, i: i);
}}
"
        )
    };
    assert_verdicts(vec![
        ("masked", source("iand(i, 3_u64)"), Accepted),
        ("with a bit changed", source("ixor(i, 1_u64)"), Accepted),
    ]);
}

/// [INV-2, REL-3] a parameter takes the invariants its referent carries, those
/// of a part included, so it names what a callee given the part takes.
#[test]
fn a_carried_invariant_names_what_a_callee_of_the_part_takes() {
    let source = |mark: &str, callee: &str, body: &str| {
        format!(
            "struct Span {{
  lo: u64;
  hi: u64;
  invariant ordered(span): span.lo <= span.hi;
}}

struct Frame {{
  span: Span;
  mark: u64;
}}

fn note(span: &Span) -> r: u64 pure{callee} {{
  return 0_u64;
}}

fn probe({mark}) -> r: u64 pure {{
  return note(span: {body});
}}
"
        )
    };
    let beyond = " contract {
  requires span^.hi <= 18446744073709551615_u64;
  requires span^.lo <= 18446744073709551615_u64;
}";
    assert_verdicts(vec![
        ("the whole", source("s: &Span", "", "s"), Accepted),
        ("a field", source("f: &Frame", "", "&f^.span"), Accepted),
        (
            "a field, with clauses over what the invariant reads",
            source("f: &Frame", beyond, "&f^.span"),
            Accepted,
        ),
        (
            "an element",
            source("f: &Array<Span, 4>", "", "&f^[1_u64]"),
            Accepted,
        ),
    ]);
}

/// [EFF-1, REF-4] a range entry stands for the endpoints passed.
#[test]
fn a_row_s_range_names_the_range_at_the_values_passed() {
    let source = |body: &str| {
        format!(
            "fn run(x: &[u64]) -> r: u64 pure contract {{
  requires forall held(k in 0_u64..x^.len): x^[k] <= 18446744073709551615_u64;
}} {{
  return 0_u64;
}}

fn probe(v: &Array<u64, 8>, lo: u64, hi: u64) -> r: u64 reads(v[lo..hi]) contract {{
  requires lo < hi;
  requires hi <= 8_u64;
}} {{
  let x = &v^[lo..hi];
  let first = x^[0_u64];
{body}}}
"
        )
    };
    assert_verdicts(vec![
        (
            "the range",
            source(
                "  return run(x: x);
",
            ),
            Accepted,
        ),
        (
            "the range at copied endpoints",
            source(
                "  let from = lo;
  let to = hi;
  set lo = 0_u64;
  return run(x: &v^[from..to]);
",
            ),
            Accepted,
        ),
        (
            "an endpoint rewritten",
            source(
                "  set lo = 0_u64;
  return run(x: &v^[lo..hi]);
",
            ),
            Unnamed,
        ),
        (
            "the whole run",
            source(
                "  return run(x: &v^[0_u64..8_u64]);
",
            ),
            Unnamed,
        ),
    ]);
}
