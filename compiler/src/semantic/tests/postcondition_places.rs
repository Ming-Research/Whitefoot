//! [STATE-1, REL-3] the places a postcondition forms at its selected returns:
//! each subscript owes [OP-4] there, judged over the formal offset's entry
//! value and, for a base denoting an entry image, that image's length at
//! entry, and each caller substitutes its actual for a formal offset.

use crate::SemanticRule;

use super::super::kernel::sources::obligations::RecordKind;
use super::judged::{Owed, accepted_judgment};
use super::postconditions::{assert_complete, assert_postcondition_unproved};
use super::assert_rule_at;
/// Whether each [OP-4] bound of `function` is derived, in an accepted program.
fn bounds_outcomes(source: &[u8], function: &str) -> Vec<bool> {
    accepted_judgment(source, function)
        .operations
        .iter()
        .filter(|goal| goal.owed == Owed::Record(RecordKind::Bounds))
        .map(|goal| goal.discharged)
        .collect()
}

#[test]
fn entry_reads_in_a_return_and_an_atomic_invariant_cite_the_former() {
    let bump = br#"fn bump(p: &u32) -> old: u32 reads(p), writes(p) {
  set p^ = 1_u32;
  return entry(p)^;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_rule_at(bump, SemanticRule::Rel5, "entry(p)");

    let current = r#"fn f(cell: &Shared<u32>, p: &u32) -> result: unit reads(cell), reads(p), writes(p) waits {
  atomic a = &cell^ {
    invariant held: p^ == p^;
    set a^ = p^;
  }
  set p^ = 1_u32;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_complete(current.as_bytes());
    let entry = current.replace("invariant held: p^", "invariant held: entry(p)^");
    assert_rule_at(entry.as_bytes(), SemanticRule::Rel5, "entry(p)");
}

/// [REL-5] a relation reads its places and evaluates nothing, so the
/// subscript of `rows^[i]` owes no bound at a return: the body's own
/// subscript is the one [OP-4] obligation. The clause itself is formed where
/// the requirements bound `i`, and refused at that subscript where they do
/// not.
#[test]
fn a_postcondition_place_is_formed_once_from_the_requirements() {
    let bounded =
        br#"fn width(rows: &Array<Slots<u8, 8>, 4>, i: u64) -> r: u64 reads(rows) contract {
  requires i < 4_u64;
  ensures r <= rows^[i].len;
} {
  if rows^[0_u64].len > 0_u64 {
    return 0_u64;
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(bounds_outcomes(bounded, "width"), vec![true]);
    let unbounded = String::from_utf8(bounded.to_vec())
        .expect("fixture is text")
        .replace("  requires i < 4_u64;\n", "");
    assert_rule_at(unbounded.as_bytes(), SemanticRule::Rel6, "[i]");
    // A body whose requirements contradict still judges each place, under
    // the contradiction, so its records are answered.
    let uninhabited = String::from_utf8(bounded.to_vec())
        .expect("fixture is text")
        .replace(
            "  requires i < 4_u64;\n",
            "  requires i > 9_u64;\n  requires i < 4_u64;\n",
        );
    assert_complete(uninhabited.as_bytes());
}

/// [REL-3, STATE-2] a formal-valued subscript is the actual of that formal
/// at each call, at both the callee's selected returns and the caller: the
/// body proves `r == rows^[i].len` from its own read of `rows^[i].len`, and
/// of two calls only the one at offset two publishes a relation over
/// element two. Before, the offset was an unknown index on both sides, so
/// the body could not prove the relation and the caller received none.
#[test]
fn a_postcondition_formal_subscript_is_the_actual_at_each_call() {
    let source = |returned: &str| {
        format!(
            r#"fn width(rows: &Array<Slots<u8, 8>, 4>, i: u64) -> r: u64 reads(rows) contract {{
  requires i < 4_u64;
  ensures r == rows^[i].len;
}} {{
  return rows^[i].len;
}}

fn second(rows: &Array<Slots<u8, 8>, 4>) -> r: u64 reads(rows) contract {{
  ensures r == rows^[2_u64].len;
}} {{
  let first = width(rows: rows, i: 1_u64);
  let other = width(rows: rows, i: 2_u64);
  return {returned};
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"#
        )
    };
    assert_complete(source("other").as_bytes());
    assert_postcondition_unproved(source("first").as_bytes());
}

/// [REL-3, STATE-2] a named const actual is a value-determined offset like
/// a literal, so the relation a call publishes is over the element the const
/// names, and only that element: it proves a clause over the const and not
/// one over another element. Before, a named const actual gave no offset and
/// the call published no relation.
#[test]
fn a_named_const_actual_is_the_offset_of_a_postcondition_place() {
    let source = |element: &str| {
        format!(
            r#"const second_row: u64 = 2_u64;

fn width(rows: &Array<Slots<u8, 8>, 4>, i: u64) -> r: u64 reads(rows) contract {{
  requires i < 4_u64;
  ensures r == rows^[i].len;
}} {{
  return rows^[i].len;
}}

fn second(rows: &Array<Slots<u8, 8>, 4>) -> r: u64 reads(rows) contract {{
  ensures r == rows^[{element}].len;
}} {{
  let w = width(rows: rows, i: second_row);
  return w;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"#
        )
    };
    assert_complete(source("second_row").as_bytes());
    assert_complete(source("2_u64").as_bytes());
    assert_postcondition_unproved(source("1_u64").as_bytes());
}

/// [REL-3, STATE-1, MSR-3] the offset of a postcondition place is its formal's
/// entry value: the requirement bounds that value, so the subscript is
/// discharged at every return even after the body rebinds `i` past the
/// length, but the rebinding kills the entry image the relation reads, so
/// the clause is unproved at every return. Without the requirement the
/// entry value is unbounded and [DIAG-1] reports the subscript first.
#[test]
fn a_rebound_offset_formal_leaves_its_postcondition_place_at_entry() {
    let bounded =
        br#"fn width(rows: &Array<Slots<u8, 8>, 4>, i: u64) -> r: u64 pure contract {
  requires i < 4_u64;
  ensures r <= rows^[i].len;
} {
  set i = 9_u64;
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    // The relation reads `i` at entry, and zero is at most every length.
    assert_complete(bounded);
    let unbounded = String::from_utf8(bounded.to_vec())
        .expect("fixture is text")
        .replace("  requires i < 4_u64;\n", "");
    assert_rule_at(unbounded.as_bytes(), SemanticRule::Rel6, "[i]");
    // A range element place is judged the same way.
    assert_complete(
        br#"fn span(rows: &[Slots<u8, 8>], i: u64) -> r: u64 pure contract {
  requires i < rows^.len;
  ensures r <= rows^[i].len;
} {
  set i = 99_u64;
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
    );
}

/// [REL-3, STATE-1] below a formal offset the body has rebound, a base of the
/// return's state is the element at the offset's entry value, which no term
/// names: the bound element zero's requirement gives does not reach it, so
/// the inner subscript is refused. Before, the inner base was read through
/// the rebound `i`, which made it element zero.
#[test]
fn a_subscript_below_a_rebound_offset_reads_no_rebound_element() {
    assert_rule_at(
        br#"fn claim(rows: &Slots<Slots<Slots<u8, 8>, 4>, 4>, i: u64, j: u64) -> r: u64 writes(rows.len), writes(rows.next) contract {
  requires i < rows^.len;
  requires 0_u64 < rows^.len;
  requires rows^.len < rows^.cap;
  requires j < rows^[0_u64].len;
  ensures r <= rows^[i][j].len;
} {
  let fresh = slots_new::<Slots<u8, 8>, 4>();
  place_back(window: rows, value: move fresh);
  set i = 0_u64;
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        SemanticRule::Rel6,
        "[j]",
    );
}

/// [REL-3, STATE-1, MSR-3] a place over an entry image is judged against that
/// image's length at function entry, not the length at the return: an
/// element the body appends does not exist in `entry(rows)^` or in an owned
/// parameter's image, so an index equal to the entry length is refused, and
/// an element the body removes still exists there, so an index one below
/// the entry length is discharged. Before, the append was accepted.
#[test]
fn an_entry_image_place_is_judged_against_its_entry_length() {
    let appended =
        br#"fn grow_claim(rows: &Slots<Slots<u8, 8>, 4>, i: u64) -> r: u64 writes(rows.len), writes(rows.next) contract {
  requires i == rows^.len;
  requires rows^.len < rows^.cap;
  ensures r <= entry(rows)^[i].len;
} {
  let fresh = slots_new::<u8, 8>();
  place_back(window: rows, value: move fresh);
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_rule_at(appended, SemanticRule::Rel6, "[i]");
    let owned = br#"fn grow_own(rows: Slots<Slots<u8, 8>, 4>, i: u64) -> r: u64 pure contract {
  requires i == rows.len;
  requires rows.len < rows.cap;
  ensures r <= rows[i].len;
} {
  let fresh = slots_new::<u8, 8>();
  place_back(window: &rows, value: move fresh);
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_rule_at(owned, SemanticRule::Rel6, "[i]");
    assert_complete(
        br#"fn shrink_claim(rows: &Slots<Slots<u8, 8>, 4>, i: u64) -> r: u64 writes(rows.last), writes(rows.len) contract {
  requires rows^.len > 0_u64;
  requires i + 1_u64 == rows^.len;
  ensures r <= entry(rows)^[i].len;
} {
  let gone = take_back(window: rows);
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
    );
}

/// [REL-3, STATE-1, MSR-3] a range the row only reads is an entry datum, so a
/// place over it denotes the range the parameter received even after the
/// body rebinds the parameter: a bound on the new range's length does not
/// discharge its subscript, and one on the received range's length does.
/// Before, the subscript was judged against the rebound range's length and
/// the first program was accepted.
#[test]
fn a_range_place_is_judged_against_the_range_its_parameter_received() {
    let source = |bounded: &str| {
        format!(
            r#"fn span(rows: &[Slots<u8, 8>], other: &[Slots<u8, 8>], i: u64) -> r: u64 pure contract {{
  requires i < {bounded}^.len;
  ensures r <= rows^[i].len;
}} {{
  set rows = other;
  return 0_u64;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"#
        )
    };
    assert_rule_at(source("other").as_bytes(), SemanticRule::Rel6, "[i]");
    assert_complete(source("rows").as_bytes());
}

/// [REL-6, STATE-1, OP-4] a page selected in a clause place owes its
/// selector's bound at the selected returns, over the state the place
/// denotes: an entry image's page count at entry. A selector one below that
/// count is discharged after the removal kills the count's facts, and one
/// equal to it is refuted. Before, the selector was judged on the count at
/// the return and the first program was refused.
#[test]
fn a_page_selector_in_an_entry_image_place_is_judged_against_the_entry_page_count() {
    let source = |requirement: &str| {
        format!(
            r#"fn f(p: &Paged<Slots<u8, 8>>, k: u64, i: u64) -> r: u64 writes(p) contract {{
{requirement}  requires p^.len > 0_u64;
  ensures r <= entry(p)^.pages[k][i].len;
}} {{
  let last = take_back(window: p);
  return 0_u64;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"#
        )
    };
    assert_complete(
        source("  requires k + 1_u64 == p^.pages.len;\n  requires i + 1_u64 == p^.pages[k].len;\n")
            .as_bytes(),
    );
    assert_rule_at(
        source("  requires k == p^.pages.len;\n").as_bytes(),
        SemanticRule::Rel6,
        "[k]",
    );
}
