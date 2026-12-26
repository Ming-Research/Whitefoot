//! [REL-3, REL-4, REL-6] The subscripts a function's own requirement reads,
//! over each kind of base and offset the front end admits there. The expected
//! verdicts follow from the rules: a subscript is defined where its offset
//! lies below its base's length [TYPE-12], in the entry state after the
//! earlier requirements alone. ENT-2 and FN-8 of the active specification owe
//! the same bound at the same place, so its checker, which shares no
//! derivation with the new one, is the second reference: it must accept and
//! reject the same contracts, at the same bytes, citing OP-4.

use super::{KEPT, LOOSE, MAIN, cited_span, judge, rejected, span};
use crate::{CompilationFailure, RuleSet};
use crate::semantic::draft_decisions::{Decision, decisions};

const TYPES: &str = "const second: u64 = 2_u64;

struct Table {
  left: Slots<Slots<u8, 8>, 4>;
  right: Slots<Slots<u8, 8>, 4>;
}

";

/// `probe` with `contract` and `body`, `head` being its generics and
/// parameters.
fn probe(head: &str, row: &str, contract: &str, body: &str) -> String {
    format!("{TYPES}fn probe{head} -> result: u64 {row} contract {{\n{contract}}} {{\n{body}  return 0_u64;\n}}\n{MAIN}")
}

/// The draft's verdict on `source`, the new checker having decided every
/// instance of `probe`.
pub(super) fn decided(source: &str) -> Result<(), CompilationFailure> {
    decided_of(source, "probe")
}

/// [`decided`] of the function `name` instead of `probe`.
pub(super) fn decided_of(source: &str, name: &str) -> Result<(), CompilationFailure> {
    let (verdict, made) = decisions(|| judge(source, RuleSet::Draft));
    let made = made
        .iter()
        .filter(|(function, _)| function.starts_with(name))
        .map(|(_, decision)| decision)
        .collect::<Vec<_>>();
    let accepted = verdict.is_ok();
    let said = verdict.as_ref().map_or_else(ToString::to_string, |()| String::new());
    assert!(!made.is_empty(), "{source}\n{said}");
    assert!(
        made.iter().all(|decision| **decision == Decision::Decided { accepted }),
        "{source}\n{made:?}\n{said}"
    );
    verdict
}

/// The value of `field` in a printed rejection.
pub(super) fn field<'t>(text: &'t str, field: &str) -> &'t str {
    let start = text.find(&format!("\n  {field}: ")).unwrap_or_else(|| panic!("no {field}: {text}")) + field.len() + 5;
    text[start..].lines().next().unwrap_or_default()
}

const ROWS: &str = "(rows: &[Slots<u8, 8>], at: u64)";
const NESTED: &str = "(rows: &[Slots<Slots<u8, 8>, 4>], i: u64, k: u64)";
const READ: &str = "  requires rows^[at].len >= 1_u64;\n";

#[test]
fn a_requirement_s_subscript_is_bounded_by_its_own_base_s_length_under_the_draft_rules() {
    let fixed = "(rows: &Array<Slots<u8, 8>, 4>, at: u64)";
    let generic = "<const n: u64>(rows: &Array<Slots<u8, 8>, n>, at: u64)";
    for (head, contract) in [
        (ROWS, "  requires rows^.len >= 3_u64;\n  requires rows^[2_u64].len >= 1_u64;\n"),
        (ROWS, "  requires second < rows^.len;\n  requires rows^[second].len >= 1_u64;\n"),
        // [STATE-1] every goal is derived in a contradictory entry state.
        (ROWS, "  requires rows^.len < at;\n  requires at < rows^.len;\n  requires rows^[at].len >= 1_u64;\n"),
        // An array's length is its type's, so the last slot needs no fact.
        (fixed, "  requires rows^[3_u64].len >= 1_u64;\n"),
        (fixed, "  requires at < 4_u64;\n  requires rows^[at].len >= 1_u64;\n"),
        (generic, "  requires at < n;\n  requires rows^[at].len >= 1_u64;\n"),
        ("(rows: Slots<Slots<u8, 8>, 4>, at: u64)", "  requires at < rows.len;\n  requires rows[at].len >= 1_u64;\n"),
        ("(rows: &Ring<Slots<u8, 8>, 4>, at: u64)", "  requires at < rows^.len;\n  requires rows^[at].len >= 1_u64;\n"),
        (
            "(rows: &Box<Slots<Slots<u8, 8>>>, at: u64)",
            "  requires at < rows^.inner.len;\n  requires rows^.inner[at].len >= 1_u64;\n",
        ),
        (
            NESTED,
            "  requires i < rows^.len;\n  requires k < rows^[i].len;\n  requires rows^[i][k].len >= 1_u64;\n",
        ),
        ("(rows: &Paged<u8>, at: u64)", "  requires at < rows^.pages.len;\n  requires rows^.pages[at].len >= 1_u64;\n"),
    ] {
        let source = probe(head, "pure", contract, "");
        assert!(decided(&source).is_ok(), "{head}\n{contract}");
        assert!(judge(&source, RuleSet::Active).is_ok(), "{head}\n{contract}");
    }
    for (head, contract, subscript, clause) in [
        // One conjunct of a clause gives no fact to its other one.
        (
            ROWS,
            "  define inside = at < rows^.len;\n  define full = rows^[at].len >= 1_u64;\n  requires band(inside, full);\n",
            "[at]",
            "requires band(inside, full);",
        ),
        (
            ROWS,
            "  requires rows^.len >= 2_u64;\n  requires rows^[2_u64].len >= 1_u64;\n",
            "[2_u64]",
            "requires rows^[2_u64].len >= 1_u64;",
        ),
        (ROWS, "  requires rows^[second].len >= 1_u64;\n", "[second]", "requires rows^[second].len >= 1_u64;"),
        // A read the normalized relation no longer holds is still a read.
        (ROWS, "  requires 0_u64 * rows^[at].len <= 1_u64;\n", "[at]", "requires 0_u64 * rows^[at].len <= 1_u64;"),
        (
            ROWS,
            "  requires rows^[at].len <= rows^[at].len;\n",
            "[at]",
            "requires rows^[at].len <= rows^[at].len;",
        ),
        // A definition's read is owed by the clause that first names it.
        (
            ROWS,
            "  define width = rows^[at].len;\n  requires at <= 9_u64;\n  requires width >= 1_u64;\n  requires at < rows^.len;\n",
            "[at]",
            "requires width >= 1_u64;",
        ),
        (fixed, "  requires rows^[4_u64].len >= 1_u64;\n", "[4_u64]", "requires rows^[4_u64].len >= 1_u64;"),
        (fixed, "  requires at < 5_u64;\n  requires rows^[at].len >= 1_u64;\n", "[at]", "requires rows^[at].len >= 1_u64;"),
        (generic, "  requires at <= n;\n  requires rows^[at].len >= 1_u64;\n", "[at]", "requires rows^[at].len >= 1_u64;"),
        // The capacity is no bound of a subscript [OP-4].
        (
            "(rows: Slots<Slots<u8, 8>, 4>, at: u64)",
            "  requires at < rows.cap;\n  requires rows[at].len >= 1_u64;\n",
            "[at]",
            "requires rows[at].len >= 1_u64;",
        ),
        ("(rows: &Ring<Slots<u8, 8>, 4>, at: u64)", READ, "[at]", "requires rows^[at].len >= 1_u64;"),
        (
            "(rows: &Box<Slots<Slots<u8, 8>>>, at: u64)",
            "  requires rows^.inner[at].len >= 1_u64;\n",
            "[at]",
            "requires rows^.inner[at].len >= 1_u64;",
        ),
        // A page's subscript is bounded by the page count, not by the number
        // of elements.
        (
            "(rows: &Paged<u8>, at: u64)",
            "  requires at < rows^.len;\n  requires rows^.pages[at].len >= 1_u64;\n",
            "[at]",
            "requires rows^.pages[at].len >= 1_u64;",
        ),
        // Another base's length is none of this one's.
        (
            "(t: &Table, at: u64)",
            "  requires at < t^.left.len;\n  requires t^.right[at].len >= 1_u64;\n",
            "[at]",
            "requires t^.right[at].len >= 1_u64;",
        ),
        (
            NESTED,
            "  requires i < rows^.len;\n  requires k < rows^.len;\n  requires k < rows^[k].len;\n  requires rows^[i][k].len >= 1_u64;\n",
            "[k]",
            "requires rows^[i][k].len >= 1_u64;",
        ),
    ] {
        let source = probe(head, "pure", contract, "");
        let Err(failure) = decided(&source) else {
            panic!("accepted: {head}\n{contract}");
        };
        let text = failure.to_string();
        let cited = span(&failure);
        assert_eq!(failure.rule_id(), Some("REL-6"), "{text}");
        assert_eq!(&source[cited.clone()], subscript, "{text}");
        assert_eq!(field(&text, "place"), "Requirement", "{text}");
        assert!(field(&text, "clause").ends_with(&format!(" \"{clause}\"")), "{text}");
        assert_eq!(cited_span(&source, RuleSet::Active), (Some("OP-4"), cited), "{text}");
    }
}

/// `contract` as the printed repair of a requirement's subscript says to
/// change it: the requirement it adds, or the written one it moves, put
/// ahead of the one the rejection names.
fn repaired(contract: &str, text: &str) -> String {
    let fix = field(text, "mechanical_fix");
    let clause = field(text, "clause").split_once(" \"").expect("the clause is quoted").1;
    let owner = format!("  {}", clause.strip_suffix('"').expect("the clause is quoted"));
    let (act, rest) = fix.split_once(" `").expect("the repair quotes a requirement");
    let written = format!("  {}", rest.split_once('`').expect("the repair quotes a requirement").0);
    let mut lines = contract.lines().map(str::to_owned).collect::<Vec<_>>();
    match act {
        "add" => assert!(!lines.contains(&written), "it adds a written requirement again: {text}"),
        "move" => {
            let from = lines.iter().position(|line| *line == written).expect("the moved requirement is written");
            lines.remove(from);
        }
        _ => panic!("neither adds nor moves a requirement: {text}"),
    }
    let at = lines.iter().position(|line| *line == owner).expect("the failed clause is written");
    lines.insert(at, written);
    lines.iter().map(|line| format!("{line}\n")).collect()
}

/// [DIAG-5] the repair of a requirement's subscript, carried out as printed
/// and again for each subscript that fails after it, leads to a contract
/// both rule sets accept, with a requirement added only where none states
/// the bound.
#[test]
fn a_requirement_s_subscript_is_accepted_once_its_repairs_are_carried_out_under_the_draft_rules() {
    for (head, contract, acts) in [
        (ROWS, "  requires rows^[2_u64].len >= 1_u64;\n", "add"),
        (ROWS, "  requires rows^[second].len >= 1_u64;\n", "add"),
        (ROWS, "  requires rows^[2_u64].len >= 1_u64;\n  requires 2_u64 < rows^.len;\n", "move"),
        (ROWS, "  requires rows^[at].len >= 1_u64;\n  requires rows^.len > at;\n", "move"),
        // A stronger bound does not state the goal itself.
        (ROWS, "  requires rows^[at].len >= 1_u64;\n  requires at + 1_u64 < rows^.len;\n", "add"),
        (
            ROWS,
            "  define many = rows^.len >= 5_u64;\n  define inside = at < rows^.len;\n  requires rows^[at].len >= 1_u64;\n  requires band(many, inside);\n",
            "move",
        ),
        ("<const n: u64>(rows: &[Slots<u8, 8>])", "  requires rows^[n].len >= 1_u64;\n", "add"),
        ("(rows: Slots<Slots<u8, 8>, 4>, at: u64)", "  requires rows[at].len >= 1_u64;\n", "add"),
        ("(rows: &Box<Slots<Slots<u8, 8>>>, at: u64)", "  requires rows^.inner[at].len >= 1_u64;\n", "add"),
        (NESTED, "  requires rows^[i][k].len >= 1_u64;\n", "add add"),
        (
            NESTED,
            "  requires rows^[i][k].len >= 1_u64;\n  requires k < rows^[i].len;\n  requires i < rows^.len;\n",
            "move move",
        ),
        (
            NESTED,
            "  requires rows^[i][k].len >= 1_u64;\n  requires k < rows^[i].len;\n",
            "add move",
        ),
    ] {
        let mut contract = contract.to_owned();
        for act in acts.split(' ') {
            let source = probe(head, "pure", &contract, "");
            let (failure, _) = rejected(&source, RuleSet::Draft);
            let text = failure.to_string();
            assert_eq!(failure.rule_id(), Some("REL-6"), "{contract}{text}");
            assert!(field(&text, "mechanical_fix").starts_with(act), "{contract}{text}");
            contract = repaired(&contract, &text);
        }
        let source = probe(head, "pure", &contract, "");
        assert!(decided(&source).is_ok(), "{contract}");
        assert!(judge(&source, RuleSet::Active).is_ok(), "{contract}");
    }
}

/// [STATE-1, STATE-3, OP-4] once its subscript is bounded, the requirement
/// is a fact of the element it names at entry and of no other: the body's
/// subscripts use it, and lose it with another offset or a written element.
#[test]
fn a_requirement_over_an_element_reaches_only_that_element_in_the_body_under_the_draft_rules() {
    let bounded = format!("  requires at < rows^.len;\n{READ}");
    for (row, body, accepted) in [
        ("reads(rows)", "  let x = rows^[at][0_u64];\n", true),
        (
            "reads(rows)",
            "  let total = 0_u8;\n  for (i in 0_u64..rows^[at].len) {\n    let x = rows^[at][i];\n    set total = total +wrap x;\n  }\n",
            true,
        ),
        ("reads(rows)", "  let x = rows^[at][1_u64];\n", false),
        ("reads(rows)", "  set at = 0_u64;\n  let x = rows^[at][0_u64];\n", false),
        ("writes(rows)", "  set rows^[at] = slots_new::<u8, 8>();\n  let x = rows^[at][0_u64];\n", false),
    ] {
        let source = probe(ROWS, row, &bounded, body);
        let verdict = decided(&source);
        assert_eq!(verdict.is_ok(), accepted, "{body}");
        assert_eq!(judge(&source, RuleSet::Active).is_ok(), accepted, "{body}");
        if let Err(failure) = verdict {
            assert_eq!(failure.rule_id(), Some("OP-4"), "{body}{failure}");
        }
    }
}

/// [REL-3, REL-4, REL-6] a definition's subscript is owed by the relation
/// that reads it, a requirement before a postcondition, and a function left
/// to the active verdict cites the same rule.
#[test]
fn a_kept_function_s_unbounded_subscript_names_the_relation_that_reads_it_under_the_draft_rules() {
    let width = "  define width = rows^[at].len;\n";
    for (head, body, contract, place, clause) in [
        (
            ROWS,
            "",
            format!("{width}  requires width >= 1_u64;\n  ensures result <= width;\n"),
            "Requirement",
            "requires width >= 1_u64;",
        ),
        (ROWS, "", format!("{width}  ensures result <= width;\n"), "Postcondition", "ensures result <= width;"),
        (
            "(loose: Loose, rows: &[Slots<u8, 8>], at: u64, out: &[u64])",
            KEPT,
            READ.to_owned(),
            "Requirement",
            "requires rows^[at].len >= 1_u64;",
        ),
    ] {
        let row = if body.is_empty() { "pure" } else { "writes(out)" };
        let loose = if body.is_empty() { "" } else { LOOSE };
        let source = loose.to_owned() + &probe(head, row, &contract, body);
        let ((failure, cited), made) = decisions(|| rejected(&source, RuleSet::Draft));
        let text = failure.to_string();
        let kept = made
            .iter()
            .any(|(function, decision)| function == "probe" && matches!(decision, Decision::Kept { .. }));
        assert_eq!(kept, !body.is_empty(), "{made:?}");
        assert_eq!(failure.rule_id(), Some("REL-6"), "{text}");
        assert_eq!(cited, "[at]", "{text}");
        assert_eq!(field(&text, "place"), place, "{text}");
        assert!(field(&text, "clause").ends_with(&format!(" \"{clause}\"")), "{text}");
        // The active grammar has no such invariant as the type's.
        if body.is_empty() {
            assert_eq!(cited_span(&source, RuleSet::Active), (Some("OP-4"), span(&failure)), "{text}");
        }
        let bounded = probe(head, "pure", &contract.replacen("  requires width", "  requires at < rows^.len;\n  requires width", 1), "");
        if contract.contains("requires width") {
            assert!(judge(&bounded, RuleSet::Draft).is_ok(), "{bounded}");
        }
    }
}

/// [REL-3, REL-4, OP-17] whether the draft accepts a body does not depend on
/// which parameter a requirement's subscript is read from, nor on the body
/// computing with the subscript's type: `inot`'s clause gives `x + inot(x)`
/// as the greatest value of the type, as the case
/// `op17-pos-bitwise-not-mirrors-its-operand` pins, and a defined requirement
/// over `rows` beside it takes nothing away.
#[test]
fn a_requirement_s_subscript_by_a_parameter_s_field_leaves_the_body_to_the_draft_rules() {
    let mut refused = Vec::new();
    for (parameter, offset, ty, greatest) in [
        ("at: u64", "at", "u64", u64::MAX),
        ("at: u64", "at", "u32", u64::from(u32::MAX)),
        ("c: Cursor", "c.index", "u64", u64::MAX),
        ("c: Cursor", "c.index", "u32", u64::from(u32::MAX)),
        ("c: &Cursor", "c^.index", "u64", u64::MAX),
        ("c: &Cursor", "c^.index", "u32", u64::from(u32::MAX)),
    ] {
        let source = format!(
            "struct Cursor {{
  index: u64;
}}

fn mirrored(value: {ty}, other: {ty}) -> result: unit pure contract {{
  requires value + other == {greatest}_{ty};
}} {{
  return unit;
}}

fn probe(rows: &[Slots<u8, 8>], {parameter}, x: {ty}) -> result: unit pure contract {{
  requires {offset} < rows^.len;
  requires rows^[{offset}].len >= 1_u64;
}} {{
  let flipped = inot(x);
  mirrored(value: x, other: flipped);
  return unit;
}}
{MAIN}"
        );
        if let Err(failure) = judge(&source, RuleSet::Draft) {
            refused.push(format!("rows^[{offset}] beside {ty}: {failure}"));
        }
    }
    assert!(refused.is_empty(), "{}", refused.join("\n"));
}

/// [REL-3, REL-4, REL-6, STATE-3, OP-4] the new checker, which decides such a
/// function with no value of the subscript's type in its body, still owes the
/// field's bound; and once the body writes the field, the requirement says
/// nothing of the element the new value selects.
#[test]
fn a_requirement_s_subscript_by_a_parameter_s_field_is_owed_and_dies_with_the_field_under_the_draft_rules() {
    for (parameter, offset, reads, writes) in [
        ("c: Cursor", "c.index", "reads(rows)", "reads(rows)"),
        ("c: &Cursor", "c^.index", "reads(rows), reads(c)", "reads(rows), writes(c)"),
    ] {
        let probe = |row: &str, bound: &str, body: &str| {
            format!(
                "struct Cursor {{\n  index: u64;\n}}\n\nfn probe(rows: &[Slots<u8, 8>], {parameter}) -> result: unit {row} contract {{\n{bound}  requires rows^[{offset}].len >= 1_u64;\n}} {{\n{body}  return unit;\n}}\n{MAIN}"
            )
        };
        let bound = format!("  requires {offset} < rows^.len;\n");
        let read = format!("  let x = rows^[{offset}][0_u64];\n");
        let write = format!("  if 1_u64 < rows^.len {{\n    set {offset} = 1_u64;\n    let x = rows^[{offset}][0_u64];\n  }}\n");
        for (source, rule, cited) in [
            (probe("pure", &bound, ""), None, String::new()),
            (probe("pure", "", ""), Some("REL-6"), format!("[{offset}]")),
            (probe(reads, &bound, &read), None, String::new()),
            (probe(writes, &bound, &write), Some("OP-4"), "[0_u64]".to_owned()),
        ] {
            let active = judge(&source, RuleSet::Active);
            match (decided(&source), rule) {
                (Ok(()), None) => assert!(active.is_ok(), "{source}"),
                (Err(failure), Some(rule)) => {
                    assert_eq!(failure.rule_id(), Some(rule), "{source}{failure}");
                    assert_eq!(source[span(&failure)], cited, "{source}{failure}");
                    assert_eq!(cited_span(&source, RuleSet::Active), (Some("OP-4"), span(&failure)), "{source}");
                }
                (verdict, _) => panic!("{source}{verdict:?}"),
            }
        }
    }
}
