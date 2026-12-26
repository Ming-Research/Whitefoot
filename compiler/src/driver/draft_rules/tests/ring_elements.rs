//! [REF-1, EFF-2] forming a reference whose written place subscripts a ring
//! reads the place it names, for the ring's `head` selects the slot, so the
//! draft asks an effect row to state it. The active rules read nothing there.

use super::{assert_accepted, judge, rejected};
use crate::RuleSet;

const ITEM: &str = "struct Item {\n  a: u64;\n  cells: Array<u64, 2>;\n  runs: Box<Segments<u64>>;\n  paged: Box<Paged<u64>>;\n}\n\nfn ignore(value: &u64) -> result: unit pure {\n  return unit;\n}\n\n";

/// A function over a window `r` of the shape `shape` whose body is `body`.
fn probe(shape: &str, row: &str, body: &str) -> String {
    format!(
        "{ITEM}fn probe(r: &{shape}<Item, 4>, i: u64) -> result: unit {row} contract {{\n  requires i < r^.len;\n  requires 0_u64 < r^[i].runs.inner.len;\n  requires 0_u64 < r^[i].paged.inner.pages.len;\n}} {{\n{body}  return unit;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
    )
}

/// Each formation with the row the draft asks for.
const FORMED: [(&str, &str, &str); 8] = [
    ("an element", "  let e = &r^[i];\n", "reads(r[i])"),
    ("a field", "  let e = &r^[i].a;\n", "reads(r[i].a)"),
    ("a call's argument", "  ignore(value: &r^[i].a);\n", "reads(r[i].a)"),
    ("a range below an element", "  let e = &r^[i].cells[0_u64..1_u64];\n", "reads(r[i].cells)"),
    ("a segment below an element", "  let e = &r^[i].runs.inner[0_u64];\n", "reads(r[i].runs.inner)"),
    ("every element of the segments below", "  let e = &r^[i].runs.inner.all;\n", "reads(r[i].runs.inner)"),
    ("a page below an element", "  let e = &r^[i].paged.inner.pages[0_u64];\n", "reads(r[i].paged.inner)"),
    ("a field of a reference", "  let e = &r^[i];\n  let f = &e^.a;\n", "reads(r[i])"),
];

#[test]
fn a_row_states_the_element_a_formation_reads() {
    let mut wrong = Vec::new();
    for (name, body, row) in FORMED {
        if let Err(failure) = judge(&probe("Ring", row, body), RuleSet::Draft) {
            wrong.push(format!("{name} with {row}: {failure}"));
        }
        match judge(&probe("Ring", "pure", body), RuleSet::Draft) {
            Err(failure) if failure.rule_id() == Some("EFF-2") => {}
            other => wrong.push(format!("{name} with pure: {other:?}")),
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// The active rules and a window with no `head` keep the row they had. A
/// segment's formation reads the length it captures under both [REF-4].
#[test]
fn no_other_formation_reads_the_place_it_names() {
    let (_, body, row) = FORMED[0];
    assert_accepted(&probe("Ring", "pure", body), RuleSet::Active);
    assert_eq!(rejected(&probe("Ring", row, body), RuleSet::Active).0.rule_id(), Some("EFF-2"));
    for rules in [RuleSet::Active, RuleSet::Draft] {
        assert_accepted(&probe("Slots", "pure", body), rules);
        assert_eq!(rejected(&probe("Slots", row, body), rules).0.rule_id(), Some("EFF-2"));
    }
}

/// [EFF-1] a write entry states every access at its path, the formation's
/// read included; a write of one field leaves the read of the whole element.
#[test]
fn a_write_entry_covers_the_read_of_the_formation() {
    let body = "  let e = &r^[i];\n  set e^.a = 1_u64;\n";
    for rules in [RuleSet::Active, RuleSet::Draft] {
        assert_accepted(&probe("Ring", "writes(r[i].a)", "  let e = &r^[i].a;\n  set e^ = 1_u64;\n"), rules);
    }
    assert_accepted(&probe("Ring", "reads(r[i]), writes(r[i].a)", body), RuleSet::Draft);
    assert_eq!(rejected(&probe("Ring", "writes(r[i].a)", body), RuleSet::Draft).0.rule_id(), Some("EFF-2"));
}
