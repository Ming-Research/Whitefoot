//! [REF-1, EFF-2] forming a reference whose written place subscripts a ring
//! reads the place it names, for the ring's `head` selects the slot, so the
//! draft asks an effect row to state it. The active rules read nothing there.

use super::{assert_accepted, judge, rejected};
use crate::RuleSet;

const ITEM: &str = "struct Item {\n  a: u64;\n  cells: Array<u64, 2>;\n  runs: Box<Segments<u64>>;\n  paged: Box<Paged<u64>>;\n}\n\nstruct Held {\n  ring: Ring<Item, 4>;\n}\n\nfn ignore(value: &u64) -> result: unit pure {\n  return unit;\n}\n\n";

/// A function over a window `r` of the shape `shape`, and a run `part` of
/// structs that each hold a ring, whose body is `body`.
fn probe(shape: &str, row: &str, body: &str) -> String {
    format!(
        "{ITEM}fn probe(r: &{shape}<Item, 4>, part: &[Held], i: u64, j: u64) -> result: unit {row} contract {{\n  requires i < r^.len;\n  requires j < r^[i].runs.inner.len;\n  requires 0_u64 < r^[i].runs.inner[j].len;\n  requires 0_u64 < r^[i].paged.inner.pages.len;\n  requires i < part^.len;\n  requires j < part^[i].ring.len;\n}} {{\n{body}  return unit;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
    )
}

/// Each formation with the row the draft asks for, and the row that leaves
/// out the read of the place, which the active rules ask for: it states only
/// the length that a segment, `all` or page reference captures [REF-4].
const FORMED: [(&str, &str, &str, &str); 12] = [
    ("an element", "  let e = &r^[i];\n", "reads(r[i])", "pure"),
    ("a field", "  let e = &r^[i].a;\n", "reads(r[i].a)", "pure"),
    ("a call's argument", "  ignore(value: &r^[i].a);\n", "reads(r[i].a)", "pure"),
    ("a range below an element", "  let e = &r^[i].cells[0_u64..1_u64];\n", "reads(r[i].cells)", "pure"),
    ("a segment below an element", "  let e = &r^[i].runs.inner[j];\n", "reads(r[i].runs.inner[j])", "reads(r[i].runs.inner[j].len)"),
    ("every element of the segments below", "  let e = &r^[i].runs.inner.all;\n", "reads(r[i].runs.inner)", "reads(r[i].runs.inner.len)"),
    ("a page below an element", "  let e = &r^[i].paged.inner.pages[0_u64];\n", "reads(r[i].paged.inner)", "reads(r[i].paged.inner.len)"),
    ("an element of a segment below", "  let e = &r^[i].runs.inner[j][0_u64];\n", "reads(r[i].runs.inner[j])", "pure"),
    ("a ring element below a run's", "  let e = &part^[i].ring[j];\n", "reads(part[i].ring[j])", "pure"),
    ("a range below both", "  let e = &part^[i].ring[j].cells[0_u64..1_u64];\n", "reads(part[i].ring[j].cells)", "pure"),
    ("the segments below both", "  let e = &part^[i].ring[j].runs.inner.all;\n", "reads(part[i].ring[j].runs.inner)", "reads(part[i].ring[j].runs.inner.len)"),
    ("a field of a reference", "  let e = &r^[i];\n  let f = &e^.a;\n", "reads(r[i])", "pure"),
];

/// The active rules accept each narrow row, so what the draft misses there is
/// the read of the place alone.
#[test]
fn a_row_states_the_element_a_formation_reads() {
    let mut wrong = Vec::new();
    for (name, body, row, narrow) in FORMED {
        if let Err(failure) = judge(&probe("Ring", row, body), RuleSet::Draft) {
            wrong.push(format!("{name} with {row}: {failure}"));
        }
        let source = probe("Ring", narrow, body);
        if let Err(failure) = judge(&source, RuleSet::Active) {
            wrong.push(format!("{name} with {narrow} under the active rules: {failure}"));
        }
        match judge(&source, RuleSet::Draft) {
            Err(failure) if failure.rule_id() == Some("EFF-2") => {}
            other => wrong.push(format!("{name} with {narrow}: {other:?}")),
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// The active rules, and a window with no `head`, ask for no read of the
/// element.
#[test]
fn no_other_formation_reads_the_place_it_names() {
    let (_, body, row, _) = FORMED[0];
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
