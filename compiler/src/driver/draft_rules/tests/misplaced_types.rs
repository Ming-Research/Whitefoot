//! [TYPE-9] which type a rejection reports where several parts of one value
//! are refused: the type itself, and otherwise its first refused part in the
//! order of the declarations, each part's own parts before the next part.

use super::rejected;
use crate::RuleSet;

fn reported(ty: &str, spelling: &str) {
    let source = format!(
        "struct Pair<A, B> {{\n  first: B;\n  second: A;\n}}\n\nstruct Outer<A, B> {{\n  deep: Pair<u8, B>;\n  own: A;\n}}\n\nfn probe(value: &{ty}) -> result: unit pure {{\n  return unit;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
    );
    for rules in [RuleSet::Active, RuleSet::Draft] {
        let (failure, _) = rejected(&source, rules);
        assert_eq!(failure.rule_id(), Some("TYPE-9"), "{ty}: {failure}");
        assert!(format!("{failure}\n").contains(&format!("\n  spelling: {spelling}\n")), "{ty}: {failure}");
    }
}

/// The fields' order decides, not that of the type arguments: `second` takes
/// the first argument.
#[test]
fn the_first_refused_field_is_reported() {
    reported("Pair<Slots<u8>, Ring<u8>>", "Ring<u8>");
    reported("Pair<Ring<u8>, Slots<u8>>", "Slots<u8>");
    reported("Pair<Slots<u8>, u8>", "Slots<u8>");
}

/// A part's own parts come before the next part.
#[test]
fn a_part_below_an_earlier_field_is_reported_before_a_later_field() {
    reported("Outer<Slots<u8>, Ring<u8>>", "Ring<u8>");
    reported("Outer<Slots<u8>, u8>", "Slots<u8>");
}

/// A type its own cell refuses is reported, not a part of it.
#[test]
fn a_refused_type_is_reported_before_its_parts() {
    reported("Pair<u8, Ring<Slots<u8>>>", "Ring<Slots<u8>>");
}
