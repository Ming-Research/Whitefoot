//! [REL-3, REL-4, REL-6] the subscripts a function's postconditions read,
//! each bounded at every exit that selects its clause. The expected verdicts
//! follow from the rules: a subscript is defined where its offset lies below
//! its base's length, each at the version the clause names [MSR-3], in the
//! state of the exit, before the clause's own instance.

use super::refusals::module_verdict_of;
use super::requirement_subscripts::{decided, decided_of, field};
use super::{MAIN, span};

macro_rules! case {
    ($name:literal) => {
        include_str!(concat!("../../../../../tests/conformance/next/cases/", $name, ".wf"))
    };
}

const ROWS: &str = "rows: &Array<Slots<u8, 8>, 4>, i: u64";

/// `probe` over [`ROWS`], returning `result` under `contract`.
fn probe(result: &str, contract: &str, body: &str) -> String {
    format!("fn probe({ROWS}) -> r: {result} pure contract {{\n{contract}}} {{\n{body}}}\n{MAIN}")
}

/// Checks that the new checker rejects the function `name` of `source` at
/// `cited` under REL-6 as a postcondition, and gives the printed rejection.
fn refused(source: &str, name: &str, cited: &str) -> String {
    let Err(failure) = decided_of(source, name) else {
        panic!("accepted: {source}");
    };
    let text = failure.to_string();
    assert_eq!(failure.rule_id(), Some("REL-6"), "{source}{text}");
    assert_eq!(&source[span(&failure)], cited, "{source}{text}");
    assert_eq!(field(&text, "place"), "Postcondition", "{text}");
    text
}

/// [DER-1, STATE-1, STATE-3] a comparison made before the append bounds the
/// subscript by the entry length, tested there or saved and tested later;
/// one made after it, or none, does not.
#[test]
fn an_entry_subscript_is_bounded_by_what_was_true_before_the_append() {
    for source in [
        case!("fn9-pos-routed-entry-subscript-guarded-before-return"),
        case!("fn9-pos-routed-entry-subscript-saved-before-the-append"),
    ] {
        let verdict = decided_of(source, "append_row");
        assert!(verdict.is_ok(), "{source}{verdict:?}");
    }
    for source in [
        case!("fn9-neg-routed-entry-subscript-unguarded"),
        case!("fn9-neg-routed-entry-subscript-saved-after-the-append"),
    ] {
        let text = refused(source, "append_row", "[i]");
        assert_eq!(field(&text, "disposition"), "Unproved", "{text}");
        assert!(text.contains("i < entry(rows)^.len"), "{text}");
    }
}

/// [MSR-3] a postcondition reads an offset at its value at entry, so the
/// body may rebind it.
#[test]
fn a_rebound_offset_is_read_at_its_entry_value() {
    for (source, name) in [
        (include_str!("../../../../../tests/conformance/cases/fn9-neg-formal-subscript-offset-rebound.wf"), "width"),
        (include_str!("../../../../../tests/conformance/cases/fn9-neg-range-formal-subscript-offset-rebound.wf"), "span"),
    ] {
        let verdict = decided_of(source, name);
        assert!(verdict.is_ok(), "{source}{verdict:?}");
    }
    let rebound = probe("u64", "  ensures r <= rows^[i].len;\n", "  set i = 0_u64;\n  return 0_u64;\n");
    let text = refused(&rebound, "probe", "[i]");
    assert!(text.contains("i < rows^.len"), "the clause's own names: {text}");
}

/// [REF-4] the page a clause selects is bounded by the count of the pages.
#[test]
fn a_page_selector_in_a_postcondition_is_bounded_by_the_page_count() {
    let bounded = case!("rel4-pos-a-page-length-in-an-ensures");
    let verdict = decided_of(bounded, "page_width");
    assert!(verdict.is_ok(), "{verdict:?}");
    refused(case!("rel4-neg-a-page-length-in-an-ensures-unbounded"), "page_width", "[k]");
}

/// [REL-2, REL-4] the subscript of an element whose field a postcondition
/// reads owes its bound at the exit. The active formation keeps a plain
/// postcondition over an element's field only where the field is readonly
/// [ENT-2], which only a module's interface declares [MOD-6]; the relation
/// reads it by the same step as any other field.
#[test]
fn an_element_s_field_in_a_postcondition_owes_its_subscript() {
    let node = "public struct Node {\n  public readonly first: u64;\n  public readonly count: u64;\n}\n\n";
    for (bound, holds) in [("i < 4_u64", true), ("i <= 4_u64", false)] {
        let items = format!(
            "fn probe(nodes: &Array<Node, 4>, i: u64) -> r: u64 pure contract {{\n  requires {bound};\n  ensures r <= nodes^[i].count;\n}} {{\n  return 0_u64;\n}}\n"
        );
        let (accepted, said) = module_verdict_of(node, &items);
        assert_eq!(accepted, holds, "{bound}: {said}");
        assert!(said.contains(&format!("[Decided {{ accepted: {holds} }}]")), "{bound}: {said}");
        if !holds {
            assert_eq!(field(&said, "place"), "Postcondition", "{said}");
            assert_eq!(field(&said, "instance"), "i < nodes^.len", "{said}");
        }
    }
}

/// An exit the route does not select and one a propagated error takes [ERR-3]
/// each leave the function to the new checker, which finds an exit that
/// selects the clause [REL-5].
#[test]
fn an_exit_that_owes_a_clause_nothing_leaves_its_function_decided() {
    let guarded = "  if i < 4_u64 {\n    return Some<u64>(value: 0_u64);\n  }\n  let absent = None<u64>();\n  return absent;\n";
    let routed = "  ensures when Some(value: v): v <= rows^[i].len;\n";
    let source = probe("Option<u64>", routed, guarded);
    let verdict = decided(&source);
    assert!(verdict.is_ok(), "{source}{verdict:?}");
    let propagated = |bound: &str| {
        format!(
            "fn step(x: u64) -> r: Result<u64, u8> pure {{\n  if x > 9_u64 {{\n    return Err<u64, u8>(error: 1_u8);\n  }}\n  return Ok<u64, u8>(value: x);\n}}\n\nfn probe(rows: &Slots<Slots<u8, 8>, 4>, i: u64) -> r: Result<u64, u8> writes(rows.next), writes(rows.len) contract {{\n  requires rows^.len < rows^.cap;\n{bound}  ensures rows^[i].len <= 8_u64;\n}} {{\n  let fresh = slots_new::<u8, 8>();\n  place_back(window: rows, value: move fresh);\n  let got = propagate step(x: i);\n  return Ok<u64, u8>(value: got);\n}}\n{MAIN}"
        )
    };
    let verdict = decided(&propagated("  requires i < rows^.len;\n"));
    assert!(verdict.is_ok(), "{verdict:?}");
    let text = refused(&propagated(""), "probe", "[i]");
    assert!(field(&text, "mechanical_fix").contains("let got = propagate step(x: i);"), "the first exit: {text}");
}

/// [REL-4, DIAG-4] of one clause the failure reported is a read's before the
/// instance's, and of two clauses the first one's, whichever part of it
/// fails.
#[test]
fn a_clause_s_failure_is_its_first_read_s_and_then_its_instance_s() {
    let (none, read, instance) = ("  return 9_u64;\n", "  ensures r <= rows^[i].len;\n", "  ensures r <= 8_u64;\n");
    refused(&probe("u64", read, none), "probe", "[i]");
    refused(&probe("u64", &format!("{read}{instance}"), none), "probe", "[i]");
    let source = probe("u64", &format!("{instance}{read}"), none);
    let text = decided(&source).expect_err("9 is not at most 8").to_string();
    assert!(field(&text, "clause").contains("ensures r <= 8_u64;"), "{text}");
    let nested = "fn probe(rows: &Array<Array<Slots<u8, 8>, 4>, 4>, i: u64, j: u64) -> r: u64 pure contract {\n  ensures r <= rows^[i][j].len;\n} {\n  return 0_u64;\n}\n";
    refused(&format!("{nested}{MAIN}"), "probe", "[i]");
    // The first exit whose bound fails.
    let two = "  if i > 0_u64 {\n    return 0_u64;\n  }\n  return 1_u64;\n";
    let text = refused(&probe("u64", read, two), "probe", "[i]");
    assert!(field(&text, "mechanical_fix").contains("before `return 0_u64;`"), "{text}");
}
