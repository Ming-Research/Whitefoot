//! [REL-6, DIAG-1] the offer to restate a callee's requirement whose
//! definitions are too long to write out, and what a contract of definitions
//! that each use the one before twice costs where the sharing is reached
//! through a range clause and a postcondition.
//!
//! The oracle of a repair is the decision
//! `repairs-pinned-with-applied-sources`: a repair carried out as written
//! gives an accepted source. Here the declarations are read out of the
//! printed repair and put into the caller's contract unchanged.

use super::{CompilerLimits, SourceInput};
use crate::{RuleSet, check_under};

const MAIN: &str = "fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

const RESTATE: &str = "restate the requirement of `need` in the function's `contract`, so that each caller establishes it: add ";

fn said(source: &str) -> String {
    check_under(
        &[SourceInput::new("restated.wf", source.as_bytes())],
        CompilerLimits::default(),
        RuleSet::Draft,
    )
    .map_or_else(|failure| failure.to_string(), |()| "accepted".to_owned())
}

/// `d0 = first`, then each later `dN = dN-1 <operator> dN-1`, `size` in all.
fn doubled(size: usize, first: &str, operator: &str) -> String {
    let mut defines = format!("  define d0 = {first};\n");
    for index in 1..size {
        let before = index - 1;
        defines.push_str(&format!("  define d{index} = d{before} {operator} d{before};\n"));
    }
    defines
}

/// `need`, which requires every element below the last of `defines`.
fn need(element: &str, defines: &str, last: &str) -> String {
    format!(
        "fn need(v: &[{element}], n: {element}) -> out: unit pure contract {{\n{defines}  requires forall small(k in 0_u64..v^.len): v^[k] < {last};\n}} {{\n  return unit;\n}}\n\n"
    )
}

/// The declarations the repair of `rejection` offers to add, if it offers to.
fn offered(rejection: &str) -> Option<Vec<String>> {
    let fix = rejection.lines().find_map(|line| line.split_once(RESTATE))?.1;
    Some(fix.split('`').skip(1).step_by(2).map(str::to_owned).collect())
}

/// The function `signature`, with `contract` and `body`.
fn relay(signature: &str, contract: &[String], body: &str) -> String {
    let contract = if contract.is_empty() {
        String::new()
    } else {
        format!(" contract {{\n  {}\n}}", contract.join("\n  "))
    };
    format!("fn relay({signature}){contract} {{\n{body}  return unit;\n}}\n\n")
}

/// The rejection of a call of `callee` from `relay`, and, where it offers to
/// restate the requirement, the verdict of the source that does so.
fn restate(callee: &str, signature: &str, own: &[&str], body: &str) -> (String, Option<String>) {
    let own = own.iter().map(|line| (*line).to_owned()).collect::<Vec<_>>();
    let rejection = said(&format!("{callee}{}{MAIN}", relay(signature, &own, body)));
    assert!(rejection.contains("REL-6"), "the call owes the requirement: {rejection}");
    let applied = offered(&rejection).map(|declarations| {
        // [GRAM-2] a contract writes its definitions, then `requires`, then
        // `ensures`.
        let (defines, clauses): (Vec<_>, Vec<_>) =
            declarations.into_iter().partition(|line| line.starts_with("define "));
        let (kept, rest): (Vec<_>, Vec<_>) = own.iter().cloned().partition(|line| line.starts_with("define "));
        let contract = [kept, defines, rest, clauses].concat();
        said(&format!("{callee}{}{MAIN}", relay(signature, &contract, body)))
    });
    (rejection, applied)
}

/// The repair is offered and, carried out, accepted.
#[track_caller]
fn repaired(case: (String, Option<String>)) {
    let (rejection, applied) = case;
    assert_eq!(applied.as_deref(), Some("accepted"), "{rejection}");
}

/// The repair, where it is offered, is accepted as carried out.
#[track_caller]
fn never_wrong(case: (String, Option<String>)) {
    let (rejection, applied) = case;
    assert!(applied.as_deref().is_none_or(|verdict| verdict == "accepted"), "{applied:?}\nafter\n{rejection}");
}

const CALL: &str = "  need(v: v, n: n);\n";
const SIGNATURE: &str = "v: &[u64], n: u64) -> result: unit pure";

fn sum_callee() -> String {
    need("u64", &doubled(8, "n + n", "+"), "d7")
}

/// The control of the cases below: the offer, read and applied this way, is
/// accepted.
#[test]
fn a_restated_sum_chain_is_accepted() {
    repaired(restate(&sum_callee(), SIGNATURE, &[], CALL));
}

/// A definition written with a wrapping row is restated as one of `+` is.
#[test]
fn a_chain_of_wrapping_sums_is_offered_restated() {
    let callee = need("u64", &doubled(8, "n +wrap n", "+wrap"), "d7");
    repaired(restate(&callee, SIGNATURE, &[], CALL));
}

/// The measure of a reference parameter, named by a definition.
#[test]
fn a_chain_over_a_measure_is_offered_restated() {
    let defines = format!("  define size = v^.len;\n{}", doubled(8, "size + n", "+"));
    repaired(restate(&need("u64", &defines, "d7"), SIGNATURE, &[], CALL));
}

/// [FORM-5] a negative literal is a literal argument as `4_i64` is.
#[test]
fn a_chain_over_a_negative_literal_argument_is_offered_restated() {
    let callee = need("i64", &doubled(8, "n + n", "+"), "d7");
    repaired(restate(&callee, "v: &[i64]) -> result: unit pure", &[], "  need(v: v, n: -1_i64);\n"));
}

/// An argument borrowed from the caller's own unchanged owned parameter.
#[test]
fn a_chain_over_a_borrowed_owned_parameter_is_offered_restated() {
    let callee = format!(
        "fn need(v: &Array<u64, 4>, n: u64) -> out: unit pure contract {{\n{}  requires forall small(k in 0_u64..4_u64): v^[k] < d7;\n}} {{\n  return unit;\n}}\n\n",
        doubled(8, "n + n", "+")
    );
    repaired(restate(&callee, "a: Array<u64, 4>, n: u64) -> result: unit pure", &[], "  need(v: &a, n: n);\n"));
}

/// [TYPE-6] a result binder and the contract's definitions are one scope, so
/// a definition restated under the binder's name redeclares it.
#[test]
fn a_restatement_does_not_redeclare_the_result_binder() {
    never_wrong(restate(&sum_callee(), "v: &[u64], n: u64) -> d3: unit pure", &[], CALL));
}

/// [TYPE-6] the caller's own definition that no clause of it names.
#[test]
fn a_restatement_does_not_redeclare_a_definition_no_clause_names() {
    never_wrong(restate(&sum_callee(), SIGNATURE, &["define d3 = n + 1_u64;"], CALL));
}

/// The control of the two cases above: the caller's own definition that a
/// clause of it does name.
#[test]
fn a_restatement_does_not_redeclare_a_definition_a_clause_names() {
    never_wrong(restate(
        &sum_callee(),
        SIGNATURE,
        &["define d3 = n + 1_u64;", "requires n <= d3;"],
        CALL,
    ));
}

/// A body binding may take a definition's spelling, which is not visible in
/// the body.
#[test]
fn a_restatement_beside_a_body_binding_of_the_same_name_is_accepted() {
    never_wrong(restate(&sum_callee(), SIGNATURE, &[], &format!("  let d3 = 1_u64;\n{CALL}")));
}

/// A definition of 1,000 bytes written out is written and one of 1,001 is
/// named, the bound the decision `unwritable-values-are-described-in-words`
/// gives.
#[test]
fn a_definition_is_written_out_up_to_a_thousand_bytes() {
    let instance = |first: usize, second: usize| {
        let (one, other) = ("a".repeat(first), "b".repeat(second));
        let callee = need("u64", "  define d0 = n + m;\n", "d0").replace("n: u64)", "n: u64, m: u64)");
        let rejection = said(&format!(
            "{callee}fn relay(v: &[u64], {one}: u64, {other}: u64) -> result: unit pure {{\n  need(v: v, n: {one}, m: {other});\n  return unit;\n}}\n\n{MAIN}"
        ));
        (rejection.clone(), format!("v^[k] < ({one} + {other})"), rejection.contains("the value d0 that the callee's"))
    };
    let (rejection, written, named) = instance(498, 499);
    assert!(rejection.contains(&written) && !named, "{rejection}");
    let (rejection, written, named) = instance(499, 499);
    assert!(!rejection.contains(&written) && named, "{rejection}");
}

/// [REL-6, DIAG-1] assigning one field of a parameter leaves the requirement
/// over another field stating what the call passes.
#[test]
fn a_requirement_over_an_unassigned_field_is_still_offered_and_accepted() {
    let items = "struct Pair {\n  a: u64;\n  b: u64;\n}\n\nfn need(v: &[u64], n: u64) -> out: unit pure contract {\n  requires forall small(k in 0_u64..v^.len): v^[k] < n;\n} {\n  return unit;\n}\n\n";
    let source = |contract: &str| {
        format!(
            "{items}fn relay(v: &[u64], s: Pair) -> result: unit pure{contract} {{\n  set s.a = 1_u64;\n  need(v: v, n: s.b);\n  return unit;\n}}\n\n{MAIN}"
        )
    };
    let rejection = said(&source(""));
    let added = rejection
        .lines()
        .find_map(|line| line.split_once("mechanical_fix: add `requires "))
        .and_then(|(_, rest)| rest.split_once("` to the function"))
        .unwrap_or_else(|| panic!("a requirement is offered: {rejection}"))
        .0;
    assert_eq!(said(&source(&format!(" contract {{\n  requires {added};\n}}"))), "accepted", "{rejection}");
}

/// The bytes of the rejection of a function whose postcondition names the
/// last of `size` doubled definitions and does not hold.
fn refused_postcondition(size: usize) -> String {
    let last = size - 1;
    said(&format!(
        "fn hold(n: u64) -> out: u64 pure contract {{\n{}  ensures out != d{last};\n  ensures out == d{last};\n}} {{\n  return n;\n}}\n\n{MAIN}",
        doubled(size, "n +wrap n", "+wrap")
    ))
}

/// A postcondition's rejection over a chain of applications does not write
/// the chain out as a tree, which at twelve definitions is some 40,000 bytes.
#[test]
fn a_postcondition_over_a_chain_of_applications_is_rejected_in_bounded_text() {
    for size in [8, 12] {
        let rejection = refused_postcondition(size);
        assert!(rejection != "accepted" && rejection.len() < 8_000, "{} bytes: {rejection:.2000}", rejection.len());
    }
}

/// The work of a range clause and of a postcondition published at a call,
/// over chains of applications, grows with the number of definitions.
#[test]
fn a_range_clause_and_a_published_postcondition_grow_with_the_chain() {
    use crate::semantic::kernel::tallies::{Counting, Tally};

    let program = |size: usize| {
        let last = size - 1;
        let defines = doubled(size, "n +wrap n", "+wrap");
        let mut body = "  let a0 = n +wrap n;\n".to_owned();
        for index in 1..size {
            body.push_str(&format!("  let a{index} = a{0} +wrap a{0};\n", index - 1));
        }
        let make = format!(
            "fn make(n: u64) -> out: u64 pure contract {{\n{defines}  ensures out == d{last};\n}} {{\n{body}  return a{last};\n}}\n\n"
        );
        let callee = need("u64", &defines, &format!("d{last}"));
        let contract = format!("{defines}  requires forall small(k in 0_u64..v^.len): v^[k] < d{last};\n");
        format!(
            "{make}{callee}fn relay(v: &[u64], n: u64) -> result: unit pure contract {{\n{contract}}} {{\n  let got = make(n: n);\n  need(v: v, n: n);\n  return unit;\n}}\n\n{MAIN}"
        )
    };
    let counted = |size: usize| {
        let counting = Counting::start();
        let verdict = said(&program(size));
        (verdict, [Tally::Define, Tally::Application, Tally::Term, Tally::Comparison, Tally::Walk].map(|tally| counting.of(tally)))
    };
    let (small_said, small) = counted(8);
    let (large_said, large) = counted(12);
    assert_eq!((small_said.as_str(), large_said.as_str()), ("accepted", "accepted"));
    // Half as long again is at most twice the work; a tree walk is sixteen
    // times as much.
    assert!(
        small.iter().zip(&large).all(|(&few, &many)| many <= 2 * few),
        "definitions, applications, terms, comparisons and walks: {small:?} at 8, {large:?} at 12"
    );
    assert!(small[1] > 0 && small[2] > 0, "{small:?}");
}
