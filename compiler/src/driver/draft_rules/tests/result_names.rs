//! [TYPE-6, FN-9] a result's name is one scope with its signature's
//! parameters, its other results and its contract's definitions, and may not
//! shadow a declaration of the module it competes with. The conditions read
//! the names alone, so they hold for every signature, with a contract or
//! without one, a body or without one.

use super::{MAIN, assert_accepted, rejected};
use crate::RuleSet;

const BODY: &str = "{\n  let kept = 1_u64;\n  return kept;\n}\n";

/// Checks that both rule sets refuse the name written at `cited`, the active
/// rules at FN-9 and the draft's at TYPE-6: the name between the marks.
fn refused(source: &str) {
    let start = source.find('«').expect("a marked name");
    let source = format!("{source}{MAIN}").replace(['«', '»'], "");
    for (rules, rule) in [(RuleSet::Active, "FN-9"), (RuleSet::Draft, "TYPE-6")] {
        let (failure, text) = rejected(&source, rules);
        assert_eq!(failure.rule_id(), Some(rule), "{source}{failure}");
        assert_eq!((super::span(&failure).start, text), (start, "total"), "{source}{failure}");
    }
}

#[test]
fn a_result_name_that_repeats_a_name_of_its_signature_is_refused() {
    let routed = "contract {\n  ensures when Some(value: v): v <= 1_u64;\n}";
    let none = "{\n  return None<u64>();\n}\n";
    refused(&format!("fn probe(total: u64) -> «total»: u64 pure {BODY}"));
    refused(&format!("fn probe(total: u64) -> «total»: u64 pure contract {{\n  requires 1_u64 <= total;\n}} {BODY}"));
    refused(&format!("fn probe(total: u64) -> «total»: u64 pure contract {{\n  ensures total == 1_u64;\n}} {BODY}"));
    refused(&format!("fn probe(total: u64) -> «total»: Option<u64> pure {routed} {none}"));
    refused("fn probe() -> (total: u64, «total»: u64) pure {\n  let kept = 1_u64;\n  return kept, kept;\n}\n");
    refused(&format!("fn probe<const total: u64>() -> «total»: u64 pure {BODY}"));
    refused(
        &format!("fn probe(value: u64) -> total: u64 pure contract {{\n  define «total» = 1_u64;\n  requires value <= total;\n}} {BODY}"),
    );
}

#[test]
fn a_result_name_that_shadows_a_module_s_value_is_refused() {
    refused(&format!("const total: u64 = 1_u64;\n\nfn probe() -> «total»: u64 pure {BODY}"));
    // The declaration's place in the source does not matter.
    refused(&format!("fn probe() -> «total»: u64 pure {BODY}\nconst total: u64 = 1_u64;\n"));
}

#[test]
fn an_interface_member_s_result_name_is_refused_as_a_function_s() {
    refused("interface Gauge {\n  fn apply(total: u64) -> «total»: u64 pure;\n}\n");
    refused("interface Gauge {\n  fn apply() -> (total: u64, «total»: u64) pure;\n}\n");
}

#[test]
fn a_result_name_is_free_in_the_body_and_beside_a_callable() {
    for source in [
        "fn probe() -> total: u64 pure contract {\n  ensures total == 1_u64;\n} {\n  let total = 1_u64;\n  return total;\n}\n",
        "fn total() -> total: u64 pure {\n  return 1_u64;\n}\n",
        "fn first() -> total: u64 pure {\n  return 1_u64;\n}\n\nfn second(total: u64) -> kept: u64 pure {\n  return total;\n}\n",
        "interface Gauge {\n  fn apply(value: u64) -> total: u64 pure;\n  fn again(total: u64) -> value: u64 pure;\n}\n",
    ] {
        let source = format!("{source}{MAIN}");
        for rules in [RuleSet::Active, RuleSet::Draft] {
            assert_accepted(&source, rules);
        }
    }
}
