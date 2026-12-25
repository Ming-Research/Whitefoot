//! Bindings that each name the one before twice [FN-3]: a chain of `n` stands
//! for `2^n` functions written out, and is checked as the `n` it names.

use std::fmt::Write as _;

use super::super::check::instance_work;
use super::{with_semantics, with_semantics_under};
use crate::{RuleSet, SemanticOutcome, SemanticRule};

const HEAD: &str = "\
interface Work<T: copy> {
  fn run(value: T) -> result: T pure;
}

fn same(value: u8) -> result: u8 pure {
  return value;
}

fn seven(value: u8) -> result: u8 pure {
  return 7_u8;
}

fn mix<interface Work<A>, interface Work<B>>(value: u8) -> result: u8 pure {
  return value;
}

";

/// The bindings `{name}0`, over `first`, to `{name}{depth}`, each of which
/// names the one before twice.
fn chain(name: &str, first: &str, depth: usize) -> String {
    let mut out = format!("binding {name}0 : Work<u8> {{\n  run = {first};\n}}\n\n");
    for level in 1..=depth {
        let below = level - 1;
        let _ = write!(
            out,
            "binding {name}{level} : Work<u8> {{\n  run = mix::<{name}{below}, {name}{below}>;\n}}\n\n"
        );
    }
    out
}

fn main(calls: &[String]) -> String {
    let mut out = "fn main() -> status: std::process::ExitStatus pure {\n".to_owned();
    for (index, call) in calls.iter().enumerate() {
        let _ = writeln!(out, "  let given{index} = {call}(value: 1_u8);");
    }
    out.push_str("  return std::process::exit_status(code: given0);\n}\n");
    out
}

/// The symbols of the instances of `mix` that `source` is checked with.
fn symbols(source: &str) -> Vec<String> {
    with_semantics(source.as_bytes(), |outcome| {
        let SemanticOutcome::Complete(checked) = outcome else {
            panic!("the chain checks: {outcome:?}");
        };
        checked
            .data
            .executable_functions()
            .filter(|function| function.name == "mix")
            .map(|function| function.symbol.clone())
            .collect()
    })
}

#[test]
fn a_chain_of_bindings_is_expanded_by_its_length_and_not_its_paths() {
    let [short, long] = [10, 20].map(|depth| {
        let _ = instance_work::take();
        let call = format!("mix::<B{depth}, B{depth}>");
        let _ = symbols(&format!("{HEAD}{}{}", chain("B", "same", depth), main(&[call])));
        instance_work::take()
    });
    assert!(short.expansions > 0 && short.identity_bytes > 0, "{short:?}");
    assert!(2 * long.expansions <= 5 * short.expansions, "{short:?} {long:?}");
    assert!(2 * long.identity_bytes <= 5 * short.identity_bytes, "{short:?} {long:?}");
}

#[test]
fn chains_that_differ_at_their_first_member_alone_give_different_instances() {
    let calls = ["mix::<B3, B3>", "mix::<C3, C3>"].map(str::to_owned);
    let source = format!("{HEAD}{}{}{}", chain("B", "same", 3), chain("C", "seven", 3), main(&calls));
    let found = symbols(&source);
    let mut distinct = found.clone();
    distinct.sort();
    distinct.dedup();
    assert_eq!((found.len(), distinct.len()), (8, 8), "{found:?}");
    // An ordinal stands where two instances would take one symbol.
    assert!(found.iter().all(|symbol| symbol.rsplit('$').next().is_some_and(|suffix| suffix.len() == 16)), "{found:?}");
}

#[test]
fn an_instance_over_a_plain_function_is_named_by_its_spelling() {
    let source = format!("{HEAD}{}{}", chain("B", "same", 0), main(&["mix::<B0, B0>".to_owned()]));
    let digest = crate::spec::sha256::digest(b"<u8,fn same,u8,fn same>");
    let suffix = digest[..8].iter().fold(String::new(), |mut out, byte| {
        let _ = write!(out, "{byte:02x}");
        out
    });
    assert_eq!(symbols(&source), [format!("mix$instance${suffix}")]);
}

/// [FN-3] a chain is expanded by its length under the draft's rules too.
#[test]
fn a_chain_is_expanded_by_its_length_under_the_draft_s_rules() {
    let expansions = [10, 40].map(|depth| {
        let _ = instance_work::take();
        let source = format!("{HEAD}{}{}", chain("B", "same", depth), main(&[format!("mix::<B{depth}, B{depth}>")]));
        with_semantics_under(source.as_bytes(), RuleSet::Draft, |outcome| {
            assert!(matches!(outcome, SemanticOutcome::Complete(_)), "{outcome:?}");
        });
        instance_work::take().expansions
    });
    assert!(expansions[0] > 0 && expansions[1] <= 5 * expansions[0], "{expansions:?} at 10 and 40 levels");
}

/// [TYPE-5, FN-3] what a chain gives does not rest on where its bindings are
/// written: each written before the one it names gives the same instances.
#[test]
fn a_chain_written_from_its_last_binding_gives_the_same_instances() {
    let bindings = chain("B", "same", 4);
    let mut backwards = bindings.split_inclusive("}\n\n").collect::<Vec<_>>();
    backwards.reverse();
    let [mut forwards, mut backwards] = [bindings.clone(), backwards.concat()]
        .map(|bindings| symbols(&format!("{HEAD}{bindings}{}", main(&["mix::<B4, B4>".to_owned()]))));
    forwards.sort();
    backwards.sort();
    assert_eq!((forwards.len(), &forwards), (5, &backwards));
}

/// [TYPE-5, SHARE-2] an atomic statement holds two objects only where they
/// cannot be one: objects over chains that differ at their first member alone
/// are of two types, and two over one chain may be one object. The types are
/// compared by the chains' length: `2^40` pairs of members have no end.
#[test]
fn objects_over_long_chains_are_one_type_only_where_the_chains_are_one() {
    let verdict = |second: &str| {
        let source = format!(
            "{HEAD}struct Kept<interface Work<T>> {{\n  value: T;\n}}\n\n{}{}fn both(one: &Shared<Kept<B40>>, two: &Shared<Kept<{second}40>>) -> result: unit reads(one), reads(two) waits {{\n  atomic a = &one^, b = &two^ {{\n    set a^.value = b^.value;\n  }}\n  return unit;\n}}\n\n{}",
            chain("B", "same", 40),
            chain("C", "seven", 40),
            main(&["same".to_owned()])
        );
        with_semantics(source.as_bytes(), |outcome| match outcome {
            SemanticOutcome::Complete(_) => None,
            SemanticOutcome::SourceIssue { issue, .. } => Some(issue.rule()),
            other => panic!("the program has a verdict: {other:?}"),
        })
    };
    assert_eq!(verdict("C"), None);
    assert_eq!(verdict("B"), Some(SemanticRule::Share2));
}
