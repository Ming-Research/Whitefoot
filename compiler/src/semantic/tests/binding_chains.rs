//! Bindings that each name the one before twice [FN-3]: a chain of `n` stands
//! for `2^n` functions written out, and is checked as the `n` it names.

use std::collections::HashSet;
use std::fmt::Write as _;

use super::super::check::instance_work;
use super::super::model::CheckedStatement;
use super::{with_semantics, with_semantics_under};
use crate::diagnostic_repairs::{DESCRIBED_CLOSE, DESCRIBED_OPEN, replace_described};
use crate::{RuleSet, SemanticOutcome};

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

/// A function that holds an object over `B{depth}` and one over
/// `{second}{depth}` in one atomic statement, and writes both in one call.
fn holding(second: &str, depth: usize) -> String {
    format!(
        "{HEAD}struct Kept<interface Work<T>> {{\n  value: T;\n}}\n\n{}{}fn fill(one: &u8, two: &u8) -> result: unit writes(one), writes(two) {{\n  set one^ = 1_u8;\n  set two^ = 2_u8;\n  return unit;\n}}\n\nfn both(one: &Shared<Kept<B{depth}>>, two: &Shared<Kept<{second}{depth}>>) -> result: unit reads(one), reads(two) waits {{\n  atomic a = &one^, b = &two^ {{\n    fill(one: &a^.value, two: &b^.value);\n  }}\n  return unit;\n}}\n\n{}",
        chain("B", "same", depth),
        chain("C", "seven", depth),
        main(&["same".to_owned()])
    )
}

/// [TYPE-5, SHARE-2] the objects two parameters name may be one where their
/// types are one: a call that writes both is refused over one chain, and not
/// over two that differ at their first member alone.
#[test]
fn two_objects_may_be_one_only_where_their_chains_are_one() {
    let accepted = |second: &str| {
        with_semantics(holding(second, 6).as_bytes(), |outcome| match outcome {
            SemanticOutcome::Complete(_) => true,
            SemanticOutcome::SourceIssue { .. } => false,
            other => panic!("the program has a verdict: {other:?}"),
        })
    };
    assert!(accepted("C"), "objects of two types are two");
    assert!(!accepted("B"), "objects of one type may be one");
}

/// [FN-3] the name kept of an object's type for the lock ledger, each time an
/// atomic statement holds one, grows with the chain its type is over and not
/// with the paths through it; and objects over two chains have two names.
#[test]
fn the_name_of_an_object_s_type_grows_with_its_chain_and_not_its_paths() {
    let [short, long] = [8, 16].map(|depth| {
        with_semantics(holding("C", depth).as_bytes(), |outcome| {
            let SemanticOutcome::Complete(checked) = outcome else {
                panic!("the program checks: {outcome:?}");
            };
            let both = checked.data.functions.iter().find(|function| function.name == "both").expect("both");
            let targets = both.body.iter().flatten().find_map(|statement| match statement {
                CheckedStatement::Atomic { targets, .. } => Some(targets),
                _ => None,
            });
            let names = targets.expect("an atomic statement").iter().map(|target| &target.ledger_state).collect::<Vec<_>>();
            assert_ne!(names[0], names[1], "at {depth} levels");
            names.iter().map(|name| name.len()).sum::<usize>()
        })
    });
    assert!(short > 0 && 2 * long <= 5 * short, "{short} bytes at 8 levels, {long} at 16");
}

/// [FN-3, TYPE-5] a refusal of a value of one chain's type where the other's
/// is asked names both types, and grows with the chains and not their paths.
/// Arguments too long to write out are described between the marks of a
/// description [DIAG-1], in other words for each chain; short ones are source.
#[test]
fn a_refusal_that_names_types_over_chains_grows_with_their_length() {
    let refusal = |depth: usize| {
        let source = format!(
            "{HEAD}struct Kept<interface Work<T>> {{\n  value: T;\n}}\n\n{}{}fn opened(one: Kept<B{depth}>) -> result: u8 pure {{\n  return one.value;\n}}\n\nfn handed(one: Kept<C{depth}>) -> result: u8 pure {{\n  return opened(one: one);\n}}\n\n{}",
            chain("B", "same", depth),
            chain("C", "seven", depth),
            main(&["same".to_owned()])
        );
        with_semantics(source.as_bytes(), |outcome| match outcome {
            SemanticOutcome::SourceIssue { .. } => {
                let text = format!("{outcome:?}");
                assert!(text.matches("Kept<").count() >= 2 && text.contains("fn mix"), "{text:.2000}");
                text
            }
            other => panic!("the types are two: {other:?}"),
        })
    };
    let written = refusal(3);
    assert!(!written.contains(DESCRIBED_OPEN) && !written.contains("digest"), "{written}");
    let [short, long] = [8, 16].map(|depth| {
        let text = refusal(depth);
        let source = replace_described(&text, "described").expect("each description is closed");
        assert!(source.contains("mix::<described>") && !source.contains("digest"), "{text:.4000}");
        let descriptions = text
            .split(DESCRIBED_OPEN)
            .skip(1)
            .filter_map(|rest| rest.split(DESCRIBED_CLOSE).next())
            .collect::<HashSet<_>>();
        assert_eq!(descriptions.len(), 2, "one for each chain: {text:.4000}");
        text.len()
    });
    assert!(2 * long <= 5 * short, "{short} bytes at 8 levels, {long} at 16");
}

/// [FN-2, FN-3] a generic function that holds an object over its own formal
/// group, called with a chain: the instance's names of the type grow with the
/// chain, and one object named from inside and outside has one name.
#[test]
fn a_generic_function_s_object_over_a_chain_has_the_name_its_caller_gives_it() {
    let [short, long] = [8, 16].map(|depth| {
        let source = format!(
            "{HEAD}struct Kept<interface Work<T>> {{\n  value: T;\n}}\n\n{}fn inner<interface Work<F>>(one: &Shared<Kept<Work<F>>>, given: F) -> result: unit reads(one) waits {{\n  atomic a = &one^ {{\n    set a^.value = given;\n  }}\n  return unit;\n}}\n\nfn outer(one: &Shared<Kept<B{depth}>>) -> result: unit reads(one) waits {{\n  inner::<B{depth}>(one: one, given: 1_u8);\n  atomic a = &one^ {{\n    set a^.value = 2_u8;\n  }}\n  return unit;\n}}\n\n{}",
            chain("B", "same", depth),
            main(&["same".to_owned()])
        );
        with_semantics(source.as_bytes(), |outcome| {
            let SemanticOutcome::Complete(checked) = outcome else {
                panic!("the program checks: {outcome:?}");
            };
            let names = checked
                .data
                .executable_functions()
                .filter(|function| ["inner", "outer"].contains(&function.name.as_str()))
                .flat_map(|function| function.body.iter().flatten())
                .filter_map(|statement| match statement {
                    CheckedStatement::Atomic { targets, .. } => Some(targets[0].ledger_state.clone()),
                    _ => None,
                })
                .collect::<Vec<_>>();
            assert_eq!(names.len(), 2, "{names:?}");
            assert_eq!(names[0], names[1]);
            names[0].len()
        })
    });
    assert!(2 * long <= 5 * short, "{short} bytes at 8 levels, {long} at 16");
}
