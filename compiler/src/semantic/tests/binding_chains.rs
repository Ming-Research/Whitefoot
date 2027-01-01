//! Bindings that each name the one before twice [FN-3]: a chain of `n` stands
//! for `2^n` functions written out, and is checked as the `n` it names.

use std::collections::HashSet;
use std::fmt::Write as _;

use super::super::check::instance_work;
use super::super::model::CheckedStatement;
use super::with_semantics;
use crate::SemanticOutcome;
use crate::diagnostic_repairs::{DESCRIBED_CLOSE, DESCRIBED_OPEN, replace_described};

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
        let _ = symbols(&format!(
            "{HEAD}{}{}",
            chain("B", "same", depth),
            main(&[call])
        ));
        instance_work::take()
    });
    assert!(
        short.expansions > 0 && short.identity_bytes > 0,
        "{short:?}"
    );
    assert!(
        2 * long.expansions <= 5 * short.expansions,
        "{short:?} {long:?}"
    );
    assert!(
        2 * long.identity_bytes <= 5 * short.identity_bytes,
        "{short:?} {long:?}"
    );
}

#[test]
fn chains_that_differ_at_their_first_member_alone_give_different_instances() {
    let calls = ["mix::<B3, B3>", "mix::<C3, C3>"].map(str::to_owned);
    let source = format!(
        "{HEAD}{}{}{}",
        chain("B", "same", 3),
        chain("C", "seven", 3),
        main(&calls)
    );
    let found = symbols(&source);
    let mut distinct = found.clone();
    distinct.sort();
    distinct.dedup();
    assert_eq!((found.len(), distinct.len()), (8, 8), "{found:?}");
    // An ordinal stands where two instances would take one symbol.
    assert!(
        found.iter().all(|symbol| symbol
            .rsplit('$')
            .next()
            .is_some_and(|suffix| suffix.len() == 16)),
        "{found:?}"
    );
}

#[test]
fn an_instance_over_a_plain_function_is_named_by_its_spelling() {
    let source = format!(
        "{HEAD}{}{}",
        chain("B", "same", 0),
        main(&["mix::<B0, B0>".to_owned()])
    );
    let digest = crate::spec::sha256::digest(b"<u8,fn same,u8,fn same>");
    let suffix = digest[..8].iter().fold(String::new(), |mut out, byte| {
        let _ = write!(out, "{byte:02x}");
        out
    });
    assert_eq!(symbols(&source), [format!("mix$instance${suffix}")]);
}

/// [FN-3] a chain is expanded by its length in few expansions.
#[test]
fn a_chain_is_expanded_by_its_length() {
    let expansions = [10, 40].map(|depth| {
        let _ = instance_work::take();
        let source = format!(
            "{HEAD}{}{}",
            chain("B", "same", depth),
            main(&[format!("mix::<B{depth}, B{depth}>")])
        );
        with_semantics(source.as_bytes(), |outcome| {
            assert!(
                matches!(outcome, SemanticOutcome::Complete(_)),
                "{outcome:?}"
            );
        });
        instance_work::take().expansions
    });
    assert!(
        expansions[0] > 0 && expansions[1] <= 5 * expansions[0],
        "{expansions:?} at 10 and 40 levels"
    );
}

/// [TYPE-5, FN-3] what a chain gives does not rest on where its bindings are
/// written: each written before the one it names gives the same instances.
#[test]
fn a_chain_written_from_its_last_binding_gives_the_same_instances() {
    let bindings = chain("B", "same", 4);
    let mut backwards = bindings.split_inclusive("}\n\n").collect::<Vec<_>>();
    backwards.reverse();
    let [mut forwards, mut backwards] = [bindings.clone(), backwards.concat()].map(|bindings| {
        symbols(&format!(
            "{HEAD}{bindings}{}",
            main(&["mix::<B4, B4>".to_owned()])
        ))
    });
    forwards.sort();
    backwards.sort();
    assert_eq!((forwards.len(), &forwards), (5, &backwards));
}

/// A function that holds an object over `B{depth}` in an atomic statement.
fn holding(depth: usize) -> String {
    format!(
        "{HEAD}struct Kept<interface Work<T>> {{\n  value: T;\n}}\n\n{}fn hold(one: &Shared<Kept<B{depth}>>) -> result: unit reads(one) waits {{\n  atomic a = &one^ {{\n    set a^.value = 1_u8;\n  }}\n  return unit;\n}}\n\n{}",
        chain("B", "same", depth),
        main(&["same".to_owned()])
    )
}

/// [FN-3] the name kept of an object's type for the lock ledger, each time an
/// atomic statement holds one, grows with the chain its type is over and not
/// with the paths through it; and objects over two chains have two names.
#[test]
fn the_name_of_an_object_s_type_grows_with_its_chain_and_not_its_paths() {
    let [(short, few), (long, many)] = [8, 16].map(|depth| {
        instance_work::take();
        let bytes = with_semantics(holding(depth).as_bytes(), |outcome| {
            let SemanticOutcome::Complete(checked) = outcome else {
                panic!("the program checks: {outcome:?}");
            };
            let hold = checked
                .data
                .functions
                .iter()
                .find(|function| function.name == "hold")
                .expect("hold");
            let targets = hold
                .body
                .iter()
                .flatten()
                .find_map(|statement| match statement {
                    CheckedStatement::Atomic { targets, .. } => Some(targets),
                    _ => None,
                });
            let [target] = targets.expect("an atomic statement").as_slice() else {
                panic!("one target");
            };
            target.ledger_state.len()
        });
        (bytes, instance_work::take().diagnostic)
    });
    assert!(
        short > 0 && 2 * long <= 5 * short,
        "{short} bytes at 8 levels, {long} at 16"
    );
    assert!(
        few > 0 && 2 * many <= 5 * few,
        "{few} types displayed at 8 levels, {many} at 16"
    );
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
                assert!(
                    text.matches("Kept<").count() >= 2 && text.contains("fn mix"),
                    "{text:.2000}"
                );
                text
            }
            other => panic!("the types are two: {other:?}"),
        })
    };
    let written = refusal(3);
    assert!(
        !written.contains(DESCRIBED_OPEN) && !written.contains("digest"),
        "{written}"
    );
    let [short, long] = [8, 16].map(|depth| {
        let text = refusal(depth);
        let source = replace_described(&text, "described").expect("each description is closed");
        assert!(
            source.contains("mix::<described>") && !source.contains("digest"),
            "{text:.4000}"
        );
        let descriptions = text
            .split(DESCRIBED_OPEN)
            .skip(1)
            .filter_map(|rest| rest.split(DESCRIBED_CLOSE).next())
            .collect::<HashSet<_>>();
        assert_eq!(descriptions.len(), 2, "one for each chain: {text:.4000}");
        text.len()
    });
    assert!(
        2 * long <= 5 * short,
        "{short} bytes at 8 levels, {long} at 16"
    );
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
    assert!(
        2 * long <= 5 * short,
        "{short} bytes at 8 levels, {long} at 16"
    );
}

#[test]
fn repeated_type_arguments_share_identity_work() {
    let counts = [5, 10].map(|depth| {
        let mut source = String::from("struct Pair<A: drop, B: drop> {\n  left: A;\n  right: B;\n}\n\n");
        for level in 0..depth {
            let _ = writeln!(source, "fn level{level}<T: drop>() -> result: u8 pure {{\n  return level{}::<Pair<T, T>>();\n}}\n", level + 1);
        }
        let _ = writeln!(source, "fn level{depth}<T: drop>() -> result: u8 pure {{\n  return 7_u8;\n}}\n");
        source.push_str("fn main() -> status: std::process::ExitStatus pure {\n  let value = level0::<u8>();\n  return std::process::exit_status(code: value);\n}\n");
        instance_work::take();
        with_semantics(source.as_bytes(), |outcome| {
            let SemanticOutcome::Complete(checked) = outcome else {
                panic!("the chain checks: {outcome:?}");
            };
            let names: Vec<_> = checked.data.executable_functions()
                .filter(|f| f.name.starts_with("level"))
                .map(|f| f.symbol.clone()).collect();
            assert_eq!(names.len(), depth + 1, "{names:?}");
        });
        instance_work::take()
    });
    let [short, long] = counts;
    for (before, after) in [
        (short.identity_bytes, long.identity_bytes),
        (short.concrete, long.concrete),
        (short.ordered, long.ordered),
        (short.written, long.written),
    ] {
        assert!(before > 0 && after > 0 && after <= 3 * before, "{counts:?}");
    }
}

#[test]
fn accepted_frozen_content_needs_no_diagnostic_path() {
    let source = b"struct Pair<A: drop, B: drop> {\n  left: A;\n  right: B;\n}\n\nfn keep<T: drop>(data: Frozen<Pair<T, T>>) -> result: Frozen<Pair<T, T>> pure {\n  return move data;\n}\n";
    instance_work::take();
    super::assert_accepts(source);
    let work = instance_work::take();
    assert!(work.frozen_visits > 0 && work.path_bytes == 0, "{work:?}");
}

#[test]
fn repeated_nominal_symbols_follow_the_ordered_leaves() {
    let terminal = |seeds: &[&str], extra: &str| {
        let mut source = format!("{extra}struct Pair<A: drop, B: drop> {{\n}}\n\n");
        for level in 0..6 {
            let _ = writeln!(
                source,
                "fn step{level}<T: drop>() -> result: u8 pure {{\n  return step{}::<Pair<T, T>>();\n}}\n",
                level + 1
            );
        }
        source.push_str("fn step6<T: drop>() -> result: u8 pure {\n  return 7_u8;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n");
        for (index, seed) in seeds.iter().enumerate() {
            let _ = writeln!(source, "  let value{index} = step0::<{seed}>();");
        }
        source.push_str("  return std::process::exit_status(code: value0);\n}\n");
        with_semantics(source.as_bytes(), |outcome| {
            let SemanticOutcome::Complete(checked) = outcome else {
                panic!("ordered arguments check: {outcome:?}");
            };
            checked
                .data
                .executable_functions()
                .filter(|f| f.name == "step6")
                .map(|f| f.symbol.clone())
                .collect::<HashSet<_>>()
        })
    };
    let a = "Pair<u8, u16>";
    let b = "Pair<u16, u8>";
    let first = terminal(&[a], "");
    let second = terminal(&[b], "");
    assert_eq!((first.len(), second.len()), (1, 1));
    assert!(first.is_disjoint(&second));
    let expected = first.union(&second).cloned().collect::<HashSet<_>>();
    assert_eq!(terminal(&[b, a, b], "struct Extra {\n}\n\n"), expected);
}

fn tree(n: usize, wide: usize) -> String {
    if n == 1 {
        return if wide == 0 { "u8" } else { "u16" }.to_owned();
    }
    let left = tree(n / 2, wide.min(n / 2));
    let right = tree(n - n / 2, wide.saturating_sub(n / 2));
    format!("Pair<{left}, {right}>")
}

/// Each internal Pair adds eight punctuation/name bytes to its two children.
/// The argument of Box straddles the byte limit by changing one leaf.
#[test]
fn type_argument_descriptions_start_after_one_thousand_bytes() {
    let refusal = |wide| {
        let ty = tree(100, wide);
        assert_eq!(ty.len(), 992 + wide);
        let source = format!(
            "struct Pair<A: copy, B: copy> {{\n  left: A;\n  right: B;\n}}\n\nfn need(one: u8) -> result: u8 pure {{\n  return one;\n}}\n\nfn bad(one: Box<{ty}>) -> result: u8 pure {{\n  return need(one: move one);\n}}\n"
        );
        with_semantics(source.as_bytes(), |outcome| {
            assert!(matches!(&outcome, SemanticOutcome::SourceIssue { .. }));
            let text = format!("{outcome:?}");
            if wide == 8 {
                assert!(text.contains(&format!("Box<{ty}>")), "{text}");
                return String::new();
            }
            let (_, rest) = text
                .split_once("Box<‹arguments too long to write out, digest ")
                .expect("outer Box is described");
            rest.split_once("›>").unwrap().0.to_owned()
        })
    };
    refusal(8);
    let first = refusal(9);
    assert_eq!(first.len(), 16);
    assert_eq!(first, refusal(9));
    assert_ne!(first, refusal(10));
}

/// The bounded spelling of an interface argument contributes its UTF-8
/// bytes to the containing type. Measure it from the original ledger.
#[test]
fn lock_ledger_counts_an_already_described_function_once() {
    let state = |source: &str| {
        with_semantics(source.as_bytes(), |outcome| {
            let SemanticOutcome::Complete(checked) = outcome else {
                panic!("state checks: {outcome:?}");
            };
            checked
                .data
                .functions
                .iter()
                .find(|f| f.name == "hold")
                .unwrap()
                .body
                .iter()
                .flatten()
                .find_map(|statement| match statement {
                    CheckedStatement::Atomic { targets, .. } => {
                        Some(targets[0].ledger_state.clone())
                    }
                    _ => None,
                })
                .expect("atomic target")
        })
    };
    let original = holding(8);
    let name = state(&original);
    let args = name
        .strip_prefix("Kept<")
        .unwrap()
        .strip_suffix('>')
        .unwrap();
    assert!(args.contains("mix::<‹"), "{args}");
    let room = 1000 - args.len() - ", ".len();
    let leaves = (room + 8) / 10;
    let wide = (room + 8) % 10;
    assert!(wide < leaves);
    for extra in 0..=1 {
        let padding = tree(leaves, wide + extra);
        let source = original.replace("struct Kept<interface Work<T>>", "struct Pair<A: copy, B: copy> {\n  left: A;\n  right: B;\n}\n\nstruct Kept<interface Work<T>, U: drop>")
            .replace("Kept<B8>", &format!("Kept<B8, {padding}>"));
        let name = state(&source);
        let full = format!("Kept<{args}, {padding}>");
        assert_eq!(full.len(), "Kept<>".len() + 1000 + extra);
        if extra == 0 {
            assert_eq!(name, full);
        } else {
            assert!(
                name.starts_with("Kept<‹arguments too long to write out, digest "),
                "{name}"
            );
        }
    }
}

/// Declarations whose instances differ in one argument of each kind.
fn declared_leaves() -> String {
    format!(
        "{HEAD}{}{}struct Pair<A: drop, B: drop> {{\n}}\n\nstruct Packet<const n: u64> {{\n}}\n\nstruct Kept<interface Work<T>> {{\n}}\n\nstruct Twin<interface Work<T>> {{\n}}\n\n",
        chain("B", "same", 3),
        chain("C", "seven", 3)
    )
}

/// [FN-2] two types are one only when their constructors and their ordered
/// arguments are. Neighbours differ in one of these.
const LEAVES: [&str; 26] = [
    "u8",
    "Bool",
    "Option<u8>",
    "Option<Option<u8>>",
    "Result<u8, u16>",
    "Result<u16, u8>",
    "Box<u8>",
    "Frozen<u8>",
    "Shared<u8>",
    "SharedRead<u8>",
    "Array<u8, 2>",
    "Array<u8, 3>",
    "Array<u16, 3>",
    "Slots<u8, 2>",
    "Slots<u8, 3>",
    "Ring<u8, 3>",
    "Box<Array<u8>>",
    "Box<Slots<u8>>",
    "Box<Ring<u8>>",
    "Packet<2>",
    "Packet<3>",
    "Kept<B0>",
    "Kept<C0>",
    "Twin<C0>",
    "Kept<B3>",
    "Kept<C3>",
];

/// [FN-2, MOD-8] a digest stands for a long argument, and still each kind of
/// difference below it gives an instance and a symbol of its own.
#[test]
fn every_kind_of_difference_below_a_long_argument_gives_its_own_symbol() {
    let mut source = declared_leaves();
    for level in 0..6 {
        let _ = writeln!(
            source,
            "fn step{level}<T: drop>() -> result: u8 pure {{\n  return step{}::<Pair<T, T>>();\n}}\n",
            level + 1
        );
    }
    source.push_str("fn step6<T: drop>() -> result: u8 pure {\n  return 7_u8;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n");
    for (index, leaf) in LEAVES.iter().enumerate() {
        let _ = writeln!(source, "  let value{index} = step0::<{leaf}>();");
    }
    source.push_str("  return std::process::exit_status(code: value0);\n}\n");
    with_semantics(source.as_bytes(), |outcome| {
        let SemanticOutcome::Complete(checked) = outcome else {
            panic!("every leaf checks: {outcome:?}");
        };
        let symbols = checked
            .data
            .executable_functions()
            .filter(|function| function.name == "step6")
            .map(|function| function.symbol.clone())
            .collect::<Vec<_>>();
        let distinct = symbols.iter().collect::<HashSet<_>>();
        assert_eq!(
            (symbols.len(), distinct.len()),
            (LEAVES.len(), LEAVES.len())
        );
        // An ordinal stands where two instances would take one symbol.
        assert!(
            symbols.iter().all(|symbol| symbol
                .rsplit('$')
                .next()
                .is_some_and(|suffix| suffix.len() == 16)),
            "{symbols:?}"
        );
    });
}

/// The cost of an identity follows the shared structure whichever
/// constructor repeats the argument [FN-2].
#[test]
fn every_constructor_that_repeats_an_argument_shares_its_identity() {
    for repeated in [
        "Result<T, T>",
        "Pair<Option<T>, Box<T>>",
        "Pair<Array<T, 2>, Slots<T, 2>>",
        "Pair<Frozen<T>, Box<Ring<T>>>",
    ] {
        let [short, long] = [5, 10].map(|depth| {
            let mut source = "struct Pair<A: drop, B: drop> {\n}\n\n".to_owned();
            for level in 0..depth {
                let _ = writeln!(
                    source,
                    "fn level{level}<T: drop>() -> result: u8 pure {{\n  return level{}::<{repeated}>();\n}}\n",
                    level + 1
                );
            }
            let _ = write!(
                source,
                "fn level{depth}<T: drop>() -> result: u8 pure {{\n  return 7_u8;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  let value = level0::<u8>();\n  return std::process::exit_status(code: value);\n}}\n"
            );
            instance_work::take();
            super::assert_accepts(source.as_bytes());
            instance_work::take().identity_bytes
        });
        assert!(
            short > 0 && long <= 3 * short,
            "{repeated}: {short} bytes at 5 levels, {long} at 10"
        );
    }
}

/// [DIAG-1] the digest in a description tells apart two long types that
/// differ in one argument of any kind, far below the described list.
#[test]
fn long_descriptions_tell_every_kind_of_argument_apart() {
    let described = |leaf: &str| {
        let mut ty = leaf.to_owned();
        while ty.len() <= 1_000 {
            ty = format!("Pair<{ty}, {ty}>");
        }
        let source = format!(
            "{}fn need(one: u8) -> result: u8 pure {{\n  return one;\n}}\n\nfn bad(one: Box<{ty}>) -> result: u8 pure {{\n  return need(one: move one);\n}}\n",
            declared_leaves()
        );
        with_semantics(source.as_bytes(), |outcome| {
            assert!(
                matches!(&outcome, SemanticOutcome::SourceIssue { .. }),
                "{outcome:?}"
            );
            let text = format!("{outcome:?}");
            let (_, rest) = text
                .split_once("Box<\u{2039}arguments too long to write out, digest ")
                .unwrap_or_else(|| panic!("{leaf} is described: {text:.2000}"));
            rest.split_once("\u{203a}>").unwrap().0.to_owned()
        })
    };
    // The leaves of a pair have one length, so they are repeated equally
    // often and differ in themselves alone.
    for (left, right) in [
        ("Result<u8, u16>", "Result<u16, u8>"),
        ("Array<u8, 2>", "Array<u8, 3>"),
        ("Slots<u8, 2>", "Array<u8, 2>"),
        ("Box<Array<u8>>", "Box<Slots<u8>>"),
        ("Packet<2>", "Packet<3>"),
        ("Kept<B0>", "Kept<C0>"),
        ("Kept<C0>", "Twin<C0>"),
        ("Kept<B3>", "Kept<C3>"),
    ] {
        assert_eq!(described(left), described(left));
        assert_ne!(described(left), described(right), "{left} and {right}");
    }
}

/// [DIAG-5, LIV-1] a list that fits still cannot stand in a source edit when
/// a function argument in it is described, and a type that holds none keeps
/// the edit.
#[test]
fn a_description_inside_a_short_list_stays_out_of_the_release_edit() {
    let repair = |ty: &str| {
        let source = format!(
            "{}fn finish(pool: Box<{ty}>, flag: Bool) -> result: unit pure {{\n  if flag {{\n    let released_pool = move pool;\n  }}\n  return unit;\n}}\n",
            declared_leaves() + &chain("D", "same", 8)
        );
        with_semantics(source.as_bytes(), |outcome| {
            let SemanticOutcome::SourceIssue { issue } = outcome else {
                panic!("the owner is left on one edge: {outcome:?}");
            };
            assert_eq!(issue.rule_id(), "LIV-1");
            format!("{:?}", issue.kind())
        })
    };
    let short = repair("Packet<2>");
    assert!(
        short.contains("release::<Box<Packet<2>>>(value: move pool);"),
        "{short}"
    );
    let described = repair("Kept<D8>");
    assert!(
        described.contains("consume it on every predecessor, on none, or commit a value back"),
        "{described}"
    );
    assert!(!described.contains("release::<"), "{described}");
}
