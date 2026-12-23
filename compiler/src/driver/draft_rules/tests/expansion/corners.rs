//! [FN-12, FN-6] Which writings are applications and when two are one, each
//! by the count the draft's text gives; and the verdict on small graphs
//! against a count of every list, with no stop and no shared term.

use std::collections::{BTreeMap, BTreeSet};

use super::{GRAPH, MAIN, Modules, beyond, judge, levels, program, rejected, structs};
use crate::RuleSet;

/// `level0` to `level8`, over whose sixteen applications 256 lists arrive at
/// `level8<T>`, with `last` as the body of `level8`, then `items`.
fn eight(last: &str, items: &str) -> String {
    let mut chain = levels(8);
    chain[8] = format!("fn level8<T: drop>() -> result: u8 pure {{\n{last}  return 0_u8;\n}}\n");
    format!("{items}\n{}", program(&chain))
}

/// Each source writes two applications of `target` or of what leads there,
/// at two types: 512 lists over eighteen applications.
fn assert_doubled(source: &str, writer: &str, targets: &[&str]) {
    let (failure, cited) = rejected(source, RuleSet::Draft);
    assert!(cited.starts_with(writer), "{cited}\n{failure}");
    let text = failure.to_string();
    let target = targets
        .iter()
        .find(|target| text.contains(&format!("\n  declaration: {target}\n")))
        .unwrap_or_else(|| panic!("none of {targets:?}: {text}"));
    beyond(&failure, target, 288, 18);
}

/// [FN-6] a template is applied where it is constructed: a variant's
/// construction applies its enum [TYPE-6].
#[test]
fn a_variant_construction_applies_its_enum() {
    assert_doubled(
        &eight(
            "  let left = Cell<Option<T>>::Empty();\n  let right = Cell<Box<T>>::Empty();\n",
            "enum Cell<C: drop> {\n  Empty();\n  Full(item: C);\n}\n",
        ),
        "fn level0<",
        &["Cell"],
    );
}

/// [FN-6] and where a payload field names it.
#[test]
fn a_payload_field_applies_its_type() {
    let chain = structs(8).replace(
        "public struct S8<T: drop> {\n  public item: T;\n}\n",
        "enum S8<T: drop> {\n  Left(item: Option<Box<Last<Option<T>>>>);\n  Right(item: Option<Box<Last<Box<T>>>>);\n}\n\nstruct Last<T: drop> {\n  item: T;\n}\n",
    );
    let source = format!("{}{MAIN}", chain.replace("public ", ""));
    assert_doubled(&source, "struct S0<", &["Last"]);
}

/// [FN-6] a function argument is an application at any depth of another
/// application's arguments, a type's included.
#[test]
fn a_supplied_function_is_an_application_at_any_depth() {
    let run = "fn leaf<F: drop>() -> result: u8 pure {\n  return 0_u8;\n}\n\nfn run<fn only() -> result: u8 pure>() -> result: u8 pure {\n  return 0_u8;\n}\n";
    assert_doubled(
        &eight(
            "  let left = run::<fn leaf::<Option<T>>>();\n  let right = run::<fn leaf::<Box<T>>>();\n",
            run,
        ),
        "fn level0<",
        &["run", "leaf"],
    );
    let held = structs(8).replace(
        "  public item: T;\n",
        "  public left: Hold<fn leaf::<Option<T>>>;\n  public right: Hold<fn leaf::<Box<T>>>;\n",
    ) + "struct Hold<fn only() -> result: u8 pure> {\n  item: u8;\n}\n\n";
    assert_doubled(
        &format!("{}{run}{MAIN}", held.replace("public ", "")),
        "struct S0<",
        &["Hold", "leaf"],
    );
}

/// [FN-6] the signature of a function parameter is part of the declaration.
#[test]
fn a_function_parameters_signature_writes_applications() {
    let source = format!(
        "{}fn build<B: drop, fn one(from: S0<Option<B>>) -> result: u8 pure, fn two(from: S0<Box<B>>) -> result: u8 pure>() -> result: u8 pure {{\n  return 0_u8;\n}}\n{MAIN}",
        structs(8).replace("public ", "")
    );
    assert_doubled(&source, "fn build<", &["S8"]);
}

/// [FN-3] admits one interface introduced twice with other binders, and each
/// introduction writes its member's applications at its own.
#[test]
fn each_introduction_of_one_interface_writes_at_its_own_binders() {
    let source = |introduced: &str| {
        format!(
            "{}interface Reader<A: drop> {{\n  fn read(from: S0<A>) -> result: u8 pure;\n}}\n\nfn build<{introduced}>() -> result: u8 pure {{\n  return 0_u8;\n}}\n{MAIN}",
            structs(8).replace("public ", "")
        )
    };
    super::assert_accepted(&source("interface Reader<P>"), RuleSet::Draft);
    assert_doubled(
        &source("interface Reader<P>, interface Reader<Q>"),
        "fn build<",
        &["S8"],
    );
}

/// [FN-3] A binding expands to the functions it selects, whose arguments are
/// closed, so a use of it is no open application and changes no count.
#[test]
fn a_binding_adds_no_open_application() {
    let mut chain = levels(9);
    chain[8] = chain[8].replace(
        "  return 0_u8;",
        "  let bound = run::<Chosen>();\n  return 0_u8;",
    );
    let source = format!(
        "interface Runs {{\n  fn only() -> result: u8 pure;\n}}\n\nbinding Chosen : Runs {{\n  only = level9::<u8>;\n}}\n\nfn run<interface Runs>() -> result: u8 pure {{\n  return 0_u8;\n}}\n\n{}",
        program(&chain)
    );
    assert_doubled(&source, "fn level0<", &["level9"]);
}

/// [FN-12] Const arguments are equal by their operation and ordered terms, an
/// operation over two decimals by its value and a named const by its
/// identity. Each writing below is beside the two that double the lists.
#[test]
fn const_arguments_are_equal_as_the_rule_says() {
    for (written, applications) in [
        // `2 * 3` and `6` are one argument.
        (["T, 2 * 3", "T, 6"], 19),
        // The named const of value 6 is another argument than `6`.
        (["T, SIX", "T, 6"], 20),
        (["T, SIX", "T, SIX"], 19),
    ] {
        let last = format!(
            "  let left = end::<Option<T>, 0>();\n  let right = end::<Box<T>, 0>();\n  let one = end::<{}>();\n  let two = end::<{}>();\n",
            written[0], written[1]
        );
        let source = eight(
            &last,
            "const SIX: u64 = 6_u64;\n\nfn end<E: drop, const n: u64>() -> result: u8 pure {\n  return 0_u8;\n}\n",
        );
        let (failure, cited) = rejected(&source, RuleSet::Draft);
        assert!(cited.starts_with("fn level0<"), "{cited}");
        beyond(&failure, "end", 16 * applications, applications);
    }
}

/// [FN-12] The same holds of the lists that arrive: from `closed`, `n` is a
/// decimal at each level and `n + 1` and `1 + n` have one value, so one list
/// arrives at each. From `step0`, read at its own `n`, they are two.
#[test]
fn an_arriving_operation_over_decimals_is_its_value() {
    let steps = (0..=9)
        .map(|at| {
            let calls = if at == 9 {
                String::new()
            } else {
                let next = at + 1;
                format!("  let left = step{next}::<T, n + 1>();\n  let right = step{next}::<T, 1 + n>();\n")
            };
            format!("fn step{at}<T: drop, const n: u64>() -> result: u8 pure {{\n{calls}  return 0_u8;\n}}\n\n")
        })
        .collect::<String>();
    let source = format!(
        "fn closed<T: drop>() -> result: u8 pure {{\n  return step0::<Option<T>, 1>();\n}}\n\n{steps}{MAIN}"
    );
    let (failure, cited) = rejected(&source, RuleSet::Draft);
    assert!(cited.starts_with("fn step0<"), "{cited}\n{failure}");
    beyond(&failure, "step9", 288, 18);
}

/// [MOD-15, FN-12] A definition repeats its interface declaration's
/// signature, with its own binders, and equal applications are one: the
/// signature's three are counted once beside the one the body adds. From
/// `build` 128 lists arrive at `S7` over each of `S0`'s three applications,
/// 384 over 14 + 4. The declaration in the interface record is the place.
#[test]
fn a_definition_with_other_binders_repeats_its_declarations_applications() {
    let interface = format!(
        "{}public interface Reader<A: drop> {{\n  fn read(from: A) -> result: u8 pure;\n}}\n\npublic struct Wrap<interface Reader<W>> {{\n  public inner: Option<Box<S0<W>>>;\n}}\n\npublic fn build<interface Reader<R>>(one: Wrap<Reader<R>>, two: S0<Option<R>>) -> result: u8 pure doc \"Takes a chain.\";\n",
        structs(7)
    );
    let body = |added: &str| {
        format!(
            "fn hold<H: drop>() -> result: u8 pure {{\n  return 0_u8;\n}}\n\nfn build<interface Reader<Q>>(one: Wrap<Reader<Q>>, two: S0<Option<Q>>) -> result: u8 pure {{\n  doc \"Takes a chain.\";\n{added}  return 0_u8;\n}}\n"
        )
    };
    let verdict = |added: &str| {
        Modules::new(
            GRAPH,
            &[
                ("data/module.wfm", &interface),
                ("data/data.wf", &body(added)),
                ("main.wf", MAIN.trim_start()),
            ],
        )
        .module("pkg::data", false)
    };
    // 256 lists over 14 + 3 applications.
    verdict("").expect("the signature alone is within the limit");
    let failure = verdict("  let part = hold::<S0<Box<Q>>>();\n")
        .expect_err("the body adds a third application of S0");
    beyond(&failure, "S7", 288, 18);
    let location = failure.location().expect("a place");
    assert!(location.path.ends_with("data/module.wfm"), "{failure}");
}

/// A type over the two parameters of its writer.
#[derive(Clone, Eq, Ord, PartialEq, PartialOrd)]
enum Type {
    Parameter(usize),
    Byte,
    Prelude(&'static str, Box<Type>),
    Pair(Box<Type>, Box<Type>),
}

impl Type {
    fn at(&self, arrived: &[Type; 2]) -> Type {
        match self {
            Self::Parameter(at) => arrived[*at].clone(),
            Self::Byte => Self::Byte,
            Self::Prelude(name, item) => Self::Prelude(name, Box::new(item.at(arrived))),
            Self::Pair(left, right) => {
                Self::Pair(Box::new(left.at(arrived)), Box::new(right.at(arrived)))
            }
        }
    }

    fn is_open(&self) -> bool {
        match self {
            Self::Parameter(_) => true,
            Self::Byte => false,
            Self::Prelude(_, item) => item.is_open(),
            Self::Pair(left, right) => left.is_open() || right.is_open(),
        }
    }

    fn written(&self) -> String {
        match self {
            Self::Parameter(at) => ["L", "R"][*at].to_owned(),
            Self::Byte => "u8".to_owned(),
            Self::Prelude(name, item) => format!("{name}<{}>", item.written()),
            Self::Pair(left, right) => format!("Pair<{}, {}>", left.written(), right.written()),
        }
    }

    /// Each application of `Pair` in this type.
    fn pairs(&self, found: &mut Vec<[Type; 2]>) {
        match self {
            Self::Parameter(_) | Self::Byte => {}
            Self::Prelude(_, item) => item.pairs(found),
            Self::Pair(left, right) => {
                found.push([(**left).clone(), (**right).clone()]);
                left.pairs(found);
                right.pairs(found);
            }
        }
    }
}

type Application = (usize, usize, [Type; 2]);

/// How many different elements each declaration's lists and applications on
/// the way have from `origin`: the text of [FN-12], over every list.
fn counts(applications: &BTreeSet<Application>, origin: usize) -> BTreeMap<usize, (usize, usize)> {
    let start = [Type::Parameter(0), Type::Parameter(1)];
    let mut arrived = BTreeSet::new();
    let mut pending = vec![(origin, start)];
    while let Some((at, list)) = pending.pop() {
        for (writer, target, arguments) in applications {
            if *writer == at {
                let next = (*target, [arguments[0].at(&list), arguments[1].at(&list)]);
                if arrived.insert(next.clone()) {
                    pending.push(next);
                }
            }
        }
    }
    let leads = |from: usize, to: usize| {
        let mut reached = BTreeSet::from([from]);
        loop {
            let before = reached.len();
            for (writer, target, _) in applications {
                if reached.contains(writer) {
                    reached.insert(*target);
                }
            }
            if reached.len() == before {
                return reached.contains(&to);
            }
        }
    };
    let targets = arrived.iter().map(|(target, _)| *target);
    targets
        .collect::<BTreeSet<_>>()
        .into_iter()
        .map(|target| {
            let lists = arrived.iter().filter(|(at, _)| *at == target).count();
            let on_the_way = applications
                .iter()
                .filter(|(writer, next, _)| leads(origin, *writer) && leads(*next, target))
                .count();
            (target, (lists, on_the_way))
        })
        .collect()
}

/// Eight functions of two parameters, each writing two to four calls of the next
/// two at arguments drawn from `draw`, and some resetting a parameter in a
/// call of themselves [FN-6].
fn drawn(draw: &mut impl FnMut(usize) -> usize) -> Vec<Vec<(usize, [Type; 2])>> {
    const FUNCTIONS: usize = 8;
    let mut functions = Vec::new();
    for at in 0..FUNCTIONS {
        let mut calls = Vec::new();
        if at + 1 < FUNCTIONS {
            for _ in 0..2 + draw(3) {
                let target = (at + 1 + draw(5) / 4).min(FUNCTIONS - 1);
                let mut argument = || {
                    let parameter = || Box::new(Type::Parameter(0));
                    match draw(8) {
                        0 | 1 => Type::Parameter(0),
                        2 | 3 => Type::Parameter(1),
                        4 => Type::Prelude("Option", parameter()),
                        5 => Type::Prelude("Box", Box::new(Type::Parameter(1))),
                        6 => Type::Pair(parameter(), Box::new(Type::Parameter(1))),
                        _ => Type::Byte,
                    }
                };
                let arguments = [argument(), argument()];
                calls.push((target, arguments));
            }
        }
        match draw(6) {
            0 => calls.push((at, [Type::Byte, Type::Parameter(1)])),
            1 => calls.push((at, [Type::Parameter(0), Type::Byte])),
            _ => {}
        }
        functions.push(calls);
    }
    functions
}

/// The verdict, the judged declaration, the target's allowance and the
/// applications on the way are those of a count of every list, in either
/// order of the declarations.
#[test]
fn drawn_graphs_have_the_verdict_of_a_full_count() {
    const PROGRAMS: usize = 24;
    let mut state = 20_261_223_u64;
    let mut draw = |bound: usize| {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        usize::try_from(state >> 33).expect("31 bits") % bound
    };
    let mut verdicts = [0_usize; 2];
    for case in 0..PROGRAMS {
        let functions = drawn(&mut draw);
        let pair = functions.len();
        let mut applications = BTreeSet::<Application>::new();
        let mut items = Vec::new();
        for (at, calls) in functions.iter().enumerate() {
            let mut body = String::new();
            for (part, (target, arguments)) in calls.iter().enumerate() {
                let [left, right] = arguments;
                body += &format!(
                    "  let part{part} = f{target}::<{}, {}>();\n",
                    left.written(),
                    right.written()
                );
                let mut pairs = Vec::new();
                left.pairs(&mut pairs);
                right.pairs(&mut pairs);
                let written = pairs.into_iter().map(|list| (at, pair, list));
                applications.extend(
                    written
                        .chain([(at, *target, arguments.clone())])
                        .filter(|(_, _, list)| list.iter().any(Type::is_open)),
                );
            }
            items.push((
                at,
                format!(
                    "fn f{at}<L: drop, R: drop>() -> result: u8 pure {{\n{body}  return 0_u8;\n}}\n"
                ),
            ));
        }
        if case % 2 == 1 {
            items.reverse();
        }
        let source = format!(
            "struct Pair<A: drop, B: drop> {{\n  left: A;\n  right: B;\n}}\n\n{}{MAIN}",
            items
                .iter()
                .map(|(_, item)| item.as_str())
                .collect::<Vec<_>>()
                .join("\n")
        );
        let expected = items.iter().find_map(|(at, _)| {
            let beyond = counts(&applications, *at)
                .into_iter()
                .filter(|(_, (lists, on_the_way))| *lists > 16 * on_the_way)
                .collect::<Vec<_>>();
            (!beyond.is_empty()).then_some((*at, beyond))
        });
        let Some((origin, targets)) = expected else {
            verdicts[0] += 1;
            if let Err(failure) = judge(&source, RuleSet::Draft) {
                panic!("program {case} is within the limit: {failure}\n{source}");
            }
            continue;
        };
        verdicts[1] += 1;
        let (failure, cited) = rejected(&source, RuleSet::Draft);
        assert!(
            cited.starts_with(&format!("fn f{origin}<")),
            "program {case}: {cited}\n{failure}"
        );
        let text = failure.to_string();
        let name = |target: usize| match target {
            target if target == pair => "Pair".to_owned(),
            target => format!("f{target}"),
        };
        let (target, (_, on_the_way)) = targets
            .iter()
            .find(|(target, _)| text.contains(&format!("\n  declaration: {}\n", name(*target))))
            .unwrap_or_else(|| panic!("program {case} reports a target within its limit: {text}"));
        beyond(&failure, &name(*target), 16 * on_the_way, *on_the_way);
    }
    assert!(
        verdicts.iter().all(|count| *count >= 8),
        "the draw meets both verdicts: {verdicts:?}"
    );
}
