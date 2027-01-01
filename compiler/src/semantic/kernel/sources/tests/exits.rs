//! [REL-3, REL-4, REL-6] the subscripts a postcondition reads: each owes its
//! bound at every reachable exit that selects the clause, before the clause's
//! instance there, and its record holds that exit's answer.

use super::super::super::derive::{Outcome, Shortcuts};
use super::super::super::state::State;
use super::super::audit::audit;
use super::super::contracts::{ClauseKind, ContractTable};
use super::super::derivation::One;
use super::super::obligations::{self, OwnKind};
use super::super::own::OwnSlot;
use super::super::{Answer, ExitAnswer, Slot, Sources};
use super::{forms_of, kept, with_sources_of};
use crate::ir::IrTerminator;
use crate::semantic::kernel::relation::{
    Formed, Read, Root, Shared, Step, Sum, Version, Written, compare,
};
use crate::semantic::obligations::ObligationSubject;

fn one() -> One {
    One::new(Shortcuts::On)
}

const ROWS: &str = "rows: &Array<Slots<u8, 8>, 4>, i: u64";

/// `probe` over [`ROWS`], returning `result` under `contract`.
fn probe(result: &str, contract: &str, body: &str) -> String {
    format!("fn probe({ROWS}) -> r: {result} pure contract {{\n{contract}}} {{\n{body}}}\n")
}

const WIDTH: &str = "  ensures r <= rows^[i].len;\n";
const ROUTED: &str = "  ensures when Some(value: v): v <= rows^[i].len;\n";

/// The records of the subscripts the function's postconditions read, by the
/// exit in source order and there in the order they are written.
fn reads(state: &State<'_>, sources: &Sources) -> Vec<usize> {
    let mut reads = (0..)
        .zip(&sources.own.records)
        .filter(|(_, record)| record.kind == OwnKind::PostconditionReads)
        .map(|(index, record)| {
            let exit = obligations::exit_statement(state, state.end(record.key.point.block))
                .expect("the exit's statement");
            (exit.components().to_vec(), record.key.read, index)
        })
        .collect::<Vec<_>>();
    reads.sort();
    reads.into_iter().map(|(.., index)| index).collect()
}

/// What one read's record holds of its exit.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Held {
    Proved,
    NotProved,
    NotSelected,
}

fn judged(exit: &ExitAnswer) -> Option<&Answer> {
    match exit {
        ExitAnswer::Judged { answer, .. } => Some(answer),
        ExitAnswer::NotSelected { .. } => None,
    }
}

/// What the record of each of [`reads`] holds.
fn held(state: &State<'_>, sources: &Sources) -> Vec<Held> {
    reads(state, sources)
        .into_iter()
        .map(|read| match &sources.own_answers[read] {
            OwnSlot::Judged(own_goal) if own_goal.answer.outcome == Outcome::Proved => Held::Proved,
            OwnSlot::Judged(_) => Held::NotProved,
            OwnSlot::NotSelected => Held::NotSelected,
            other => panic!("record {read}: {other:?}"),
        })
        .collect()
}

/// The walk answers every record of `probe` in `items`, and its reads'
/// records hold `expected`.
fn assert_held(items: &str, expected: &[Held]) {
    with_sources_of(items, "probe", &mut one(), |kept, state, sources| {
        assert!(
            sources.unanswered.is_empty(),
            "{items}{:?}",
            sources.unanswered
        );
        assert_eq!(held(state, sources), expected, "{items}");
        let defects = audit(state, &kept.function, sources)
            .expect("the audit runs")
            .defects;
        assert_eq!(defects, Vec::<String>::new(), "{items}");
    });
}

/// A guard before one return bounds nothing at the other, and each return's
/// record holds its own answer.
#[test]
fn each_exit_answers_the_reads_it_owes() {
    let body = "  if i < 4_u64 {\n    return 0_u64;\n  }\n  return 0_u64;\n";
    assert_held(&probe("u64", WIDTH, body), &[Held::Proved, Held::NotProved]);
    let bounded = format!("  requires i < 4_u64;\n{WIDTH}");
    assert_held(
        &probe("u64", &bounded, "  return 0_u64;\n"),
        &[Held::Proved],
    );
    let short = format!("  requires i <= 4_u64;\n{WIDTH}");
    assert_held(
        &probe("u64", &short, "  return 0_u64;\n"),
        &[Held::NotProved],
    );
}

/// [REL-2, REL-4] the subscript of an element whose field a postcondition reads owes its bound at
/// the exit. The walk is given its contract in the place of the one written, whose array is longer:
/// the read has the steps `a_postcondition_forms_a_read_of_an_element_s_field` finds the formation
/// to give it.
#[test]
fn an_exit_owes_the_subscript_of_an_element_whose_field_is_read() {
    for (bound, expected) in [("i < 4_u64", Held::Proved), ("i <= 4_u64", Held::NotProved)] {
        let items = format!(
            "struct Node {{\n  first: u64;\n  count: u64;\n}}\n\nfn probe(rows: &Array<Slots<u8, 8>, 8>, nodes: &Array<Node, 4>, i: u64) -> r: u64 pure contract {{\n  requires {bound};\n  ensures r <= rows^[i].len;\n}} {{\n  return 0_u64;\n}}\n"
        );
        let forms = forms_of(&items, &["probe"]);
        let form = kept(&forms, "probe");
        let mut contracts = ContractTable::default();
        for contract in form.contracts.requirements(form.function.id) {
            contracts.add(form.function.id, ClauseKind::Requires, contract.clone());
        }
        let [written] = form.contracts.postconditions(form.function.id) else {
            panic!("one postcondition");
        };
        let mut contract = written.clone();
        let [subscript] = contract.subscripts.as_mut_slice() else {
            panic!("one subscript: {written:?}");
        };
        subscript.base.root = Root::Parameter(1);
        subscript.base_text = "nodes^".to_owned();
        let mut count = subscript.base.clone();
        count.steps.extend([
            Step::Index(Shared::new(subscript.offset.clone())),
            Step::Field(1),
        ]);
        let result = Read {
            root: Root::Result(0),
            steps: Vec::new(),
            version: Version::Exit,
            domain: count.domain,
        };
        contract.reads = vec![(count.clone(), "nodes^[i].count".to_owned())];
        contract.formed = Ok(Formed::Plain(compare(
            &Sum::term(result),
            Written::LessEqual,
            &Sum::term(count),
        )));
        contracts.add(form.function.id, ClauseKind::Ensures, contract);

        let mut state = form.state().expect("the state forms");
        let context = super::super::Context {
            contracts: &contracts,
            ..form.context()
        };
        let sources =
            super::super::form(&mut state, &mut one(), &context).expect("the sources form");
        assert!(
            sources.unanswered.is_empty(),
            "{bound}: {:?}",
            sources.unanswered
        );
        assert_eq!(held(&state, &sources), [expected], "{bound}");
        let defects = audit(&mut state, &form.function, &sources)
            .expect("the audit runs")
            .defects;
        assert_eq!(defects, Vec::<String>::new(), "{bound}");
    }
}

/// [REL-6] an exit that returns another variant than the route's owes the
/// reads nothing, which is their answer there.
#[test]
fn an_exit_the_route_does_not_select_answers_its_reads() {
    let body = "  if i < 4_u64 {\n    return Some<u64>(value: 0_u64);\n  }\n  let absent = None<u64>();\n  return absent;\n";
    assert_held(
        &probe("Option<u64>", ROUTED, body),
        &[Held::Proved, Held::NotSelected],
    );
}

/// An exit no path reaches owes its reads nothing. FN-1 refuses a source
/// that writes one, so the test ends the block before the second return with
/// a jump to the first.
#[test]
fn an_exit_no_path_reaches_owes_its_reads_nothing() {
    let items = probe(
        "u64",
        WIDTH,
        "  if i < 4_u64 {\n    return 0_u64;\n  }\n  return 0_u64;\n",
    );
    let forms = forms_of(&items, &["probe"]);
    let mut form = kept(&forms, "probe").clone();
    let first = form
        .form
        .blocks
        .iter_mut()
        .find_map(|block| match &block.terminator {
            IrTerminator::Match { targets, .. } => {
                let target = targets[0].block;
                block.terminator = IrTerminator::Jump {
                    target,
                    arguments: Vec::new(),
                    drops: Vec::new(),
                };
                Some(target)
            }
            _ => None,
        })
        .expect("the test of `i`");
    let mut state = form.state().expect("the state forms");
    let sources = form
        .sources(&mut state, &mut one())
        .expect("the sources form");
    // The match went, so nothing tests the condition its record names.
    let tested = |record: u32| {
        form.function.obligations[record as usize].subject == ObligationSubject::Condition
    };
    assert!(
        sources.unanswered.iter().all(|(record, _)| tested(*record)),
        "{:?}",
        sources.unanswered
    );
    let held = held(&state, &sources);
    assert_eq!(held.len(), 1, "{first:?}: {held:?}");
    let defects = audit(&mut state, &form.function, &sources)
        .expect("the audit runs")
        .defects;
    assert_eq!(defects, Vec::<String>::new());
}

/// [ERR-3, REL-6] an unrouted clause is owed at the exit a propagated error
/// takes too, and that exit answers the record made for it.
#[test]
fn a_propagated_error_s_exit_answers_its_reads() {
    let items = |bound: &str| {
        format!(
            "fn step(x: u64) -> r: Result<u64, u8> pure {{\n  if x > 9_u64 {{\n    return Err<u64, u8>(error: 1_u8);\n  }}\n  return Ok<u64, u8>(value: x);\n}}\n\nfn probe(rows: &Slots<Slots<u8, 8>, 4>, i: u64) -> r: Result<u64, u8> writes(rows.len), writes(rows.next) contract {{\n  requires rows^.len < rows^.cap;\n{bound}  ensures rows^[i].len <= 8_u64;\n}} {{\n  let fresh = slots_new::<u8, 8>();\n  place_back(window: rows, value: move fresh);\n  let got = propagate step(x: i);\n  return Ok<u64, u8>(value: got);\n}}\n"
        )
    };
    assert_held(
        &items("  requires i < rows^.len;\n"),
        &[Held::Proved, Held::Proved],
    );
    assert_held(&items(""), &[Held::NotProved, Held::NotProved]);
}

/// [REL-4] the subscripts of one clause are judged in the order they are
/// read, the subscripted place's before the one that selects below it, and
/// all before the instance.
#[test]
fn a_clause_s_reads_are_judged_before_its_instance() {
    let items = "fn probe(rows: &Array<Array<Slots<u8, 8>, 4>, 4>, i: u64, j: u64) -> r: u64 pure contract {\n  requires j < 4_u64;\n  ensures r <= rows^[i][j].len;\n} {\n  return 0_u64;\n}\n";
    with_sources_of(items, "probe", &mut one(), |kept, state, sources| {
        assert_eq!(held(state, sources), [Held::NotProved, Held::Proved]);
        let reads = reads(state, sources);
        let places = reads
            .iter()
            .map(|read| sources.own.records[*read].site.components().to_vec())
            .collect::<Vec<_>>();
        assert!(
            places[0] < places[1],
            "`[i]` is written before `[j]`: {places:?}"
        );
        let read = reads.iter().map(|read| match &sources.own_answers[*read] {
            OwnSlot::Judged(own_goal) => own_goal.answer.order,
            other => panic!("{other:?}"),
        });
        let clause = match &sources.answers[kept.function.obligations.len() - 1] {
            Slot::Exits(exits) => exits
                .iter()
                .filter_map(judged)
                .map(|answer| answer.order)
                .collect::<Vec<_>>(),
            other => panic!("{other:?}"),
        };
        let order = read.chain(clause).collect::<Vec<_>>();
        assert!(order.is_sorted() && order.len() == 3, "{order:?}");
    });
}

/// An answer taken away from a read's record is a defect of the audit.
#[test]
fn a_read_without_its_answer_is_a_defect() {
    let items = probe(
        "u64",
        &format!("  requires i < 4_u64;\n{WIDTH}"),
        "  if i < 2_u64 {\n    return 0_u64;\n  }\n  return 0_u64;\n",
    );
    let forms = forms_of(&items, &["probe"]);
    let form = kept(&forms, "probe");
    let mut state = form.state().expect("the state forms");
    let mut sources = form
        .sources(&mut state, &mut one())
        .expect("the sources form");
    let read = reads(&state, &sources)[0];
    let mut defects = |sources: &Sources| {
        audit(&mut state, &form.function, sources)
            .expect("the audit runs")
            .defects
    };
    assert_eq!(defects(&sources), Vec::<String>::new());
    sources.own_answers[read] = OwnSlot::Missing;
    let found = defects(&sources);
    assert!(
        found
            .iter()
            .any(|defect| defect.contains("is not answered")),
        "{found:?}"
    );
}
