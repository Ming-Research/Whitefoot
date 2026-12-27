//! [REL-3, REL-4, REL-6] the subscripts a postcondition reads: each owes its
//! bound at every reachable exit that selects the clause, before the clause's
//! instance there, and its record holds that exit's answer.

use super::super::super::derive::{Outcome, Shortcuts};
use super::super::audit::audit;
use super::super::contracts::{ClauseKind, ContractTable};
use super::super::derivation::One;
use super::super::obligations::{self, RecordKind};
use super::super::{Answer, ExitAnswer, Slot, Sources};
use super::{forms_of, kept, with_sources_of};
use crate::ir::IrTerminator;
use crate::semantic::RelationPlace;
use crate::semantic::obligations::ObligationSubject;
use crate::semantic::kernel::relation::{
    Formed, Read, Root, Shared, Step, Sum, Version, Written, compare,
};
use crate::semantic::kernel::state::recording::KeptForm;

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

/// The records of the subscripts the function's postconditions read, in
/// record order.
fn reads(kept: &KeptForm) -> Vec<usize> {
    kept.function
        .obligations
        .iter()
        .enumerate()
        .filter(|(_, record)| {
            obligations::kind(&kept.function, record) == RecordKind::RelationBounds(RelationPlace::Postcondition)
        })
        .map(|(index, _)| index)
        .collect()
}

/// What one read's record holds of its exit.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Held {
    Proved,
    NotProved,
    NotSelected,
    /// The exit is not reached, so nothing is owed there.
    Nothing,
}

fn judged(exit: &ExitAnswer) -> Option<&Answer> {
    match exit {
        ExitAnswer::Judged { answer, .. } => Some(answer),
        ExitAnswer::NotSelected { .. } => None,
    }
}

/// What each read's record holds, in record order: the exits' order in the
/// source, and at one exit the order the reads are written in.
fn held(kept: &KeptForm, sources: &Sources) -> Vec<Held> {
    reads(kept)
        .into_iter()
        .map(|read| match &sources.answers[read] {
            Slot::Exits(exits) => match exits.as_slice() {
                [] => Held::Nothing,
                [exit] => match judged(exit) {
                    Some(answer) if answer.outcome == Outcome::Proved => Held::Proved,
                    Some(_) => Held::NotProved,
                    None => Held::NotSelected,
                },
                more => panic!("a read's record belongs to one exit: {more:?}"),
            },
            other => panic!("record {read}: {other:?}, {:?}", sources.unanswered),
        })
        .collect()
}

/// The walk answers every record of `probe` in `items`, and its reads'
/// records hold `expected`.
fn assert_held(items: &str, expected: &[Held]) {
    with_sources_of(items, "probe", &mut one(), |kept, state, sources| {
        assert!(sources.unanswered.is_empty(), "{items}{:?}", sources.unanswered);
        assert_eq!(held(kept, sources), expected, "{items}");
        let defects = audit(state, &kept.function, sources).expect("the audit runs").defects;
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
    assert_held(&probe("u64", &bounded, "  return 0_u64;\n"), &[Held::Proved]);
    let short = format!("  requires i <= 4_u64;\n{WIDTH}");
    assert_held(&probe("u64", &short, "  return 0_u64;\n"), &[Held::NotProved]);
}

/// [REL-2, REL-4] the subscript of an element whose field a postcondition
/// reads owes its bound at the exit. The active checker refuses the clause
/// `r <= nodes^[i].count`, so the walk is given its contract in the place of
/// the one written, whose array is longer: the read has the steps
/// `a_postcondition_forms_a_read_of_an_element_s_field` finds the formation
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
        count.steps.extend([Step::Index(Shared::new(subscript.offset.clone())), Step::Field(1)]);
        let result = Read {
            root: Root::Result(0),
            steps: Vec::new(),
            version: Version::Exit,
            domain: count.domain,
        };
        contract.reads = vec![(count.clone(), "nodes^[i].count".to_owned())];
        contract.formed = Ok(Formed::Plain(compare(&Sum::term(result), Written::LessEqual, &Sum::term(count))));
        contracts.add(form.function.id, ClauseKind::Ensures, contract);

        let mut state = form.state().expect("the state forms");
        let context = super::super::Context {
            contracts: &contracts,
            ..form.context()
        };
        let sources = super::super::form(&mut state, &mut one(), &context).expect("the sources form");
        assert!(sources.unanswered.is_empty(), "{bound}: {:?}", sources.unanswered);
        assert_eq!(held(form, &sources), [expected], "{bound}");
        let defects = audit(&mut state, &form.function, &sources).expect("the audit runs").defects;
        assert_eq!(defects, Vec::<String>::new(), "{bound}");
    }
}

/// [REL-6] an exit that returns another variant than the route's owes the
/// reads nothing, which is their answer there.
#[test]
fn an_exit_the_route_does_not_select_answers_its_reads() {
    let body = "  if i < 4_u64 {\n    return Some<u64>(value: 0_u64);\n  }\n  let absent = None<u64>();\n  return absent;\n";
    assert_held(&probe("Option<u64>", ROUTED, body), &[Held::Proved, Held::NotSelected]);
}

/// An exit no path reaches owes its reads nothing. FN-1 refuses a source
/// that writes one, so the test ends the block before the second return with
/// a jump to the first.
#[test]
fn an_exit_no_path_reaches_owes_its_reads_nothing() {
    let items = probe("u64", WIDTH, "  if i < 4_u64 {\n    return 0_u64;\n  }\n  return 0_u64;\n");
    let forms = forms_of(&items, &["probe"]);
    let mut form = kept(&forms, "probe").clone();
    let first = form
        .form
        .blocks
        .iter_mut()
        .find_map(|block| match &block.terminator {
            IrTerminator::Match { targets, .. } => {
                let target = targets[0].block;
                block.terminator = IrTerminator::Jump { target, arguments: Vec::new(), drops: Vec::new() };
                Some(target)
            }
            _ => None,
        })
        .expect("the test of `i`");
    let mut state = form.state().expect("the state forms");
    let sources = form.sources(&mut state, &mut one()).expect("the sources form");
    // The match went, so nothing tests the condition its record names.
    let tested = |record: u32| form.function.obligations[record as usize].subject == ObligationSubject::Condition;
    assert!(sources.unanswered.iter().all(|(record, _)| tested(*record)), "{:?}", sources.unanswered);
    let held = held(&form, &sources);
    assert_eq!(held.iter().filter(|held| **held == Held::Nothing).count(), 1, "{first:?}: {held:?}");
    let defects = audit(&mut state, &form.function, &sources).expect("the audit runs").defects;
    assert_eq!(defects, Vec::<String>::new());
}

/// [ERR-3, REL-6] an unrouted clause is owed at the exit a propagated error
/// takes too, and that exit answers the record made for it.
#[test]
fn a_propagated_error_s_exit_answers_its_reads() {
    let items = |bound: &str| {
        format!(
            "fn step(x: u64) -> r: Result<u64, u8> pure {{\n  if x > 9_u64 {{\n    return Err<u64, u8>(error: 1_u8);\n  }}\n  return Ok<u64, u8>(value: x);\n}}\n\nfn probe(rows: &Slots<Slots<u8, 8>, 4>, i: u64) -> r: Result<u64, u8> writes(rows.next), writes(rows.len) contract {{\n  requires rows^.len < rows^.cap;\n{bound}  ensures rows^[i].len <= 8_u64;\n}} {{\n  let fresh = slots_new::<u8, 8>();\n  place_back(window: rows, value: move fresh);\n  let got = propagate step(x: i);\n  return Ok<u64, u8>(value: got);\n}}\n"
        )
    };
    assert_held(&items("  requires i < rows^.len;\n"), &[Held::Proved, Held::Proved]);
    assert_held(&items(""), &[Held::NotProved, Held::NotProved]);
}

/// [REL-4] the subscripts of one clause are judged in the order they are
/// read, the subscripted place's before the one that selects below it, and
/// all before the instance.
#[test]
fn a_clause_s_reads_are_judged_before_its_instance() {
    let items = "fn probe(rows: &Array<Array<Slots<u8, 8>, 4>, 4>, i: u64, j: u64) -> r: u64 pure contract {\n  requires j < 4_u64;\n  ensures r <= rows^[i][j].len;\n} {\n  return 0_u64;\n}\n";
    with_sources_of(items, "probe", &mut one(), |kept, _, sources| {
        assert_eq!(held(kept, sources), [Held::NotProved, Held::Proved]);
        let order = |slot: &Slot| match slot {
            Slot::Exits(exits) => exits.iter().filter_map(judged).map(|answer| answer.order).collect::<Vec<_>>(),
            other => panic!("{other:?}"),
        };
        let reads = reads(kept);
        let places = reads.iter().map(|read| kept.function.obligations[*read].site.components().to_vec()).collect::<Vec<_>>();
        assert!(places[0] < places[1], "`[i]` is written before `[j]`: {places:?}");
        let judged = reads.iter().chain([&(kept.function.obligations.len() - 1)]).flat_map(|record| order(&sources.answers[*record])).collect::<Vec<_>>();
        assert!(judged.is_sorted() && judged.len() == 3, "{judged:?}");
    });
}

/// A read with no answer is never passed over: a subscript the clause's
/// relation does not hold leaves its record unanswered, an answer taken away
/// is a defect of the audit, and a goal with no record at its exit is one.
#[test]
fn a_read_without_its_answer_or_its_record_is_a_defect() {
    let items = probe("u64", &format!("  requires i < 4_u64;\n{WIDTH}"), "  if i < 2_u64 {\n    return 0_u64;\n  }\n  return 0_u64;\n");
    let forms = forms_of(&items, &["probe"]);
    let form = kept(&forms, "probe");
    let read = reads(form)[0];
    let defects = |function: &crate::semantic::model::CheckedFunction, contracts: &ContractTable, change: &dyn Fn(&mut Sources)| {
        let mut state = form.state().expect("the state forms");
        let context = super::super::Context {
            function,
            contracts,
            ..form.context()
        };
        let mut sources = super::super::form(&mut state, &mut one(), &context).expect("the sources form");
        change(&mut sources);
        let unanswered = sources.unanswered.iter().map(|(record, _)| *record as usize).collect::<Vec<_>>();
        (unanswered, audit(&mut state, function, &sources).expect("the audit runs").defects)
    };
    let complete = defects(&form.function, &form.contracts, &|_| {});
    assert_eq!(complete, (Vec::new(), Vec::new()), "the unchanged sources");

    let (_, found) = defects(&form.function, &form.contracts, &|sources| sources.answers[read] = Slot::Exits(Vec::new()));
    assert!(found.iter().any(|defect| defect.contains("is not answered")), "an exit's answer taken away: {found:?}");

    let mut unread = ContractTable::default();
    for contract in form.contracts.requirements(form.function.id) {
        unread.add(form.function.id, ClauseKind::Requires, contract.clone());
    }
    for contract in form.contracts.postconditions(form.function.id) {
        let mut contract = contract.clone();
        contract.subscripts.clear();
        unread.add(form.function.id, ClauseKind::Ensures, contract);
    }
    let (unanswered, found) = defects(&form.function, &unread, &|_| {});
    assert_eq!(unanswered, reads(form), "no subscript answers the records");
    assert_eq!(found.iter().filter(|defect| defect.contains("is not answered")).count(), 2, "{found:?}");

    let mut unrecorded = form.function.clone();
    unrecorded.obligations[read].exit = None;
    let (_, found) = defects(&unrecorded, &form.contracts, &|_| {});
    assert!(found.iter().any(|defect| defect.contains("has no record of the shared list")), "a goal with no record: {found:?}");
}
