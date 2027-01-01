//! [DIAG-2, INV-2] which obligation a carried invariant's goal is: its node,
//! its position, its path and its invariant's ordinal, and for one owed at
//! the function's exits which exit an answer is for.

use super::super::{Scripted, forms_of, kept, with_sources_of};
use super::{LEAVES, NEED, at_most_claim, call_of, records_of};
use crate::NodePath;
use crate::semantic::kernel::derive::{Outcome, Shortcuts};
use crate::semantic::kernel::sources::audit::audit;
use crate::semantic::kernel::sources::derivation::One;
use crate::semantic::kernel::sources::obligations::{
    ObligationKey, OwnKind, RecordKind, path_text,
};
use crate::semantic::kernel::sources::own::OwnSlot;
use crate::semantic::kernel::sources::{CarriedAt, Goal, OwnGoal, Sources};
use crate::semantic::kernel::state::values::Step;
use crate::semantic::model::{CheckedExpression, CheckedStatement};

/// A struct of two `Leaf`s and one whose type declares two invariants, each
/// handed to a call.
const PARTS: &str = "struct Twin {\n  left: Leaf;\n  right: Leaf;\n}\n\nstruct Capped {\n  a: u64;\n  b: u64;\n  invariant low(c): c.a <= 3_u64;\n  invariant high(c): c.b <= 5_u64;\n}\n\nstruct Case {\n  capped: Capped;\n}\n\nfn need(twin: Twin, other: Twin, case: Case) -> r: unit pure {\n  return unit;\n}\n\nfn caller(twin: Twin, other: Twin, case: Case) -> r: unit pure {\n  need(twin: twin, other: other, case: case);\n  return unit;\n}\n";

/// A function that writes a part of a reference and leaves by two returns,
/// with a result whose part carries the same invariant.
const TWO_EXITS: &str = "struct Held {\n  leaf: Leaf;\n}\n\nfn swap_out(cell: &Held, early: Bool) -> old: Held writes(cell) {\n  let old = cell^;\n  if early {\n    return old;\n  }\n  set cell^.leaf.v = 0_u64;\n  return old;\n}\n";

/// A formation of a struct that declares an invariant over a part whose type
/// declares one.
const BUILD: &str = "fn build(leaf: Leaf) -> made: Mid pure {\n  let made = Mid(pad: 1_u64, leaf: leaf);\n  return made;\n}\n";

/// An atomic statement whose second target's state alone declares
/// invariants, beside a cancellation state, its block left by a return and at its end.
const SETTLE: &str = "fn settle(stop: SharedRead<std::time::CancelState>, capped: Shared<Capped>, early: Bool) -> r: u64 pure waits {\n  atomic s = &stop, c = &capped {\n    set c^.a = 0_u64;\n    let left = bor(early, s^.fired);\n    if left {\n      return 0_u64;\n    }\n    set c^.b = 1_u64;\n  }\n  return 0_u64;\n}\n";

/// A function that breaks a part's invariant, leaves by a propagation and,
/// once it has mended the part, by a return.
const MEND_PART: &str = "struct Held {\n  leaf: Leaf;\n}\n\nfn mend(cell: &Held, outcome: Result<u8, unit>) -> result: Result<u8, unit> writes(cell.leaf.v) {\n  set cell^.leaf.v = 99_u64;\n  let inner = propagate outcome;\n  set cell^.leaf.v = 0_u64;\n  return Ok<u8, unit>(value: inner);\n}\n";

fn carried_records(sources: &Sources) -> Vec<&CarriedAt> {
    sources
        .own_goals()
        .filter_map(|goal| goal.carried.as_ref())
        .collect()
}

/// The identities of the goals that are open.
fn open(sources: &Sources) -> Vec<&CarriedAt> {
    sources
        .own_goals()
        .filter(|goal| goal.answer.outcome != Outcome::Proved)
        .filter_map(|goal| goal.carried.as_ref())
        .collect()
}

/// [DIAG-2] one call that hands on two values of one type, each with two parts
/// of one type, and a value with two invariants on one path owes six
/// obligations: the parameter, the path and the invariant's ordinal tell them
/// apart, and all are the call's.
#[test]
fn a_calls_carried_obligations_differ_by_parameter_path_and_ordinal() {
    let items = format!("{LEAVES}{PARTS}");
    with_sources_of(
        &items,
        "caller",
        &mut Scripted::all(Outcome::Proved),
        |kept, _, sources| {
            let node = path_text(&kept.form.analysis.nodes[call_of(kept, "need").2.site.index()]);
            let found = carried_records(sources)
                .into_iter()
                .map(|carried| {
                    assert_eq!(
                        (&carried.key.node, &carried.exit),
                        (&node, &None),
                        "the call's obligation"
                    );
                    (carried.key.role.clone(), carried.key.n)
                })
                .collect::<Vec<_>>();
            let role =
                |parameter: u32, path: &str| format!("carried-requires:need:{parameter}:{path}");
            assert_eq!(
                found,
                vec![
                    (role(0, "f0"), 0),
                    (role(0, "f1"), 0),
                    (role(1, "f0"), 0),
                    (role(1, "f1"), 0),
                    (role(2, "f0"), 0),
                    (role(2, "f0"), 1),
                ]
            );
        },
    );
}

/// [DIAG-2, REL-6] where only the right part's invariant is not derived, the
/// open obligation is the right path's.
#[test]
fn an_open_carried_obligation_names_the_part_that_breaks_it() {
    let items = format!("{LEAVES}{PARTS}");
    let forms = forms_of(&items, &["caller"]);
    let form = kept(&forms, "caller");
    let mut state = form.state().expect("the state forms");
    let argument = call_of(form, "need").2.arguments[0].value;
    let twin = state.class(argument).expect("a class");
    let right = state
        .sub(twin, vec![Step::Field(1), Step::Field(0)])
        .expect("its right part");
    let broken = at_most_claim(right, 9);
    let mut derivation = Scripted {
        outcome: Box::new(move |goal: &Goal| {
            if goal.claim == broken {
                Outcome::Open {
                    undecided: Vec::new(),
                }
            } else {
                Outcome::Proved
            }
        }),
        ..Scripted::all(Outcome::Proved)
    };
    let sources = form
        .sources(&mut state, &mut derivation)
        .expect("the sources form");
    let open = open(&sources);
    assert_eq!(open.len(), 1, "{open:?}");
    assert_eq!(open[0].key.role, "carried-requires:need:0:f1");
}

/// [INV-2, REL-3] a `Segments` handed on whole owes its element's invariant
/// at every segment and offset, one obligation at the element's path: the
/// derivation proves it of the parameter as it was received, and where it is
/// not derived the open obligation names that path.
#[test]
fn a_segments_handed_on_whole_owes_its_elements_invariant() {
    let items = format!(
        "{LEAVES}fn take(parts: &Box<Segments<Leaf>>) -> r: unit pure {{\n  return unit;\n}}\n\nfn hand_on(parts: Box<Segments<Leaf>>) -> r: unit pure {{\n  take(parts: &parts);\n  return unit;\n}}\n"
    );
    let role = "carried-requires:take:0:f0/i/i";
    let roles = |found: Vec<&CarriedAt>| {
        found
            .iter()
            .map(|carried| carried.key.role.clone())
            .collect::<Vec<_>>()
    };
    with_sources_of(
        &items,
        "hand_on",
        &mut One::new(Shortcuts::On),
        |_, _, sources| {
            assert_eq!(sources.unformed, [], "every obligation has a goal");
            assert_eq!(roles(carried_records(sources)), [role]);
            assert_eq!(roles(open(sources)), Vec::<String>::new());
        },
    );
    let mut undecided = Scripted::all(Outcome::Open {
        undecided: Vec::new(),
    });
    with_sources_of(&items, "hand_on", &mut undecided, |_, _, sources| {
        assert_eq!(roles(open(sources)), [role]);
    });
}

/// [INV-2, STATE-3, DER-1] a `Segments` one of whose elements was written
/// still owes its element's invariant at every segment and offset when it is
/// handed on whole: it is derived where the written element holds it and not
/// where the write broke it.
#[test]
fn a_segments_with_a_written_element_owes_its_elements_invariant() {
    for (value, broken) in [("0_u64", false), ("99_u64", true)] {
        let items = format!(
            "{LEAVES}fn take(parts: &Box<Segments<Leaf>>) -> r: unit pure {{\n  return unit;\n}}\n\nfn hand_on(parts: Box<Segments<Leaf>>) -> r: unit pure {{\n  if 1_u64 < parts.inner.len {{\n    if 1_u64 < parts.inner[1_u64].len {{\n      set parts.inner[1_u64][1_u64].v = {value};\n    }}\n  }}\n  take(parts: &parts);\n  return unit;\n}}\n"
        );
        with_sources_of(
            &items,
            "hand_on",
            &mut One::new(Shortcuts::On),
            |_, _, sources| {
                assert_eq!(sources.unformed, [], "{value}: every obligation has a goal");
                let found = open(sources)
                    .iter()
                    .map(|carried| carried.key.role.clone())
                    .collect::<Vec<_>>();
                let expected = if broken {
                    vec!["carried-requires:take:0:f0/i/i".to_owned()]
                } else {
                    Vec::new()
                };
                assert_eq!(found, expected, "{value}");
            },
        );
    }
}

/// [DIAG-2, REL-3] what a function owes at its exits is owed for its result
/// and for a referent it writes, known by each one's node in the signature;
/// each return answers both under the same two keys, so an answer names the
/// return it is for.
#[test]
fn an_exits_carried_obligation_has_one_key_and_an_answer_for_each_return() {
    let items = format!("{LEAVES}{TWO_EXITS}");
    let forms = forms_of(&items, &["swap_out"]);
    let form = kept(&forms, "swap_out");
    let mut state = form.state().expect("the state forms");
    let mut asked = 0;
    let mut derivation = Scripted {
        outcome: Box::new(move |_: &Goal| {
            asked += 1;
            // The second return's two goals are the last two.
            if asked > 2 {
                Outcome::Open {
                    undecided: Vec::new(),
                }
            } else {
                Outcome::Proved
            }
        }),
        ..Scripted::all(Outcome::Proved)
    };
    let sources = form
        .sources(&mut state, &mut derivation)
        .expect("the sources form");
    let found = carried_records(&sources);
    assert_eq!(found.len(), 4, "{found:?}");
    let keys = |answers: &[&CarriedAt]| {
        answers
            .iter()
            .map(|carried| {
                (
                    carried.key.node.clone(),
                    carried.key.role.clone(),
                    carried.key.n,
                )
            })
            .collect::<Vec<_>>()
    };
    let expected = vec![
        (
            path_text(&form.function.result_nodes[0]),
            "carried-ensures:result:0:f0".to_owned(),
            0,
        ),
        (
            path_text(&form.function.parameters[0].node_path),
            "carried-ensures:parameter:0:f0".to_owned(),
            0,
        ),
    ];
    assert_eq!(keys(&found[..2]), expected, "the first return's");
    assert_eq!(keys(&found[2..]), expected, "the second's");
    let exits = found
        .iter()
        .map(|carried| carried.exit.clone().expect("an exit"))
        .collect::<Vec<NodePath>>();
    assert!(
        exits[0] == exits[1] && exits[2] == exits[3] && exits[0] != exits[2],
        "{exits:?}"
    );
    let open = open(&sources);
    assert!(
        open.len() == 2
            && open
                .iter()
                .all(|carried| carried.exit.as_ref() == Some(&exits[2])),
        "the open goals name the second return: {open:?}"
    );
}

/// [DIAG-2, ERR-3] a propagation leaves the function as a return does: the
/// part's invariant, which no record owes, has one key at both exits, and the
/// goal that is open names the propagation.
#[test]
fn an_exits_carried_obligation_names_the_propagation_it_is_open_at() {
    let items = format!("{LEAVES}{MEND_PART}");
    with_sources_of(
        &items,
        "mend",
        &mut One::new(Shortcuts::On),
        |kept, _, sources| {
            let body = kept.function.body.as_ref().expect("a body");
            let leaves = |wanted: fn(&CheckedStatement) -> bool| {
                body.iter()
                    .find(|statement| wanted(statement))
                    .expect("the statement")
                    .statement_path()
            };
            let propagation =
                leaves(|statement| matches!(statement, CheckedStatement::PropagateLet { .. }));
            let returned = leaves(|statement| matches!(statement, CheckedStatement::Return { .. }));
            let found = carried_records(sources);
            let node = path_text(&kept.function.parameters[0].node_path);
            for carried in &found {
                let key = &carried.key;
                assert_eq!(
                    (&key.node, key.role.as_str(), key.n),
                    (&node, "carried-ensures:parameter:0:f0", 0)
                );
            }
            let mut exits = found
                .iter()
                .map(|carried| carried.exit.as_ref().map(path_text))
                .collect::<Vec<_>>();
            exits.sort();
            let mut expected = vec![Some(path_text(propagation)), Some(path_text(returned))];
            expected.sort();
            assert_eq!(exits, expected, "one answer for each exit");
            let open = open(sources)
                .iter()
                .map(|carried| carried.exit.as_ref())
                .collect::<Vec<_>>();
            assert_eq!(
                open,
                [Some(propagation)],
                "the part is broken at the propagation alone"
            );
        },
    );
}

/// [DIAG-2, REL-3] a formation's obligations are the forming construct's: the
/// record of the struct's own invariant has the empty path, and the goals are
/// that one, which answers the record, and its part's, which has no record.
#[test]
fn a_formations_carried_obligations_are_the_constructs() {
    let items = format!("{LEAVES}{BUILD}");
    with_sources_of(
        &items,
        "build",
        &mut Scripted::all(Outcome::Proved),
        |kept, _, sources| {
            let construct = kept
                .function
                .body
                .iter()
                .flatten()
                .find_map(|statement| match statement {
                    CheckedStatement::Let {
                        value: CheckedExpression::ConstructStruct { carrier, .. },
                        ..
                    } => Some(carrier),
                    _ => None,
                })
                .expect("a formation");
            let spelled = |key: &ObligationKey| (key.node.clone(), key.role.clone(), key.n);
            let recorded = records_of(kept, RecordKind::Construction)
                .into_iter()
                .map(|record| spelled(&sources.keys[record as usize]))
                .collect::<Vec<_>>();
            let node = path_text(construct);
            assert_eq!(
                recorded,
                [(node.clone(), "carried-formation:-".to_owned(), 0)]
            );
            let keys = carried_records(sources)
                .into_iter()
                .filter(|carried| carried.exit.is_none())
                .map(|carried| spelled(&carried.key))
                .collect::<Vec<_>>();
            assert_eq!(
                keys,
                [
                    (node.clone(), "carried-formation:-".to_owned(), 0),
                    (node, "carried-formation:f1".to_owned(), 0)
                ]
            );
        },
    );
}

/// [DIAG-2, SHARE-2] what an atomic statement owes at each edge that leaves
/// its block is the statement's: each invariant of its second target's state
/// has one key on the records of both edges.
#[test]
fn an_atomic_statements_carried_obligation_has_one_key_at_every_leaving_edge() {
    let items = format!("{LEAVES}{PARTS}\n{SETTLE}");
    with_sources_of(
        &items,
        "settle",
        &mut Scripted::all(Outcome::Proved),
        |kept, _, sources| {
            let statement = kept
                .function
                .body
                .iter()
                .flatten()
                .find(|statement| matches!(statement, CheckedStatement::Atomic { .. }))
                .expect("an atomic statement")
                .statement_path();
            let records = records_of(kept, RecordKind::AtomicExit);
            let sites = records
                .iter()
                .map(|record| &kept.function.obligations[*record as usize].site)
                .collect::<Vec<_>>();
            assert!(
                sites.len() == 4
                    && sites[0] == sites[1]
                    && sites[1] != statement
                    && sites[2..] == [statement, statement],
                "two invariants at the return, then at the block's end: {sites:?}"
            );
            let keys = records
                .iter()
                .map(|record| &sources.keys[*record as usize])
                .map(|key| (key.node.clone(), key.role.clone(), key.n))
                .collect::<Vec<_>>();
            let key = |n: u32| (path_text(statement), "carried-atomic:1:-".to_owned(), n);
            assert_eq!(keys, [key(0), key(1), key(0), key(1)]);
        },
    );
}

/// [DIAG-2] the obligations of an atomic statement keep a derivation for each
/// leaving edge, told apart by the statement that leaves there. The control
/// drops one edge's answer, and the audit misses it.
#[test]
fn each_leaving_edge_of_an_atomic_statement_has_its_own_answer() {
    let forms = forms_of(&format!("{LEAVES}{PARTS}\n{SETTLE}"), &["settle"]);
    let form = kept(&forms, "settle");
    let mut state = form.state().expect("the state forms");
    let mut sources = form
        .sources(&mut state, &mut Scripted::all(Outcome::Proved))
        .expect("the sources form");
    let sites = records_of(form, RecordKind::AtomicExit)
        .into_iter()
        .map(|record| Some(form.function.obligations[record as usize].site.clone()))
        .collect::<Vec<_>>();
    // The walk judges the edges in the order it reaches their blocks.
    let sorted = |mut edges: Vec<Option<NodePath>>| {
        edges.sort_by(|left, right| {
            left.as_ref()
                .map(NodePath::components)
                .cmp(&right.as_ref().map(NodePath::components))
        });
        edges
    };
    let exits = carried_records(&sources)
        .into_iter()
        .map(|carried| carried.exit.clone())
        .collect();
    assert_eq!(
        sorted(exits),
        sorted(sites.clone()),
        "two invariants at each of two edges"
    );
    assert_ne!(sites[0], sites[2], "two edges");
    let mut defects = |sources: &Sources| {
        audit(&mut state, &form.function, sources)
            .expect("the audit runs")
            .defects
    };
    assert_eq!(defects(&sources), Vec::<String>::new());
    sources.own_answers[0] = OwnSlot::Missing;
    let found = defects(&sources);
    assert!(
        found
            .iter()
            .any(|defect| defect.contains("no goal of its identity")),
        "{found:?}"
    );
}

/// The answers to the checker's own records, to change.
fn own_goals_mut(sources: &mut Sources) -> impl Iterator<Item = &mut OwnGoal> {
    sources
        .own_answers
        .iter_mut()
        .filter_map(|slot| match slot {
            OwnSlot::Judged(own_goal) => Some(own_goal.as_mut()),
            _ => None,
        })
}

/// [DIAG-2, REL-6] a read a postcondition forms is owed at each return that
/// selects the clause: one read of one clause, with a record for each
/// return.
#[test]
fn a_postconditions_read_has_a_record_for_each_return() {
    let items = "fn width(rows: &Array<Slots<u8, 8>, 4>, i: u64) -> r: u64 reads(rows) contract {\n  requires i < 4_u64;\n  ensures r <= rows^[i].len;\n} {\n  if rows^[i].len > 0_u64 {\n    return 1_u64;\n  }\n  return 0_u64;\n}\n";
    let forms = forms_of(items, &["width"]);
    let form = kept(&forms, "width");
    let mut state = form.state().expect("the state forms");
    let sources = form
        .sources(&mut state, &mut Scripted::all(Outcome::Proved))
        .expect("the sources form");
    let owed = sources
        .own
        .records
        .iter()
        .filter(|record| record.kind == OwnKind::PostconditionReads)
        .map(|record| {
            (
                &record.key.clause,
                record.key.read,
                &record.site,
                record.key.point,
            )
        })
        .collect::<Vec<_>>();
    let [(clause, read, site, one), (again, second, same, other)] = owed.as_slice() else {
        panic!("the clause's subscript at each return: {owed:?}");
    };
    assert_eq!(
        (clause, read, site),
        (again, second, same),
        "one read of one clause"
    );
    assert_ne!(one, other, "two returns");
    let defects = audit(&mut state, &form.function, &sources)
        .expect("the audit runs")
        .defects;
    assert_eq!(defects, Vec::<String>::new());
}

/// [DIAG-2] a record and a goal no record owes are spelled alike: the record
/// of a struct's own invariant has the empty path.
#[test]
fn a_carried_records_key_is_spelled_as_a_goals() {
    let items = format!("{LEAVES}{NEED}");
    with_sources_of(
        &items,
        "caller",
        &mut Scripted::all(Outcome::Proved),
        |kept, _, sources| {
            let records = records_of(kept, RecordKind::CarriedRequirement);
            let [record] = records.as_slice() else {
                panic!("leaf's own invariant: {records:?}");
            };
            let key = &sources.keys[*record as usize];
            assert_eq!((key.role.as_str(), key.n), ("carried-requires:need:1:-", 0));
            assert!(
                carried_records(sources)
                    .iter()
                    .all(|carried| carried.key.node == key.node),
                "one call, one node"
            );
        },
    );
}

/// The audit reports a key two obligations share, whichever of them are
/// records and even where the two records are equal.
#[test]
fn the_audit_reports_a_key_two_obligations_share() {
    let items = format!(
        "{LEAVES}enum Sides {{\n  Left(leaf: Leaf);\n  Right(leaf: Leaf);\n}}\n\n{PARTS}\nfn both(sides: Sides, twin: Twin) -> r: unit pure {{\n  return unit;\n}}\n\nfn giver(sides: Sides, twin: Twin) -> r: unit pure {{\n  both(sides: sides, twin: twin);\n  return unit;\n}}\n"
    );
    let forms = forms_of(&items, &["giver"]);
    let form = kept(&forms, "giver");
    let found = |change: &dyn Fn(&mut Sources),
                 function: &crate::semantic::model::CheckedFunction| {
        let mut state = form.state().expect("the state forms");
        let mut sources = form
            .sources(&mut state, &mut Scripted::all(Outcome::Proved))
            .expect("the sources form");
        change(&mut sources);
        audit(&mut state, function, &sources)
            .expect("the audit runs")
            .defects
    };
    assert_eq!(
        found(&|_| {}, &form.function),
        Vec::<String>::new(),
        "the unchanged sources"
    );
    let records = records_of(form, RecordKind::CarriedRequirement);
    let (first, second) = (records[0] as usize, records[1] as usize);
    let shared = |defects: Vec<String>| defects.iter().any(|defect| defect.contains("share"));
    let same = |sources: &mut Sources| sources.keys[second] = sources.keys[first].clone();
    assert!(shared(found(&same, &form.function)), "two records");
    let mut equal = form.function.clone();
    equal.obligations[second] = equal.obligations[first].clone();
    assert!(shared(found(&same, &equal)), "two equal records");
    let key = |sources: &Sources, index: usize| -> ObligationKey {
        carried_records(sources)[index].key.clone()
    };
    let first_key_twice = |sources: &mut Sources| {
        let first = key(sources, 0);
        let goal = own_goals_mut(sources)
            .filter_map(|goal| goal.carried.as_mut())
            .nth(1);
        goal.expect("a second goal").key = first;
    };
    assert!(shared(found(&first_key_twice, &form.function)), "two goals");
    let mixed = |sources: &mut Sources| {
        let record = sources.keys[first].clone();
        let goal = own_goals_mut(sources)
            .filter_map(|goal| goal.carried.as_mut())
            .last();
        goal.expect("a goal").key = record;
    };
    assert!(
        shared(found(&mixed, &form.function)),
        "a record's own goal and another"
    );
}
