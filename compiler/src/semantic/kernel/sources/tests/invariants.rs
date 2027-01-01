//! [INV-2, REL-3, STATE-5, PRF-1, CALL-6, REL-6] the invariants' sources
//! under scripted derivations: the carried set and its lifting, the carried
//! set as the contract a boundary and a formation owe, range clauses at
//! calls, a loop's header batches, a local invariant, and what an unproved
//! invariant's payload carries. Every outcome is a double's, so these tests
//! check what is posed, published and carried, never a verdict.

use super::{
    Scripted, atom, entry_of, forms_of, holds, holds_somehow, instructions, kept, next, proved,
    return_point, root, storage_root, with_sources_of,
};
use crate::diagnostic_repairs::sources as words;
use crate::ir::{
    IrAnalysisCall, IrAnalysisInstruction, IrBlockId, IrConstant, IrFunction, IrInstruction,
    IrIntegerOperation, IrOperation, IrPlaceId, IrProof, IrRootId, IrRootKey, IrTerminator,
    IrValueId,
};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::kernel::certificate;
use crate::semantic::kernel::derive::Outcome;
use crate::semantic::kernel::derive::instances::Ceiling;
use crate::semantic::kernel::invariant::identity::Position;
use crate::semantic::kernel::invariant::limit::carried;
use crate::semantic::kernel::invariant::{Subject, lift};
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::relation::{
    DomainSide, Formed, Linear, Read, Relation, Root, Shared, Step as ReadStep, Version, Written,
};
use crate::semantic::kernel::sources::audit::audit;
use crate::semantic::kernel::sources::derivation::{Derivation, Judged, type_interval};
use crate::semantic::kernel::sources::obligations::{self, OwnKind, RecordKind};
use crate::semantic::kernel::sources::payloads::{Disposition, Place, TypeSite};
use crate::semantic::kernel::sources::{Answer, Claim, ExitAnswer, Goal, OwnGoal, Slot, Sources};
use crate::semantic::kernel::state::facts::{ClauseName, ClauseRoot, Fact, relation_keys};
use crate::semantic::kernel::state::recording::KeptForm;
use crate::semantic::kernel::state::values::{Step, ValueId};
use crate::semantic::kernel::state::{Point, State, StateFailure};
use crate::semantic::model::{CheckedStatement, CheckedType};

mod adversarial;
mod corners;
mod enumeration;
mod identity;
mod limit;
mod positions;

/// `Leaf` declares an invariant, `Mid` one of its own over a `Leaf` part,
/// and `Top` none, over a `Mid` and a `Leaf`.
const LEAVES: &str = "struct Leaf {\n  v: u64;\n  invariant small(leaf): leaf.v <= 9_u64;\n}\n\nstruct Mid {\n  pad: u64;\n  leaf: Leaf;\n  invariant padded(mid): mid.pad <= 4_u64;\n}\n\nstruct Top {\n  mid: Mid;\n  leaf: Leaf;\n}\n\n";

/// A part of each kind below `Wide`, each over a `Leaf`: a `Box`'s content,
/// a payload, an array's elements, two subscripts deep and three, and a type
/// whose part is itself.
const WIDE: &str = "enum Maybe {\n  Nothing();\n  Just(leaf: Leaf);\n}\n\nstruct Node {\n  v: u64;\n  next: Option<Box<Node>>;\n  invariant capped(node): node.v <= 7_u64;\n}\n\nstruct Wide {\n  boxed: Box<Leaf>;\n  maybe: Maybe;\n  row: Array<Leaf, 4>;\n  grid: Array<Array<Leaf, 2>, 2>;\n  cube: Array<Array<Array<Leaf, 2>, 2>, 2>;\n  node: Node;\n}\n\nfn hold(wide: &Wide) -> r: unit pure {\n  return unit;\n}\n";

/// A range invariant, one bound variable of its own, below one subscript
/// and below two.
const RUNS: &str = "struct Strip {\n  cells: Array<u64, 4>;\n  invariant(run): forall low(k in 0_u64..run^.cells.len): run^.cells[k] <= 9_u64;\n}\n\nstruct Runs {\n  one: Array<Strip, 2>;\n  two: Array<Array<Strip, 2>, 2>;\n}\n\nfn hold(runs: &Runs) -> r: unit pure {\n  return unit;\n}\n";

const TAKE: &str = "fn take(top: Top, leaf: &Leaf, n: u64) -> r: u64 reads(leaf) contract {\n  requires n <= 2_u64;\n} {\n  let got = leaf^.v;\n  return got;\n}\n";

const NEED: &str = "fn need(top: &Top, leaf: &Leaf) -> r: u64 reads(top), reads(leaf) {\n  let a = top^.mid.pad;\n  let b = leaf^.v;\n  let s = a + b;\n  return s;\n}\n\nfn caller(top: Top, leaf: Leaf) -> r: u64 pure {\n  let got = need(top: &top, leaf: &leaf);\n  return got;\n}\n";

const FRESH: &str = "fn fresh(seed: u64) -> made: Leaf pure contract {\n  requires seed <= 9_u64;\n} {\n  let made = Leaf(v: seed);\n  return made;\n}\n\nfn user(seed: u64) -> r: u64 pure contract {\n  requires seed <= 9_u64;\n} {\n  let got = fresh(seed: seed);\n  return got.v;\n}\n";

/// `place_back` and `take_back` are prelude functions, whose definitions
/// the build supplies [SCOPE-3].
const CYCLE: &str = "fn cycle(row: &Slots<Leaf, 4>, x: Leaf) -> r: u64 writes(row) contract {\n  requires row^.len < 4_u64;\n} {\n  place_back(window: row, value: x);\n  let t = take_back(window: row);\n  return t.v;\n}\n";

const SAME: &str = "fn same<T: drop>(item: T) -> result: T pure {\n  return move item;\n}\n\nfn user(seed: u64) -> r: u64 pure contract {\n  requires seed <= 9_u64;\n} {\n  let leaf = Leaf(v: seed);\n  let back = same::<Leaf>(item: leaf);\n  return back.v;\n}\n";

/// `keep_items` writes `keep^.marker`, so its range postcondition reads
/// `keep^` at two versions.
const FRAMES: &str = "struct Frame {\n  marker: u64;\n  items: Array<u64, 2>;\n}\n\nfn keep_items(keep: &Frame, other: &Frame) -> result: unit writes(keep.marker), writes(other.items) contract {\n  ensures forall kept(k in 0_u64..2_u64): keep^.items[k] unchanged;\n} {\n  set keep^.marker = 1_u64;\n  set other^.items[0_u64] = 9_u64;\n  return unit;\n}\n\nfn caller() -> result: unit pure {\n  let zeros = array_filled::<u64, 2>(value: 0_u64);\n  let first = Frame(marker: 0_u64, items: zeros);\n  let second = Frame(marker: 0_u64, items: zeros);\n  keep_items(keep: &first, other: &second);\n  return unit;\n}\n";

const CELLS: &str = "fn need(cells: &Array<u64, 4>) -> r: u64 reads(cells) contract {\n  requires forall valid(j in 0_u64..4_u64): cells^[j] < 4_u64;\n} {\n  let got = cells^[0_u64];\n  return got;\n}\n\nfn ask(cells: &Array<u64, 4>) -> r: u64 reads(cells) contract {\n  requires forall valid(j in 0_u64..4_u64): cells^[j] < 4_u64;\n} {\n  let got = need(cells: cells);\n  return got;\n}\n";

const LOCAL: &str = "fn local(a: u64) -> r: u64 pure contract {\n  requires a <= 3_u64;\n} {\n  let t = a + 1_u64;\n  invariant bounded: t <= 4_u64;\n  return t;\n}\n";

/// A local invariant with a written certificate [PRF-1].
const PROBE: &str = "fn probe(targets: &Array<u64, 4>, table: &Array<u64, 4>, i: u64) -> result: unit reads(targets), reads(table) contract {\n  requires i < 4_u64;\n  requires forall valid(j in 0_u64..4_u64): targets^[j] < 4_u64;\n} {\n  let t = targets^[i];\n  invariant bounded: t < 4_u64 {\n    use valid(i);\n  }\n  let v = table^[t];\n  return unit;\n}\n";

/// Two header invariants whose instances at each input are not facts there
/// before the batch is judged.
const COUNT: &str = "fn count(lo: u64, hi: u64, a: u64, b: u64) -> total: u64 pure contract {\n  requires lo <= hi;\n  requires a < lo;\n  requires b < lo;\n} {\n  let x = a;\n  let y = b;\n  for (\n    i in lo..hi,\n    invariant first: x <= i,\n    invariant second: y <= i\n  ) {\n    set x = i;\n    set y = lo;\n  }\n  return x;\n}\n";

/// A struct's invariant owed where an atomic block ends [SHARE-2].
const RESET: &str = "struct Tally {\n  n: u64;\n  invariant few(tally): tally.n <= 9_u64;\n}\n\nfn reset(tally: Shared<Tally>) -> result: u64 pure waits {\n  atomic c = &tally {\n    set c^.n = 0_u64;\n  }\n  return 0_u64;\n}\n";

/// A shared object's state that declares no invariant of its own and
/// carries `Leaf`'s through a part [SHARE-2, INV-2].
const SHELF: &str = "struct Shelf {\n  leaf: Leaf;\n}\n\nfn wipe(shelf: Shared<Shelf>) -> result: u64 pure waits {\n  atomic c = &shelf {\n    set c^.leaf.v = 0_u64;\n  }\n  return 0_u64;\n}\n";

/// A range header invariant written before an affine one: only the affine one has a shared record.
const BUILT: &str = "fn fill(cells: &Array<u64, 4>) -> r: unit writes(cells) {\n  for (\n    i in 0_u64..4_u64,\n    invariant forall built(q in 0_u64..i): cells^[q] == q,\n    invariant capped: i <= 4_u64\n  ) {\n    set cells^[i] = i;\n  }\n  return unit;\n}\n";

/// An ordinary loop with three next-header inputs, in source order: a
/// `continue` in a then-arm, which sets `n` to 1, one in an else-arm, which
/// sets it to 2, and the end of the body. Whichever arm the walk reaches
/// first, it reaches one pair of them out of source order.
const SPIN: &str = "fn spin(limit: u64) -> r: u64 pure {\n  let n = 0_u64;\n  loop @l (\n    invariant capped: n <= 9_u64\n  ) {\n    if limit < 3_u64 {\n      set n = 1_u64;\n      continue @l;\n    }\n    if limit < 5_u64 {\n      set n = 4_u64;\n    } else {\n      set n = 2_u64;\n      continue @l;\n    }\n    if n < 7_u64 {\n      set n = 3_u64;\n    } else {\n      break @l;\n    }\n  }\n  return n;\n}\n";

/// The nominal type the program declares as `name`.
fn nominal(kept: &KeptForm, name: &str) -> CheckedType {
    kept.nominals
        .iter()
        .find(|nominal| nominal.name == name)
        .map(|nominal| CheckedType::Nominal(nominal.id))
        .unwrap_or_else(|| panic!("{name} is declared"))
}

/// `value <= bound`, as a fact.
fn at_most(value: ValueId, bound: i128) -> Fact {
    holds(&[(value, 1)], Written::LessEqual, &[], bound)
}

/// `value <= bound`, as a goal's claim.
fn at_most_claim(value: ValueId, bound: i128) -> Claim {
    Claim::Relation(atom(&[(value, 1)], Written::LessEqual, &[], bound))
}

/// Each call of the function with its point and result.
fn calls(form: &IrFunction) -> Vec<(Point, IrValueId, &IrAnalysisCall)> {
    instructions(form)
        .into_iter()
        .filter_map(|(at, instruction)| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Call { result, call }) => {
                Some((at, *result, &**call))
            }
            _ => None,
        })
        .collect()
}

/// The call of the function `callee` names.
fn call_of<'f>(kept: &'f KeptForm, callee: &str) -> (Point, IrValueId, &'f IrAnalysisCall) {
    calls(&kept.form)
        .into_iter()
        .find(|(_, _, call)| {
            kept.names.functions.get(&call.callee).map(String::as_str) == Some(callee)
        })
        .unwrap_or_else(|| panic!("{} calls {callee}", kept.function.name))
}

/// The records of `kind`, by number.
fn records_of(kept: &KeptForm, kind: RecordKind) -> Vec<u32> {
    kept.function
        .obligations
        .iter()
        .enumerate()
        .filter(|(_, record)| obligations::kind(&kept.function, record) == kind)
        .map(|(index, _)| u32::try_from(index).expect("a record number"))
        .collect()
}

/// The answer of the only record of `kind`.
fn one_answer<'s>(kept: &KeptForm, sources: &'s Sources, kind: RecordKind) -> &'s Answer {
    let records = records_of(kept, kind);
    let [record] = records.as_slice() else {
        panic!("one record of kind {kind:?}: {records:?}");
    };
    match &sources.answers[*record as usize] {
        Slot::One(answer) => answer,
        other => panic!("record {record} answered: {other:?}"),
    }
}

/// The point of the proof instruction of the only record of `kind`.
fn record_point(kept: &KeptForm, kind: RecordKind) -> Point {
    let records = records_of(kept, kind);
    let [record] = records.as_slice() else {
        panic!("one record of kind {kind:?}: {records:?}");
    };
    instructions(&kept.form)
        .into_iter()
        .find_map(|(at, instruction)| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::Obligation {
                record: placed,
            })) if placed == record => Some(at),
            _ => None,
        })
        .unwrap_or_else(|| panic!("record {record} has a proof instruction"))
}

/// The value the first return returns.
fn returned(kept: &KeptForm, state: &mut State<'_>) -> ValueId {
    let value = kept
        .form
        .blocks
        .iter()
        .find_map(|block| match &block.terminator {
            IrTerminator::Return { value, .. } => Some(*value),
            _ => None,
        })
        .expect("a return");
    state.class(value).expect("a class")
}

/// The storage of the binding the `statement`-th statement of the body
/// declares.
fn local_root(kept: &KeptForm, statement: usize) -> IrRootId {
    let body = kept.function.body.as_ref().expect("a body");
    let CheckedStatement::Let { binding, .. } = &body[statement] else {
        panic!("statement {statement} is a let: {:?}", body[statement]);
    };
    root(
        &kept.form,
        IrRootKey::Storage(CheckedPlaceRoot::Binding(*binding)),
    )
}

/// The goals of the carried set that answer no shared record.
fn unrecorded(sources: &Sources) -> impl Iterator<Item = &OwnGoal> {
    sources.own_goals().filter(|own_goal| {
        own_goal
            .carried
            .as_ref()
            .is_some_and(|carried| !sources.keys.contains(&carried.key))
    })
}

/// The claims of the goals of the carried set at `at` that answer no record.
fn carried_goals(sources: &Sources, at: Point) -> Vec<Claim> {
    unrecorded(sources)
        .filter(|own_goal| own_goal.point == at)
        .map(|own_goal| own_goal.answer.goal.claim.clone())
        .collect()
}

/// The reads of a formed relation, its conclusions' in a clause.
fn reads_of(formed: &Formed<Read>) -> Vec<Read> {
    let mut reads = Vec::new();
    match formed {
        Formed::Plain(relation) => relation_keys(relation, &mut reads),
        Formed::Forall(clause) => {
            for relation in &clause.conclusions {
                relation_keys(relation, &mut reads);
            }
        }
    }
    reads
}

/// The read of the bound variable `position`, as a lifted path names its
/// subscript.
fn subscript(position: u32) -> ReadStep {
    ReadStep::Index(Shared::new(Linear {
        terms: vec![(
            Read {
                root: Root::Bound(position),
                steps: Vec::new(),
                version: Version::AtPoint,
                domain: DomainSide::HoldsWhereDefined,
            },
            Num::ONE,
        )],
        constant: Num::ZERO,
    }))
}

/// [INV-2] the carried set is ordered by path length first: `Top`'s
/// `leaf.v` is one step deep and `mid.leaf.v` two, so `Mid`'s own invariant
/// and `Top.leaf`'s come before `Top.mid.leaf`'s, which a depth-first walk
/// puts between them.
#[test]
fn the_carried_set_is_ordered_by_path_length_then_declaration() {
    let items = format!("{LEAVES}{TAKE}");
    let forms = forms_of(&items, &["take"]);
    let form = kept(&forms, "take");
    let found = carried(nominal(form, "Top"), form.types(), &form.contracts)
        .into_iter()
        .map(|carried| {
            let declaring = form
                .nominals
                .iter()
                .find(|nominal| nominal.id == carried.declaring)
                .map(|nominal| nominal.name.clone());
            (carried.path, declaring)
        })
        .collect::<Vec<_>>();
    let named = |name: &str| Some(name.to_owned());
    assert_eq!(
        found,
        vec![
            (vec![ReadStep::Field(0)], named("Mid")),
            (vec![ReadStep::Field(1)], named("Leaf")),
            (vec![ReadStep::Field(0), ReadStep::Field(1)], named("Leaf")),
        ],
        "by path length, then by the steps' declaration order"
    );
    assert_eq!(
        carried(nominal(form, "Leaf"), form.types(), &form.contracts).len(),
        1,
        "a type carries its own invariants"
    );
}

/// [INV-2] a part's invariant is lifted to its path: through a `Box`'s
/// content as written, through a payload as a clause with no bound
/// variable, its reads defined only where the value holds the variant, and
/// through each subscript with one bound variable over the subscript's
/// values. A path stops before a type already on it and past two bound
/// variables, so `cube`'s elements and `Node`'s `next` carry nothing.
#[test]
fn a_part_invariant_is_lifted_through_its_path() {
    let items = format!("{LEAVES}{WIDE}");
    let forms = forms_of(&items, &["hold"]);
    let form = kept(&forms, "hold");
    let state = form.state().expect("the state forms");
    let just = state
        .variant_tag(nominal(form, "Maybe"), "Just")
        .expect("a Just variant");
    drop(state);
    let subject = Subject {
        root: Root::Parameter(0),
        version: Version::Entry,
        referent: true,
    };
    let found = carried(nominal(form, "Wide"), form.types(), &form.contracts);
    let shapes = found
        .iter()
        .map(|carried| {
            let lifted = lift(carried, &subject).expect("the invariant is formed");
            let binders = match &lifted {
                Formed::Plain(_) => None,
                Formed::Forall(clause) => Some(clause.binders.len()),
            };
            (carried.path.clone(), binders)
        })
        .collect::<Vec<_>>();
    let payload = ReadStep::Payload {
        variant: just,
        field: 0,
    };
    assert_eq!(
        shapes,
        vec![
            (vec![ReadStep::Field(5)], None),
            (vec![ReadStep::Field(0), ReadStep::Field(0)], None),
            (vec![ReadStep::Field(1), payload.clone()], Some(0)),
            (vec![ReadStep::Field(2), subscript(0)], Some(1)),
            (
                vec![ReadStep::Field(3), subscript(0), subscript(1)],
                Some(2)
            ),
        ],
        "each part's invariant, in INV-2's order"
    );
    let reads = |index: usize| reads_of(&lift(&found[index], &subject).expect("formed"));
    for (index, steps, defined) in [
        (1, vec![ReadStep::Field(0), ReadStep::Field(0)], false),
        (2, vec![ReadStep::Field(1), payload], true),
        (3, vec![ReadStep::Field(2), subscript(0)], true),
    ] {
        let read = reads(index)
            .into_iter()
            .next()
            .expect("the invariant reads its part");
        let mut expected = vec![ReadStep::Referent];
        expected.extend(steps);
        expected.push(ReadStep::Field(0));
        assert_eq!(read.root, Root::Parameter(0), "re-rooted at the subject");
        assert_eq!(read.version, Version::Entry, "at the subject's version");
        assert_eq!(
            read.steps, expected,
            "through the subject's referent and the path"
        );
        if defined {
            assert_eq!(
                read.domain,
                DomainSide::HoldsWhereDefined,
                "a clause's read holds where defined"
            );
        }
    }
    // The payload's clause binds nothing: only its reads' definedness
    // carries the variant.
    match lift(&found[2], &subject).expect("formed") {
        Formed::Forall(clause) => {
            assert!(
                clause.binders.is_empty() && clause.guards.is_empty(),
                "{clause:?}"
            );
        }
        Formed::Plain(relation) => panic!("a payload's invariant is a clause: {relation:?}"),
    }
    assert_eq!(
        carried(nominal(form, "Node"), form.types(), &form.contracts).len(),
        1,
        "Node's next holds a Node, which carries nothing again"
    );
}

/// [INV-2] a range invariant's own bound variable counts with the path's
/// subscripts: below one subscript it is lifted after the path's bound
/// variable, below two it is not.
#[test]
fn a_range_invariant_is_lifted_within_two_bound_variables() {
    let forms = forms_of(RUNS, &["hold"]);
    let form = kept(&forms, "hold");
    let found = carried(nominal(form, "Runs"), form.types(), &form.contracts);
    let [one] = found.as_slice() else {
        panic!("only `one`'s elements carry the invariant: {found:?}");
    };
    assert_eq!(one.path, vec![ReadStep::Field(0), subscript(0)]);
    let subject = Subject {
        root: Root::Parameter(0),
        version: Version::Entry,
        referent: true,
    };
    let Formed::Forall(clause) = lift(one, &subject).expect("formed") else {
        panic!("a clause");
    };
    assert_eq!(
        clause.binders.len(),
        2,
        "the path's, then the invariant's own"
    );
    assert_eq!(
        clause.binders[0],
        (Linear::constant(0), Linear::constant(1 << 64)),
        "over the subscript's values"
    );
    let read = reads_of(&Formed::Forall(clause))
        .into_iter()
        .find(|read| read.root == Root::Parameter(0))
        .expect("the element read");
    assert_eq!(
        &read.steps[..3],
        &[ReadStep::Referent, ReadStep::Field(0), subscript(0)],
        "{read:?}"
    );
    assert_eq!(read.steps.get(3), Some(&ReadStep::Field(0)), "{read:?}");
    let Some(ReadStep::Index(own)) = read.steps.get(4) else {
        panic!("the invariant's own subscript: {read:?}");
    };
    assert_eq!(
        own.terms
            .iter()
            .map(|(read, _)| read.root.clone())
            .collect::<Vec<_>>(),
        vec![Root::Bound(1)],
        "the invariant's own bound variable comes after the path's"
    );
}

/// [REL-3] each parameter's carried invariants, and its referent's, hold
/// from the entry after the written requirements: in parameter order, then
/// in the carried set's order.
#[test]
fn carried_invariants_hold_from_the_entry_after_the_written_requirements() {
    let items = format!("{LEAVES}{TAKE}");
    with_sources_of(&items, "take", &mut proved(), |kept, state, _| {
        let top = storage_root(kept, "top");
        let mut part = |path: &[Step]| {
            state
                .entry_value(top, path)
                .expect("a value")
                .expect("top's part holds a value")
        };
        let pad = part(&[Step::Field(0), Step::Field(0)]);
        let leaf_v = part(&[Step::Field(1), Step::Field(0)]);
        let mid_leaf_v = part(&[Step::Field(0), Step::Field(1), Step::Field(0)]);
        let n = entry_of(kept, state, "n");
        let got = returned(kept, state);
        let facts = state.facts(return_point(&kept.form)).expect("facts");
        let order = [
            at_most(n, 2),
            at_most(pad, 4),
            at_most(leaf_v, 9),
            at_most(mid_leaf_v, 9),
            at_most(got, 9),
        ]
        .iter()
        .map(|fact| {
            facts
                .iter()
                .position(|held| held == fact)
                .unwrap_or_else(|| panic!("{fact:?} holds: {facts:?}"))
        })
        .collect::<Vec<_>>();
        assert!(
            order.windows(2).all(|pair| pair[0] < pair[1]),
            "in REL-3's order: {order:?}"
        );
    });
}

/// [REL-3] a call owes its callee's carried requirements: the shared record of a struct's own
/// invariant is answered over the argument's referent before the call, and each part's invariant,
/// which has no record, is a goal in the carried set's order.
#[test]
fn a_call_owes_its_callees_carried_requirements() {
    let items = format!("{LEAVES}{NEED}");
    with_sources_of(&items, "caller", &mut proved(), |kept, state, sources| {
        let (at, _, _) = call_of(kept, "need");
        let top = storage_root(kept, "top");
        let mut part = |root: IrRootId, path: &[Step]| {
            state
                .entry_value(root, path)
                .expect("a value")
                .expect("the part holds a value")
        };
        let leaf_v = part(storage_root(kept, "leaf"), &[Step::Field(0)]);
        let pad = part(top, &[Step::Field(0), Step::Field(0)]);
        let top_leaf_v = part(top, &[Step::Field(1), Step::Field(0)]);
        let mid_leaf_v = part(top, &[Step::Field(0), Step::Field(1), Step::Field(0)]);
        let answer = one_answer(kept, sources, RecordKind::CarriedRequirement);
        assert_eq!(
            answer.goal.claim,
            at_most_claim(leaf_v, 9),
            "the record's invariant over leaf"
        );
        assert_eq!(
            carried_goals(sources, at),
            vec![
                at_most_claim(pad, 4),
                at_most_claim(top_leaf_v, 9),
                at_most_claim(mid_leaf_v, 9)
            ],
            "top's parts' invariants, in the carried set's order"
        );
    });
}

/// [REL-3, CALL-6] a formation owes its type's invariants over the formed
/// value, an exit owes the result's, and after a call of a function whose
/// body the build checks the result's hold.
#[test]
fn a_formation_and_an_exit_owe_the_carried_set_and_a_call_gives_it() {
    let items = format!("{LEAVES}{FRESH}");
    let forms = forms_of(&items, &["fresh", "user"]);
    let form = kept(&forms, "fresh");
    let mut state = form.state().expect("the state forms");
    let sources = form
        .sources(&mut state, &mut proved())
        .expect("the sources form");
    let built = instructions(&form.form)
        .into_iter()
        .find_map(|(_, instruction)| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Construct { result, .. }) => {
                Some(*result)
            }
            _ => None,
        })
        .expect("a formation");
    let built = state.class(built).expect("a class");
    let field = state.sub(built, vec![Step::Field(0)]).expect("its field");
    let formation = one_answer(form, &sources, RecordKind::Construction);
    assert_eq!(
        formation.goal.claim,
        at_most_claim(field, 9),
        "over the formed value"
    );
    let records = records_of(form, RecordKind::CarriedPostcondition);
    let [record] = records.as_slice() else {
        panic!("one generated postcondition: {records:?}");
    };
    let Slot::Exits(exits) = &sources.answers[*record as usize] else {
        panic!("exits: {:?}", sources.answers[*record as usize]);
    };
    let [ExitAnswer::Judged { answer, .. }] = exits.as_slice() else {
        panic!("one judged exit: {exits:?}");
    };
    let result = returned(form, &mut state);
    let field = state.sub(result, vec![Step::Field(0)]).expect("its field");
    assert_eq!(
        answer.goal.claim,
        at_most_claim(field, 9),
        "over the returned value"
    );
    assert!(
        unrecorded(&sources).next().is_none(),
        "a record owes each: {:?}",
        sources.own_answers
    );

    let form = kept(&forms, "user");
    let mut state = form.state().expect("the state forms");
    form.sources(&mut state, &mut proved())
        .expect("the sources form");
    let (at, result, _) = call_of(form, "fresh");
    let result = state.class(result).expect("a class");
    let field = state.sub(result, vec![Step::Field(0)]).expect("its field");
    let facts = state.facts(next(at)).expect("facts");
    assert!(
        facts.contains(&at_most(field, 9)),
        "the result's invariant after the call: {facts:?}"
    );
}

/// [INV-2, WAIT-3] The result's carried invariant belongs to its delivery.
#[test]
fn a_spawn_delivers_the_carried_set_at_its_await() {
    let items = format!(
        "{LEAVES}{}",
        FRESH
            .replace("pure contract", "pure waits contract")
            .replace(
                "let got = fresh(seed: seed);",
                "let got = spawn fresh(seed: seed);\n  let other = seed;"
            )
    );
    let forms = forms_of(&items, &["user"]);
    let form = kept(&forms, "user");
    let mut state = form.state().unwrap();
    form.sources(&mut state, &mut super::spawn::Relations)
        .unwrap();
    let (at, result) = instructions(&form.form)
        .into_iter()
        .find_map(|(point, instruction)| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::ContextAwait { result, .. }) => {
                Some((point, *result))
            }
            _ => None,
        })
        .expect("delivery");
    let result = state.class(result).unwrap();
    let field = state.sub(result, vec![Step::Field(0)]).unwrap();
    let fact = at_most(field, 9);
    assert!(!state.facts(at).unwrap().contains(&fact));
    assert!(state.facts(next(at)).unwrap().contains(&fact));
}

/// [REL-3, CALL-6] a callee whose definition the build supplies owes its
/// parameters' carried invariants, the window's elements' as a clause, and
/// gives no carried postcondition: neither the written window's elements'
/// nor the result's.
#[test]
fn a_supplied_callee_owes_requirements_and_gives_no_carried_postcondition() {
    let items = format!("{LEAVES}{CYCLE}");
    with_sources_of(&items, "cycle", &mut proved(), |kept, state, sources| {
        let calls = calls(&kept.form);
        let [(placed_at, _, _), (taken_at, taken, _)] = calls.as_slice() else {
            panic!("two calls: {calls:?}");
        };
        for at in [*placed_at, *taken_at] {
            let goals = carried_goals(sources, at);
            assert!(
                goals.iter().any(|claim| matches!(
                    claim,
                    Claim::Clause { roots, .. } if roots.iter().any(|(root, version, _)| *root == Root::Parameter(0) && *version == Version::Entry)
                )),
                "the window's elements' invariant before the call: {goals:?}"
            );
            let after = next(at);
            let facts = state.facts(after).expect("facts");
            assert!(
                !facts
                    .iter()
                    .any(|fact| matches!(fact, Fact::Clause { at: from, .. } if *from == after)),
                "no clause holds from the call: {facts:?}"
            );
        }
        let taken = state.class(*taken).expect("a class");
        let field = state.sub(taken, vec![Step::Field(0)]).expect("its field");
        let before = state.facts(*taken_at).expect("facts");
        let after = state.facts(next(*taken_at)).expect("facts");
        let fact = at_most(field, 9);
        assert!(
            !after.contains(&fact) || before.contains(&fact),
            "take_back gives no carried postcondition: {after:?}"
        );
        assert!(
            !records_of(kept, RecordKind::CarriedRequirement).is_empty(),
            "place_back's value owes Leaf's invariant"
        );
    });
}

/// [FN-2, REL-3] a generic function's parameter of a type parameter
/// carries nothing in its symbolic instance, and a call of its instance at
/// `Leaf` owes and gives `Leaf`'s invariant.
#[test]
fn a_generic_instance_carries_its_types_invariants() {
    let items = format!("{LEAVES}{SAME}");
    let forms = forms_of(&items, &["same", "user"]);
    for form in forms.iter().filter(|form| form.function.name == "same") {
        let ty = form.function.parameters[0].ty;
        let owed = carried(ty, form.types(), &form.contracts).len();
        let mut state = form.state().expect("the state forms");
        let sources = form
            .sources(&mut state, &mut proved())
            .expect("the sources form");
        match ty {
            CheckedType::Nominal(_) => assert_eq!(owed, 1, "the instance at Leaf carries Leaf's"),
            _ => {
                assert_eq!(owed, 0, "a type parameter carries nothing");
                assert!(
                    sources
                        .own_goals()
                        .all(|own_goal| own_goal.kind != OwnKind::CarriedInvariant),
                    "{:?}",
                    sources.own_answers
                );
            }
        }
    }
    let form = kept(&forms, "user");
    let mut state = form.state().expect("the state forms");
    let sources = form
        .sources(&mut state, &mut proved())
        .expect("the sources form");
    let (at, result, call) = call_of(form, "same");
    let argument = state.class(call.arguments[0].value).expect("a class");
    let field = state
        .sub(argument, vec![Step::Field(0)])
        .expect("its field");
    let answer = one_answer(form, &sources, RecordKind::CarriedRequirement);
    assert_eq!(
        answer.goal.claim,
        at_most_claim(field, 9),
        "owed over the argument"
    );
    let result = state.class(result).expect("a class");
    let field = state.sub(result, vec![Step::Field(0)]).expect("its field");
    let facts = state.facts(next(at)).expect("facts");
    assert!(
        facts.contains(&at_most(field, 9)),
        "given of the result: {facts:?}"
    );
}

/// [CALL-6] a range postcondition that reads a written referent at its
/// entry and at its exit holds after the call with the entry read standing
/// for the referent's value before the call and the exit read for its new
/// version: the two are two values.
#[test]
fn a_range_postcondition_reads_each_version_of_a_written_referent() {
    with_sources_of(FRAMES, "caller", &mut proved(), |kept, state, _| {
        let (at, _, call) = call_of(kept, "keep_items");
        let after = next(at);
        let (window, path) = state.window(call, 0).expect("a window").expect("one place");
        let before = state
            .value_at(at, window, &path)
            .expect("a value")
            .expect("keep holds a value");
        let exited = state
            .value_at(after, window, &path)
            .expect("a value")
            .expect("keep holds a value");
        assert_ne!(before, exited, "the call writes keep's marker");
        let facts = state.facts(after).expect("facts");
        let roots = facts
            .iter()
            .find_map(|fact| match fact {
                Fact::Clause {
                    at: from, roots, ..
                } if *from == after => Some(roots.clone()),
                _ => None,
            })
            .unwrap_or_else(|| panic!("the postcondition holds after the call: {facts:?}"));
        for (version, value) in [(Version::Entry, before), (Version::Exit, exited)] {
            let (_, _, root) = roots
                .iter()
                .find(|(root, held, _)| (root, *held) == (&Root::Parameter(0), version))
                .unwrap_or_else(|| panic!("the clause reads keep at {version:?}: {roots:?}"));
            assert_eq!(
                state.read_root(*root, &[], &[]).expect("a read"),
                Some(value),
                "{version:?}"
            );
        }
    });
}

/// [REL-3] a callee's range requirement is owed at the call as a clause whose parameter root stands
/// for the argument's referent before the call; it has no shared record.
#[test]
fn a_range_requirement_is_a_clause_at_the_call() {
    with_sources_of(CELLS, "ask", &mut proved(), |kept, state, sources| {
        let (at, _, call) = call_of(kept, "need");
        let (window, path) = state.window(call, 0).expect("a window").expect("one place");
        let before = state
            .value_at(at, window, &path)
            .expect("a value")
            .expect("cells holds a value");
        let own_goal = sources
            .own_goals()
            .filter(|own_goal| own_goal.kind == OwnKind::RangeRequirement && own_goal.point == at)
            .collect::<Vec<_>>();
        let [own_goal] = own_goal.as_slice() else {
            panic!(
                "one range requirement at the call: {:?}",
                sources.own_answers
            );
        };
        let Claim::Clause {
            roots, at: read_at, ..
        } = &own_goal.answer.goal.claim
        else {
            panic!("a clause: {:?}", own_goal.answer.goal);
        };
        assert_eq!(*read_at, at, "read before the call");
        let [(Root::Parameter(0), _, root)] = roots.as_slice() else {
            panic!("one parameter: {roots:?}");
        };
        assert_eq!(
            state.read_root(*root, &[], &[]).expect("a read"),
            Some(before),
            "the parameter stands for the referent before the call"
        );
        assert_eq!(
            sources.unanswered_own().count(),
            0,
            "{:?}",
            sources.own_answers
        );
    });
}

/// [REL-3] a local invariant is owed at its point, and is a fact from the
/// next point on only where it is derived.
#[test]
fn a_local_invariant_is_a_fact_only_once_derived() {
    for (outcome, derived) in [
        (Outcome::Proved, true),
        (
            Outcome::Open {
                undecided: Vec::new(),
            },
            false,
        ),
        (Outcome::Refuted, false),
    ] {
        with_sources_of(
            LOCAL,
            "local",
            &mut Scripted::all(outcome),
            |kept, state, sources| {
                let t = returned(kept, state);
                let at = record_point(kept, RecordKind::LocalInvariant);
                let answer = one_answer(kept, sources, RecordKind::LocalInvariant);
                assert_eq!(
                    answer.goal.claim,
                    at_most_claim(t, 4),
                    "over t's value at the point"
                );
                let fact = at_most(t, 4);
                assert!(
                    !state.facts(at).expect("facts").contains(&fact),
                    "not before its point"
                );
                assert_eq!(
                    state.facts(next(at)).expect("facts").contains(&fact),
                    derived,
                    "from the next point"
                );
                assert_eq!(
                    state
                        .facts(return_point(&kept.form))
                        .expect("facts")
                        .contains(&fact),
                    derived,
                    "on to the return"
                );
            },
        );
    }
}

/// [PRF-1] a local invariant with a written certificate is judged by it at
/// its point: its step names a requirement the state holds, which is not
/// derived, so it is answered as proved and a fact from the next point where
/// the target is derived, and answered as not proved and no fact where the
/// target is not.
#[test]
fn a_certificate_is_judged_by_its_steps() {
    for (outcome, holds) in [
        (Outcome::Proved, true),
        (
            Outcome::Open {
                undecided: Vec::new(),
            },
            false,
        ),
    ] {
        with_sources_of(
            PROBE,
            "probe",
            &mut Scripted::all(outcome),
            |kept, state, sources| {
                let records = records_of(kept, RecordKind::LocalInvariant);
                let [record] = records.as_slice() else {
                    panic!("one local invariant: {records:?}");
                };
                let [certified] = sources.certificates.as_slice() else {
                    panic!("one certificate judged: {:?}", sources.certificates);
                };
                assert_eq!(certified.name, "bounded");
                match &certified.verdict {
                    certificate::Outcome::Holds => assert!(holds, "{certified:?}"),
                    certificate::Outcome::TargetNotDerived(_) => assert!(!holds, "{certified:?}"),
                    other => panic!("a verdict of the steps: {other:?}"),
                }
                let Slot::One(answer) = &sources.answers[*record as usize] else {
                    panic!("answered: {:?}", sources.answers[*record as usize]);
                };
                assert_eq!(answer.outcome == Outcome::Proved, holds, "{answer:?}");
                let Claim::Relation(relation) = &answer.goal.claim else {
                    panic!("a relation: {answer:?}");
                };
                let at = record_point(kept, RecordKind::LocalInvariant);
                let fact = Fact::Relation(relation.clone());
                assert_eq!(
                    state.facts(next(at)).expect("facts").contains(&fact),
                    holds,
                    "from the next point"
                );
            },
        );
    }
}

/// A derivation that keeps, with each goal it judges, the point and the
/// facts the state holds there, and leaves every goal at `open_at` open.
struct Watching {
    open_at: Option<Point>,
    seen: Vec<(Point, Goal, Vec<Fact>)>,
}

impl Derivation for Watching {
    fn interval(
        &mut self,
        state: &mut State<'_>,
        _: Point,
        value: ValueId,
    ) -> Result<Option<(i128, i128)>, StateFailure> {
        Ok(type_interval(state, value))
    }

    fn judge(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        goal: &Goal,
    ) -> Result<Option<Judged>, StateFailure> {
        let facts = state.facts(point)?;
        self.seen.push((point, goal.clone(), facts));
        let outcome = if self.open_at == Some(point) {
            Outcome::Open {
                undecided: Vec::new(),
            }
        } else {
            Outcome::Proved
        };
        Ok(Some(Judged::whole(outcome, goal)))
    }

    fn contradictory_with_no_case(
        &mut self,
        _: &mut State<'_>,
        _: Point,
    ) -> Result<bool, StateFailure> {
        Ok(false)
    }

    fn contradictory(&mut self, _: &mut State<'_>, _: Point) -> Result<bool, StateFailure> {
        Ok(false)
    }

    fn basis(
        &mut self,
        _: &mut State<'_>,
        _: Point,
        _: &Relation<ValueId>,
    ) -> Result<bool, StateFailure> {
        Ok(false)
    }
}

/// The value the loop's binder holds at its header and the place it is
/// read from.
fn binder_of(kept: &KeptForm, state: &mut State<'_>, header: IrBlockId) -> (ValueId, IrPlaceId) {
    let block = &kept.form.blocks[header.index()];
    let current = block
        .instructions
        .iter()
        .find_map(|instruction| match instruction {
            IrInstruction::Define {
                operation:
                    IrOperation::Integer {
                        operation: IrIntegerOperation::Less,
                        arguments,
                        ..
                    },
                ..
            } => arguments.first().copied(),
            _ => None,
        })
        .expect("the loop's test");
    let place = block
        .instructions
        .iter()
        .find_map(|instruction| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Read { result, place, .. })
                if *result == current =>
            {
                Some(*place)
            }
            _ => None,
        })
        .expect("the binder's read");
    (state.class(current).expect("a class"), place)
}

/// [STATE-5] a loop's header invariants are judged as one batch at the
/// base input, with the binder at its lower endpoint, and as one at the
/// next-header input, with the binder at b + 1; no member is judged with
/// another member's instance at its input. They are facts of the header's
/// values only once the base batch is derived, and no next-header
/// instance is a fact of the header.
#[test]
fn header_invariants_are_judged_as_one_batch_at_each_input() {
    let forms = forms_of(COUNT, &["count"]);
    let form = kept(&forms, "count");
    let state = form.state().expect("the state forms");
    let header = (0..form.form.blocks.len())
        .map(|block| IrBlockId(u32::try_from(block).expect("a block id")))
        .find(|block| state.is_header(*block))
        .expect("a loop header");
    let (arms, backs) = (state.arm_edges(header), state.back_edges(header));
    let ([arm], [back]) = (arms.as_slice(), backs.as_slice()) else {
        panic!("one input of each kind: {arms:?} {backs:?}");
    };
    // Both fixtures have a single body whose assignment precedes the
    // shared counter update. Check the input at that assignment's block.
    let body = instructions(&form.form)
        .into_iter()
        .find_map(|(point, instruction)| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Write {
                declares: false, ..
            }) if point.block != back.from => Some(point.block),
            _ => None,
        })
        .expect("a body assignment");
    let (base_at, next_at) = (state.end(arm.from), state.end(body));
    drop(state);
    let at_header = Point {
        block: header,
        index: 0,
    };
    for base_open in [false, true] {
        let mut state = form.state().expect("the state forms");
        let mut watching = Watching {
            open_at: base_open.then_some(base_at),
            seen: Vec::new(),
        };
        let sources = form
            .sources(&mut state, &mut watching)
            .expect("the sources form");
        let (binder, place) = binder_of(form, &mut state, header);
        assert_eq!(
            state.place_value(next_at, place).unwrap(),
            Some(binder),
            "the update has not run"
        );
        let stepped = state
            .affine(&[(binder, Num::ONE)], &Num::ONE)
            .unwrap()
            .expect("b + 1");
        assert_ne!(
            stepped, binder,
            "the binder is stepped on the next-header input"
        );
        let [lo, a, b] = ["lo", "a", "b"].map(|name| entry_of(form, &mut state, name));
        let [x, y] = [0, 1].map(|statement| {
            state
                .value_at(at_header, local_root(form, statement), &[])
                .expect("a value")
                .expect("the local holds a value")
        });
        let below = |left: ValueId, right: ValueId| {
            atom(&[(left, 1)], Written::LessEqual, &[(right, 1)], 0)
        };
        let base = [below(a, lo), below(b, lo)];
        let stepped = [below(binder, stepped), below(lo, stepped)];
        for (at, batch) in [(base_at, &base), (next_at, &stepped)] {
            for (member, instance) in batch.iter().enumerate() {
                let (_, goal, facts) = watching
                    .seen
                    .iter()
                    .find(|(point, goal, _)| {
                        *point == at && goal.claim == Claim::Relation(instance.clone())
                    })
                    .unwrap_or_else(|| {
                        panic!("member {member} is judged at {at:?}: {:?}", watching.seen)
                    });
                for (mate, other) in batch.iter().enumerate() {
                    let other = Fact::Relation(other.clone());
                    assert!(
                        mate == member
                            || !(facts.contains(&other) || goal.assuming.contains(&other)),
                        "member {member} is judged without member {mate}"
                    );
                }
            }
        }
        let facts = state.facts(at_header).expect("facts");
        for instance in &stepped {
            assert!(
                !holds_somehow(&facts, &Fact::Relation(instance.clone())),
                "no next-header instance enters the header: {facts:?}"
            );
        }
        for instance in [below(x, binder), below(y, binder)] {
            assert_eq!(
                facts.contains(&Fact::Relation(instance)),
                !base_open,
                "header facts once the base batch is derived: {facts:?}"
            );
        }
        // [STATE-5, DIAG-4] the base batch is judged before the body's goals, and the next-header
        // batch after them, so the order the specification's acceptance reports the first failure
        // in places each input's answer where the walk reaches it.
        let body_order = form
            .function
            .obligations
            .iter()
            .zip(&sources.answers)
            .filter(|(record, _)| {
                obligations::kind(&form.function, record) == RecordKind::IntegerDomain
            })
            .filter_map(|(_, slot)| match slot {
                Slot::One(answer) => Some(answer.order),
                _ => None,
            })
            .min();
        let records = records_of(form, RecordKind::HeaderInvariant);
        let mut batches = vec![Vec::new(), Vec::new()];
        for record in &records {
            let Slot::Inputs(inputs) = &sources.answers[*record as usize] else {
                panic!("inputs: {:?}", sources.answers[*record as usize]);
            };
            assert_eq!(
                inputs.iter().map(|(point, _)| *point).collect::<Vec<_>>(),
                vec![base_at, next_at],
                "answered at the base input, then at the next-header one"
            );
            for (batch, (_, answer)) in batches.iter_mut().zip(inputs) {
                batch.push(answer.order);
            }
        }
        let (base_orders, next_orders) = (&batches[0], &batches[1]);
        assert_eq!(base_orders.len(), records.len());
        assert!(
            base_orders.iter().max() < next_orders.iter().min(),
            "the base batch's answers come before the next-header batch's: {batches:?}"
        );
        assert!(
            base_orders.windows(2).all(|pair| pair[0] < pair[1])
                && next_orders.windows(2).all(|pair| pair[0] < pair[1]),
            "each batch is judged in written order: {batches:?}"
        );
        if let Some(body_order) = body_order {
            assert!(
                base_orders.iter().all(|order| *order < body_order)
                    && next_orders.iter().all(|order| body_order < *order),
                "the body's goal lies between the base and the next-header batches: {batches:?}, body {body_order}"
            );
        }
    }
}

/// The texts of a payload that must spell no internal identity.
fn spelled_as_written(construct: &str, obligation: &str, repairs: &[String]) {
    for text in [construct, obligation]
        .into_iter()
        .chain(repairs.iter().map(String::as_str))
    {
        assert!(
            !text.contains('?') && !text.contains("ValueId") && !text.contains("Node"),
            "spelled as written: {text}"
        );
    }
}

/// [REL-6, DIAG-5] an unproved invariant's payload names its place, its
/// clause as written, the instance it is judged of and its first atom not
/// derived, and its repair follows its disposition.
#[test]
fn an_invariant_payload_names_its_place_and_its_repair_follows_the_disposition() {
    for outcome in [
        Outcome::Refuted,
        Outcome::Open {
            undecided: Vec::new(),
        },
        Outcome::OverCeiling(Ceiling::Atoms),
    ] {
        with_sources_of(
            LOCAL,
            "local",
            &mut Scripted::all(outcome.clone()),
            |kept, _, sources| {
                let payload = one_answer(kept, sources, RecordKind::LocalInvariant)
                    .payload
                    .clone()
                    .expect("an unproved goal has a payload");
                assert_eq!(payload.rule, "REL-6");
                assert_eq!(payload.place, Some(Place::LocalInvariant));
                assert_eq!(payload.clause.as_deref(), Some("t <= 4_u64"));
                assert_eq!(payload.instance.as_deref(), Some("local"));
                assert_eq!(
                    payload.first_not_derived.as_deref(),
                    Some(payload.obligation.as_str())
                );
                match outcome {
                    Outcome::Refuted => {
                        assert_eq!(payload.disposition, Disposition::Refuted);
                        assert_eq!(
                            payload.repairs,
                            vec![words::change_what_reaches(
                                &payload.construct,
                                &payload.obligation
                            )]
                        );
                    }
                    Outcome::OverCeiling(ceiling) => {
                        assert_eq!(payload.disposition, Disposition::OverCeiling(ceiling));
                        // Every unproved route adds a fact, which keeps the
                        // problem over the ceiling; the one route moves the
                        // computation out.
                        assert_eq!(
                            payload.repairs,
                            vec![words::move_computation_out(
                                &payload.construct,
                                &payload.obligation
                            )]
                        );
                    }
                    _ => {
                        assert_eq!(payload.disposition, Disposition::Unproved);
                        let guard = words::add_guard(
                            &payload.construct,
                            &payload.obligation,
                            &payload.obligation,
                        );
                        let requirement = words::add_requirement(&payload.obligation);
                        assert!(payload.repairs.contains(&guard), "{:?}", payload.repairs);
                        assert!(
                            payload.repairs.contains(&requirement),
                            "t is computed from entry values"
                        );
                    }
                }
                spelled_as_written(&payload.construct, &payload.obligation, &payload.repairs);
            },
        );
    }

    let open = || {
        Scripted::all(Outcome::Open {
            undecided: Vec::new(),
        })
    };
    let items = format!("{LEAVES}{NEED}\n{FRESH}");
    let forms = forms_of(&items, &["caller", "fresh"]);
    let payload_of = |answer: &Answer| answer.payload.clone().expect("an open goal has a payload");
    let form = kept(&forms, "caller");
    let mut state = form.state().expect("the state forms");
    let sources = form
        .sources(&mut state, &mut open())
        .expect("the sources form");
    let payload = payload_of(one_answer(form, &sources, RecordKind::CarriedRequirement));
    assert_eq!(payload.place, Some(Place::TypeInvariant(TypeSite::Call)));
    assert_eq!(payload.clause.as_deref(), Some("leaf.v <= 9_u64"));
    assert_eq!(
        payload.instance.as_deref(),
        Some("need"),
        "a requirement is judged of its callee"
    );
    spelled_as_written(&payload.construct, &payload.obligation, &payload.repairs);

    let form = kept(&forms, "fresh");
    let mut state = form.state().expect("the state forms");
    let sources = form
        .sources(&mut state, &mut open())
        .expect("the sources form");
    let payload = payload_of(one_answer(form, &sources, RecordKind::Construction));
    assert_eq!(
        payload.place,
        Some(Place::TypeInvariant(TypeSite::Formation))
    );
    assert_eq!(payload.instance.as_deref(), Some("fresh"));
    let records = records_of(form, RecordKind::CarriedPostcondition);
    let exit = records
        .iter()
        .find_map(|record| match &sources.answers[*record as usize] {
            Slot::Exits(exits) => exits.iter().find_map(|exit| match exit {
                ExitAnswer::Judged { answer, .. } => Some(payload_of(answer)),
                ExitAnswer::NotSelected { .. } => None,
            }),
            _ => None,
        })
        .expect("a judged exit");
    assert_eq!(exit.place, Some(Place::TypeInvariant(TypeSite::Exit)));
    spelled_as_written(&exit.construct, &exit.obligation, &exit.repairs);

    let forms = forms_of(COUNT, &["count"]);
    let form = kept(&forms, "count");
    let mut state = form.state().expect("the state forms");
    let sources = form
        .sources(&mut state, &mut open())
        .expect("the sources form");
    for record in records_of(form, RecordKind::HeaderInvariant) {
        let Slot::Inputs(inputs) = &sources.answers[record as usize] else {
            panic!("inputs: {:?}", sources.answers[record as usize]);
        };
        for (_, answer) in inputs {
            assert_eq!(payload_of(answer).place, Some(Place::LoopHeaderInvariant));
        }
    }
}

/// [REL-3, SHARE-2, STATE-2] each edge that leaves an atomic block owes the
/// invariants of the state the statement holds, over what the block left in
/// it: the record of the state's own invariant takes the answer, and an
/// invariant of a part, which no record owes, is listed alone. A write
/// through the binding is a write of the held object, so the value judged is
/// the written one.
#[test]
fn an_atomic_exit_owes_the_held_states_invariants() {
    with_sources_of(RESET, "reset", &mut proved(), |kept, _, sources| {
        let records = records_of(kept, RecordKind::AtomicExit);
        let [record] = records.as_slice() else {
            panic!("the atomic block's end owes Tally's invariant once: {records:?}");
        };
        assert!(
            sources.unanswered.is_empty() && sources.unformed.is_empty(),
            "{sources:?}"
        );
        let Slot::One(answer) = &sources.answers[*record as usize] else {
            panic!(
                "the record's answer: {:?}",
                sources.answers[*record as usize]
            );
        };
        assert_eq!(answer.outcome, Outcome::Proved);
    });
    with_sources_of(
        &format!("{LEAVES}{SHELF}"),
        "wipe",
        &mut proved(),
        |kept, _, sources| {
            assert!(
                records_of(kept, RecordKind::AtomicExit).is_empty(),
                "no record owes Leaf's invariant through Shelf's part"
            );
            let owed = sources
                .own_goals()
                .filter_map(|goal| goal.carried.as_ref())
                .map(|carried| (carried.position, carried.key.role.clone()))
                .collect::<Vec<_>>();
            assert_eq!(
                owed,
                [(Position::Target(0), "carried-atomic:0:f0".to_owned())]
            );
        },
    );
}

/// [STATE-5, REL-3] a range header invariant, which no record owes, is a
/// member of its loop's batch in written order: posed at each input,
/// judged with no other member's instance there, and a clause of the
/// header's values only once the base batch is derived.
#[test]
fn a_range_header_invariant_is_a_member_of_its_loops_batch() {
    let forms = forms_of(BUILT, &["fill"]);
    let form = kept(&forms, "fill");
    let state = form.state().expect("the state forms");
    let header = (0..form.form.blocks.len())
        .map(|block| IrBlockId(u32::try_from(block).expect("a block id")))
        .find(|block| state.is_header(*block))
        .expect("a loop header");
    let (arms, backs) = (state.arm_edges(header), state.back_edges(header));
    let ([arm], [back]) = (arms.as_slice(), backs.as_slice()) else {
        panic!("one input of each kind: {arms:?} {backs:?}");
    };
    // Both fixtures have a single body whose assignment precedes the
    // shared counter update. Check the input at that assignment's block.
    let body = instructions(&form.form)
        .into_iter()
        .find_map(|(point, instruction)| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Write {
                declares: false, ..
            }) if point.block != back.from => Some(point.block),
            _ => None,
        })
        .expect("a body assignment");
    let (base_at, next_at) = (state.end(arm.from), state.end(body));
    drop(state);
    let at_header = Point {
        block: header,
        index: 0,
    };
    for base_open in [false, true] {
        let mut state = form.state().expect("the state forms");
        let mut watching = Watching {
            open_at: base_open.then_some(base_at),
            seen: Vec::new(),
        };
        let sources = form
            .sources(&mut state, &mut watching)
            .expect("the sources form");
        let points = sources
            .own_goals()
            .filter(|own_goal| own_goal.kind == OwnKind::RangeHeaderInvariant)
            .map(|own_goal| own_goal.point)
            .collect::<Vec<_>>();
        assert_eq!(
            points,
            vec![base_at, next_at],
            "judged at the base input, then at the next-header one"
        );
        let mut built = None;
        for at in [base_at, next_at] {
            // The range member is the one clause judged at the input, and
            // `capped`, written after it, is judged next.
            let clauses = (0..watching.seen.len())
                .filter(|index| {
                    let (point, goal, _) = &watching.seen[*index];
                    *point == at && matches!(goal.claim, Claim::Clause { .. })
                })
                .collect::<Vec<_>>();
            let [index] = clauses.as_slice() else {
                panic!("one range member judged at {at:?}: {:?}", watching.seen);
            };
            let ((_, range, range_facts), Some((point, affine, affine_facts))) =
                (&watching.seen[*index], watching.seen.get(index + 1))
            else {
                panic!(
                    "`capped` is judged after the range member at {at:?}: {:?}",
                    watching.seen
                );
            };
            assert_eq!(*point, at, "`capped` is judged at the same input");
            let (
                Claim::Clause {
                    clause,
                    at: posed,
                    roots,
                },
                Claim::Relation(capped),
            ) = (&range.claim, &affine.claim)
            else {
                panic!("the range member, then `capped`, in written order: {range:?} {affine:?}");
            };
            assert_eq!(*posed, at, "the range member is read at its input");
            if at == next_at {
                let (binder, _) = binder_of(form, &mut state, header);
                let successor = state
                    .affine(&[(binder, Num::ONE)], &Num::ONE)
                    .unwrap()
                    .expect("b + 1");
                assert!(
                    roots
                        .iter()
                        .any(|(root, _, value)| matches!(root, Root::Local(_))
                            && *value == ClauseRoot::Value(successor)),
                    "the next range endpoint is b + 1: {roots:?}"
                );
            }
            built.get_or_insert_with(|| clause.clone());
            let is_range_instance =
                |fact: &Fact| matches!(fact, Fact::Clause { at: held, .. } if *held == at);
            assert!(
                !affine_facts
                    .iter()
                    .chain(&affine.assuming)
                    .any(is_range_instance),
                "`capped` is judged without the range member's instance at {at:?}"
            );
            let capped = Fact::Relation(capped.clone());
            assert!(
                !range_facts.contains(&capped) && !range.assuming.contains(&capped),
                "the range member is judged without `capped`'s instance at {at:?}"
            );
        }
        let built = built.expect("the range member is judged");
        let facts = state.facts(at_header).expect("facts");
        assert!(
            !facts
                .iter()
                .any(|fact| matches!(fact, Fact::Clause { at, .. } if *at == next_at)),
            "no next-header instance enters the header: {facts:?}"
        );
        assert_eq!(
            facts.iter().any(|fact| matches!(
                fact,
                Fact::Clause { clause, at, roots, name: ClauseName::Lexical(_) } if *clause == built && *at == at_header && roots.is_empty()
            )),
            !base_open,
            "the range member is a clause of the header's values once the base batch is derived: {facts:?}"
        );
    }
}

/// [STATE-5] a header invariant's answers are in its header's input order:
/// the base input, then each next-header input in source order, each
/// `continue` to the loop as written and the end of its body last.
#[test]
fn next_header_answers_are_in_source_order() {
    with_sources_of(SPIN, "spin", &mut proved(), |kept, _, sources| {
        let records = records_of(kept, RecordKind::HeaderInvariant);
        let [record] = records.as_slice() else {
            panic!("one header invariant: {records:?}");
        };
        let Slot::Inputs(inputs) = &sources.answers[*record as usize] else {
            panic!("inputs: {:?}", sources.answers[*record as usize]);
        };
        let sets =
            |block: IrBlockId, bits: u64| {
                kept.form.blocks[block.index()].instructions.iter().any(|instruction| {
                matches!(
                    instruction,
                    IrInstruction::Define {
                        operation: IrOperation::Constant(IrConstant::Integer { bits: set, .. }),
                        ..
                    } if *set == bits
                )
            })
            };
        let order = inputs
            .iter()
            .skip(1)
            .map(|(point, _)| {
                if sets(point.block, 1) {
                    "the first continue"
                } else if sets(point.block, 2) {
                    "the second continue"
                } else {
                    "the body's end"
                }
            })
            .collect::<Vec<_>>();
        assert_eq!(
            order,
            vec![
                "the first continue",
                "the second continue",
                "the body's end"
            ],
            "the next-header inputs in source order"
        );
    });
}

/// The corpus test's audit over this module's fixtures, under both outcomes: every invariant record
/// answered or listed, and every carried invariant no shared record owes a goal of an own record.
#[test]
fn the_invariant_fixtures_pass_the_audit() {
    let programs = [
        (format!("{LEAVES}{TAKE}"), vec!["take"]),
        (format!("{LEAVES}{NEED}"), vec!["need", "caller"]),
        (format!("{LEAVES}{FRESH}"), vec!["fresh", "user"]),
        (format!("{LEAVES}{CYCLE}"), vec!["cycle"]),
        (format!("{LEAVES}{SAME}"), vec!["user"]),
        (FRAMES.to_owned(), vec!["caller"]),
        (CELLS.to_owned(), vec!["ask"]),
        (LOCAL.to_owned(), vec!["local"]),
        (COUNT.to_owned(), vec!["count"]),
        (RESET.to_owned(), vec!["reset"]),
        (format!("{LEAVES}{SHELF}"), vec!["wipe"]),
        (BUILT.to_owned(), vec!["fill"]),
        (SPIN.to_owned(), vec!["spin"]),
    ];
    let (mut invariants, mut carried) = (0, 0);
    for (items, names) in &programs {
        let forms = forms_of(items, names);
        for name in names {
            let form = kept(&forms, name);
            for outcome in [
                Outcome::Proved,
                Outcome::Open {
                    undecided: Vec::new(),
                },
            ] {
                let mut state = form.state().expect("the state forms");
                let sources = form
                    .sources(&mut state, &mut Scripted::all(outcome))
                    .expect("the sources form");
                let audit = audit(&mut state, &form.function, &sources).expect("the audit runs");
                assert!(audit.defects.is_empty(), "{name}: {:?}", audit.defects);
                invariants += audit.invariants;
                carried += audit.carried;
            }
        }
    }
    assert!(invariants > 0, "invariant records are answered");
    assert!(carried > 0, "no goal of a carried invariant was judged");
}
