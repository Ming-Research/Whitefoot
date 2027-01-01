//! [STATE-2] the fact sources (C4): each source's facts, written here from the specification's
//! rules, and the answers the walk gives the checker's records.
//!
//! A step test applies one row of OP-17's table to values of a state; a
//! program test checks a fixture with the ordinary checker, keeps the
//! analysis phase of the function it names, and forms that function's
//! sources under a test derivation whose intervals and outcomes the test
//! writes.

use std::collections::HashMap;

use super::super::derive::Outcome;
use super::super::derive::instances::Ceiling;
use super::derivation::{Derivation, Judged, TypeRanges, type_interval};
use super::obligations::{RecordKind, path_text};
use super::operations::{
    Family, INTEGER_OPERATIONS, IntegerStep, Mode, conjunction, domain_atom, integer_facts,
    integer_row, reinterpret_facts, relation, sum,
};
use super::payloads::Disposition;
use super::{Claim, ExitAnswer, Goal, Slot, Sources};
use crate::SemanticOutcome;
use crate::diagnostic_repairs::{described, sources as words};
use crate::ir::{
    IrAnalysisInstruction, IrBlockId, IrFunction, IrInstruction, IrIntegerOperation, IrOperation,
    IrProof, IrRootId, IrRootKey, IrTerminator, IrType, IrValueId,
};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::relation::recording::Recording as Relations;
use crate::semantic::kernel::relation::{Atom, DomainAtom, Linear, Relation, SelectedRow, Written};
use crate::semantic::kernel::state::facts::{Fact, FamilySum, Selected};
use crate::semantic::kernel::state::recording::{KeptForm, Recording};
use crate::semantic::kernel::state::values::{Node, Step, ValueId};
use crate::semantic::kernel::state::{Point, State, integer_range};
use crate::semantic::model::{BindingId, CheckedMeasure, CheckedType, IntegerType};
use crate::semantic::obligations::ObligationSubject;
use crate::semantic::tests::with_semantics;

mod binders;
mod clauses;
mod constants;
mod edges;
mod exits;
mod invariants;
mod one;
mod ranges;
mod reads;
mod separations;
mod shared;
mod soundness;
mod spawn;
mod truths;

const MAIN: &str = "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

const TYPES: &str =
    "struct Inner {\n  x: u64;\n}\n\nenum Slot {\n  Empty();\n  Full(value: u64);\n}\n\n";

/// The analysis-phase forms of the functions named `names` in a program of
/// `items`, each with the contracts the relation formation formed.
fn forms_of(items: &str, names: &[&str]) -> Vec<KeptForm> {
    let source = format!("{TYPES}{items}{MAIN}");
    forms_from_source(source.as_bytes(), names)
}

fn forms_from_source(source: &[u8], names: &[&str]) -> Vec<KeptForm> {
    let relations = Relations::start();
    let recording = Recording::keeping(names);
    let outcome = with_semantics(source, |outcome| match outcome {
        SemanticOutcome::Complete(_) => "accepted".to_owned(),
        other => format!("{other:?}"),
    });
    let (_, kept) = recording.finish();
    drop(relations.finish());
    for name in names {
        assert!(
            kept.iter().any(|form| form.function.name == *name),
            "{name} builds an analysis phase; the check: {outcome}"
        );
    }
    kept
}

fn kept<'k>(forms: &'k [KeptForm], name: &str) -> &'k KeptForm {
    forms
        .iter()
        .find(|form| form.function.name == name)
        .unwrap_or_else(|| panic!("{name} is kept"))
}

/// The sources of the one function `name` of `items` under `derivation`.
fn with_sources_of(
    items: &str,
    name: &str,
    derivation: &mut dyn Derivation,
    run: impl FnOnce(&KeptForm, &mut State<'_>, &Sources),
) {
    let forms = forms_of(items, &[name]);
    let form = kept(&forms, name);
    let mut state = form.state().expect("the state forms");
    let sources = form
        .sources(&mut state, derivation)
        .expect("the sources form");
    run(form, &mut state, &sources);
}

/// A residual a test writes for a goal, or `None` for the whole goal.
type Residual = Box<dyn FnMut(&Goal) -> Option<Vec<Relation<ValueId>>>>;

/// A derivation whose intervals, outcomes, residuals and contradictions a
/// test writes, keeping each goal it judged: `contradictory` answers both
/// questions of contradiction, and `no_split`, where it is given, the
/// theory step's alone, no case tried.
struct Scripted {
    outcome: Box<dyn FnMut(&Goal) -> Outcome>,
    residual: Residual,
    intervals: HashMap<ValueId, (i128, i128)>,
    contradictory: bool,
    no_split: Option<bool>,
    judged: Vec<(Point, Goal)>,
}

impl Scripted {
    fn all(outcome: Outcome) -> Self {
        Self {
            outcome: Box::new(move |_: &Goal| outcome.clone()),
            residual: Box::new(|_: &Goal| None),
            intervals: HashMap::new(),
            contradictory: false,
            no_split: None,
            judged: Vec::new(),
        }
    }
}

impl Derivation for Scripted {
    fn interval(
        &mut self,
        state: &mut State<'_>,
        _: Point,
        value: ValueId,
    ) -> Result<Option<(i128, i128)>, crate::semantic::kernel::state::StateFailure> {
        Ok(self
            .intervals
            .get(&value)
            .copied()
            .or_else(|| type_interval(state, value)))
    }

    fn judge(
        &mut self,
        _: &mut State<'_>,
        point: Point,
        goal: &Goal,
    ) -> Result<Option<Judged>, crate::semantic::kernel::state::StateFailure> {
        self.judged.push((point, goal.clone()));
        let mut judged = Judged::whole((self.outcome)(goal), goal);
        if let Some(residual) = (self.residual)(goal) {
            judged.residual = residual;
        }
        Ok(Some(judged))
    }

    fn contradictory_with_no_case(
        &mut self,
        _: &mut State<'_>,
        _: Point,
    ) -> Result<bool, crate::semantic::kernel::state::StateFailure> {
        Ok(self.no_split.unwrap_or(self.contradictory))
    }

    fn contradictory(
        &mut self,
        _: &mut State<'_>,
        _: Point,
    ) -> Result<bool, crate::semantic::kernel::state::StateFailure> {
        Ok(self.contradictory)
    }

    fn basis(
        &mut self,
        _: &mut State<'_>,
        _: Point,
        _: &Relation<ValueId>,
    ) -> Result<bool, crate::semantic::kernel::state::StateFailure> {
        Ok(false)
    }
}

fn proved() -> TypeRanges {
    TypeRanges {
        outcome: Outcome::Proved,
    }
}

fn open() -> TypeRanges {
    TypeRanges {
        outcome: Outcome::Open {
            undecided: Vec::new(),
        },
    }
}

/// A derivation whose intervals are `before` at the point `at` and `after`
/// everywhere else, proving every goal.
struct Narrowing {
    at: Point,
    before: HashMap<ValueId, (i128, i128)>,
    after: HashMap<ValueId, (i128, i128)>,
}

impl Derivation for Narrowing {
    fn interval(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        value: ValueId,
    ) -> Result<Option<(i128, i128)>, crate::semantic::kernel::state::StateFailure> {
        let intervals = if point == self.at {
            &self.before
        } else {
            &self.after
        };
        Ok(intervals
            .get(&value)
            .copied()
            .or_else(|| type_interval(state, value)))
    }

    fn judge(
        &mut self,
        _: &mut State<'_>,
        _: Point,
        goal: &Goal,
    ) -> Result<Option<Judged>, crate::semantic::kernel::state::StateFailure> {
        Ok(Some(Judged::whole(Outcome::Proved, goal)))
    }

    fn contradictory_with_no_case(
        &mut self,
        _: &mut State<'_>,
        _: Point,
    ) -> Result<bool, crate::semantic::kernel::state::StateFailure> {
        Ok(false)
    }

    fn contradictory(
        &mut self,
        _: &mut State<'_>,
        _: Point,
    ) -> Result<bool, crate::semantic::kernel::state::StateFailure> {
        Ok(false)
    }

    fn basis(
        &mut self,
        _: &mut State<'_>,
        _: Point,
        _: &Relation<ValueId>,
    ) -> Result<bool, crate::semantic::kernel::state::StateFailure> {
        Ok(false)
    }
}

/// A derivation that reads the state's facts at each point it is asked
/// about, as the one derivation's judgment, interval and contradiction
/// do, so the entries the walk makes the state form are the ones it would
/// form under that derivation; it judges every goal proved.
struct Reading;

impl Derivation for Reading {
    fn interval(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        value: ValueId,
    ) -> Result<Option<(i128, i128)>, crate::semantic::kernel::state::StateFailure> {
        state.facts(point)?;
        Ok(type_interval(state, value))
    }

    fn judge(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        goal: &Goal,
    ) -> Result<Option<Judged>, crate::semantic::kernel::state::StateFailure> {
        state.facts(point)?;
        Ok(Some(Judged::whole(Outcome::Proved, goal)))
    }

    fn contradictory_with_no_case(
        &mut self,
        state: &mut State<'_>,
        point: Point,
    ) -> Result<bool, crate::semantic::kernel::state::StateFailure> {
        state.facts(point)?;
        Ok(false)
    }

    fn contradictory(
        &mut self,
        state: &mut State<'_>,
        point: Point,
    ) -> Result<bool, crate::semantic::kernel::state::StateFailure> {
        state.facts(point)?;
        Ok(false)
    }

    fn basis(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        _: &Relation<ValueId>,
    ) -> Result<bool, crate::semantic::kernel::state::StateFailure> {
        state.facts(point)?;
        Ok(false)
    }
}

fn block_id(block: usize) -> IrBlockId {
    IrBlockId(u32::try_from(block).expect("a block id"))
}

fn point(block: usize, index: usize) -> Point {
    Point {
        block: block_id(block),
        index,
    }
}

const fn next(point: Point) -> Point {
    Point {
        block: point.block,
        index: point.index + 1,
    }
}

/// Every instruction of the function with the point it stands at.
fn instructions(form: &IrFunction) -> Vec<(Point, &IrInstruction)> {
    let mut found = Vec::new();
    for (block, body) in form.blocks.iter().enumerate() {
        for (index, instruction) in body.instructions.iter().enumerate() {
            found.push((point(block, index), instruction));
        }
    }
    found
}

/// The point, result and arguments of the first application of the
/// integer row `operation`.
fn define_of(
    form: &IrFunction,
    operation: IrIntegerOperation,
) -> (Point, IrValueId, Vec<IrValueId>) {
    instructions(form)
        .into_iter()
        .find_map(|(at, instruction)| match instruction {
            IrInstruction::Define {
                result,
                operation:
                    IrOperation::Integer {
                        operation: applied,
                        arguments,
                        ..
                    },
                ..
            } if *applied == operation => Some((at, *result, arguments.clone())),
            _ => None,
        })
        .unwrap_or_else(|| panic!("{} applies {operation:?}", form.name))
}

fn parameter(kept: &KeptForm, name: &str) -> BindingId {
    kept.function
        .parameters
        .iter()
        .find(|parameter| parameter.name == name)
        .unwrap_or_else(|| panic!("{} has a parameter {name}", kept.function.name))
        .binding
}

fn root(form: &IrFunction, key: IrRootKey) -> IrRootId {
    let index = form
        .analysis
        .roots
        .iter()
        .position(|root| root.key == key)
        .unwrap_or_else(|| panic!("{key:?} is a root"));
    IrRootId(u32::try_from(index).expect("a root id"))
}

fn storage_root(kept: &KeptForm, name: &str) -> IrRootId {
    root(
        &kept.form,
        IrRootKey::Storage(CheckedPlaceRoot::Binding(parameter(kept, name))),
    )
}

/// The value the parameter `name` held at entry.
fn entry_of(kept: &KeptForm, state: &mut State<'_>, name: &str) -> ValueId {
    state
        .entry_value(storage_root(kept, name), &[])
        .expect("a value")
        .expect("the parameter has an entry value")
}

/// `left written right + constant`, as a fact.
fn holds(
    left: &[(ValueId, i128)],
    written: Written,
    right: &[(ValueId, i128)],
    constant: i128,
) -> Fact {
    Fact::Relation(relation(&sum(left, 0), written, &sum(right, constant)))
}

fn atom(
    left: &[(ValueId, i128)],
    written: Written,
    right: &[(ValueId, i128)],
    constant: i128,
) -> Relation<ValueId> {
    relation(&sum(left, 0), written, &sum(right, constant))
}

fn when(guards: Vec<Relation<ValueId>>, conclusions: Vec<Relation<ValueId>>) -> Fact {
    Fact::When {
        guard: Box::new(Fact::Relation(conjunction(guards))),
        fact: Box::new(Fact::Relation(conjunction(conclusions))),
    }
}

/// Whether `facts` hold `fact`, plain or as a join keeps it.
fn holds_somehow(facts: &[Fact], fact: &Fact) -> bool {
    facts.iter().any(|held| match held {
        Fact::Guarded { fact: guarded, .. } => **guarded == *fact,
        _ => held == fact,
    })
}

/// The point before the terminator of the first block that returns.
fn return_point(form: &IrFunction) -> Point {
    let block = form
        .blocks
        .iter()
        .position(|block| matches!(block.terminator, IrTerminator::Return { .. }))
        .expect("a return");
    point(block, form.blocks[block].instructions.len())
}

/// The answer of the only record of `kind`.
fn answer_of<'s>(kept: &KeptForm, sources: &'s Sources, kind: RecordKind) -> &'s super::Answer {
    let found = kept
        .function
        .obligations
        .iter()
        .enumerate()
        .filter(|(_, record)| super::obligations::kind(&kept.function, record) == kind)
        .map(|(index, _)| &sources.answers[index])
        .collect::<Vec<_>>();
    match found.as_slice() {
        [Slot::One(answer)] => answer,
        other => panic!("one answered record of kind {kind:?}: {other:?}"),
    }
}

/// A state with values of every integer type the tests apply rows at.
fn with_row_state(run: impl FnOnce(&mut State<'_>, [ValueId; 6], [IrType; 2])) {
    let items =
        "fn rows(a: u64, b: u64, c: i64, d: i64, e: u8, f: u8) -> r: u64 pure {\n  return a;\n}\n";
    let forms = forms_of(items, &["rows"]);
    let form = kept(&forms, "rows");
    let mut state = form.state().expect("the state forms");
    let values = ["a", "b", "c", "d", "e", "f"].map(|name| entry_of(form, &mut state, name));
    let types = [IntegerType::U64, IntegerType::I64].map(|ty| {
        state
            .ir_type(CheckedType::Integer(ty))
            .expect("the phase names the type")
    });
    run(&mut state, values, types);
}

/// The facts one application of `operation` publishes over `operands` with
/// `intervals`, and its result.
fn applied(
    state: &mut State<'_>,
    operation: IrIntegerOperation,
    ty: IntegerType,
    operand_type: IrType,
    operands: &[ValueId],
    intervals: &[Option<(i128, i128)>],
) -> (ValueId, Vec<Fact>) {
    let result = state
        .apply_row(
            &IrOperation::Integer {
                operation,
                operand_type,
                arguments: vec![IrValueId(0); operands.len()],
            },
            operands.to_vec(),
        )
        .expect("the row applies");
    let facts = integer_facts(
        state,
        &IntegerStep {
            operation,
            ty,
            operand_type,
            operands,
            result,
            intervals,
        },
    )
    .expect("the facts form");
    (result, facts)
}

/// [OP-17] each integer row's result facts, written from the table: over
/// `a` in [2, 10] and `b` in [1, 4] of `u64`, and `c` in [-3, 5] and `d` in
/// [-2, 6] of `i64`. A partial row's facts are its exact mode's; a checked,
/// defined or comparison row publishes nothing at its step, its facts
/// holding on the edges that test it; a rotation or byte swap publishes
/// nothing.
#[test]
fn operation_rows_publish_the_tables_result_facts() {
    with_row_state(|state, [a, b, c, d, _, _], [unsigned, signed]| {
        use IrIntegerOperation as Op;
        use Written::{Equal, LessEqual};
        let max = integer_range(IntegerType::U64).1;
        let ab = [Some((2, 10)), Some((1, 4))];
        let cd = [Some((-3, 5)), Some((-2, 6))];
        let nonnegative = |value: ValueId| atom(&[(value, 1)], Written::GreaterEqual, &[], 0);
        let ordered =
            |left: ValueId, right: ValueId| atom(&[(left, 1)], LessEqual, &[(right, 1)], 0);
        let mut covered = Vec::new();
        let mut check = |operation: Op, facts: &[Fact], expected: Vec<Fact>, whole: bool| {
            covered.push(operation);
            for fact in &expected {
                assert!(
                    facts.contains(fact),
                    "{operation:?} publishes {fact:?}: {facts:?}"
                );
            }
            if whole {
                assert_eq!(
                    facts.len(),
                    expected.len(),
                    "{operation:?} publishes only these: {facts:?}"
                );
            }
        };
        let unsigned_row = |state: &mut State<'_>, operation: Op| {
            applied(state, operation, IntegerType::U64, unsigned, &[a, b], &ab)
        };
        let signed_row = |state: &mut State<'_>, operation: Op| {
            applied(state, operation, IntegerType::I64, signed, &[c, d], &cd)
        };
        let within = |r: ValueId, lo: i128, hi: i128| {
            vec![
                holds(&[], LessEqual, &[(r, 1)], -lo),
                holds(&[(r, 1)], LessEqual, &[], hi),
            ]
        };

        let (r, facts) = unsigned_row(state, Op::AddExact);
        check(
            Op::AddExact,
            &facts,
            vec![holds(&[(r, 1)], Equal, &[(a, 1), (b, 1)], 0)],
            true,
        );
        let (r, facts) = unsigned_row(state, Op::SubtractExact);
        check(
            Op::SubtractExact,
            &facts,
            vec![holds(&[(r, 1)], Equal, &[(a, 1), (b, -1)], 0)],
            true,
        );
        let (r, facts) = unsigned_row(state, Op::MultiplyExact);
        check(Op::MultiplyExact, &facts, within(r, 2, 40), true);
        let (r, facts) = unsigned_row(state, Op::DivideExact);
        let mut expected = within(r, 0, 10);
        expected.push(when(
            vec![nonnegative(a), nonnegative(b)],
            vec![ordered(r, a)],
        ));
        check(Op::DivideExact, &facts, expected, false);
        let (r, facts) = unsigned_row(state, Op::RemainderExact);
        let mut expected = within(r, 0, 3);
        expected.push(when(
            vec![nonnegative(a), nonnegative(b)],
            vec![
                atom(&[], LessEqual, &[(r, 1)], 0),
                ordered(r, a),
                atom(&[(r, 1)], LessEqual, &[(b, 1)], -1),
            ],
        ));
        check(Op::RemainderExact, &facts, expected, true);
        let (r, facts) = unsigned_row(state, Op::ShiftLeftExact);
        check(Op::ShiftLeftExact, &facts, within(r, 4, 160), true);
        let (r, facts) = unsigned_row(state, Op::ShiftRightExact);
        let mut expected = within(r, 0, 5);
        expected.push(when(vec![nonnegative(a)], vec![ordered(r, a)]));
        check(Op::ShiftRightExact, &facts, expected, false);
        let (r, facts) = unsigned_row(state, Op::ShiftLeftWrap);
        check(Op::ShiftLeftWrap, &facts, within(r, 4, 160), true);
        let (r, facts) = unsigned_row(state, Op::ShiftRightWrap);
        let mut expected = within(r, 0, 5);
        expected.push(when(vec![nonnegative(a)], vec![ordered(r, a)]));
        check(Op::ShiftRightWrap, &facts, expected, true);
        let (r, facts) = unsigned_row(state, Op::AddWrap);
        let mut expected = within(r, 3, 14);
        expected.extend([
            holds(&[], LessEqual, &[(r, 1), (a, -1)], -1),
            holds(&[(r, 1), (a, -1)], LessEqual, &[], 4),
            holds(&[], LessEqual, &[(r, 1), (b, -1)], -2),
            holds(&[(r, 1), (b, -1)], LessEqual, &[], 10),
        ]);
        check(Op::AddWrap, &facts, expected, true);
        // [2 - 4, 10 - 1] leaves the type's range: nothing.
        let (_, facts) = unsigned_row(state, Op::SubtractWrap);
        check(Op::SubtractWrap, &facts, Vec::new(), true);
        let (r, facts) = unsigned_row(state, Op::MultiplyWrap);
        check(Op::MultiplyWrap, &facts, within(r, 2, 40), true);
        let (r, facts) = unsigned_row(state, Op::AddSaturating);
        let mut expected = within(r, 3, 14);
        expected.push(when(
            vec![nonnegative(a), nonnegative(b)],
            vec![ordered(a, r), ordered(b, r)],
        ));
        check(Op::AddSaturating, &facts, expected, true);
        let (r, facts) = unsigned_row(state, Op::SubtractSaturating);
        let mut expected = within(r, 0, 9);
        expected.push(when(
            vec![nonnegative(a), nonnegative(b)],
            vec![ordered(r, a)],
        ));
        check(Op::SubtractSaturating, &facts, expected, true);
        let (r, facts) = unsigned_row(state, Op::MultiplySaturating);
        let mut expected = within(r, 2, 40);
        expected.push(when(
            vec![
                nonnegative(a),
                atom(&[(b, 1)], Written::GreaterEqual, &[], 1),
            ],
            vec![ordered(a, r)],
        ));
        expected.push(when(
            vec![
                nonnegative(b),
                atom(&[(a, 1)], Written::GreaterEqual, &[], 1),
            ],
            vec![ordered(b, r)],
        ));
        check(Op::MultiplySaturating, &facts, expected, true);
        let (r, facts) = unsigned_row(state, Op::Minimum);
        let mut expected = within(r, 1, 4);
        expected.extend([Fact::Relation(ordered(r, a)), Fact::Relation(ordered(r, b))]);
        check(Op::Minimum, &facts, expected, true);
        let (r, facts) = unsigned_row(state, Op::Maximum);
        let mut expected = within(r, 2, 10);
        expected.extend([Fact::Relation(ordered(a, r)), Fact::Relation(ordered(b, r))]);
        check(Op::Maximum, &facts, expected, true);
        let (r, facts) = unsigned_row(state, Op::MultiplyHigh);
        let mut expected = within(r, 0, 0);
        expected.push(when(
            vec![nonnegative(a), nonnegative(b)],
            vec![ordered(r, a), ordered(r, b)],
        ));
        check(Op::MultiplyHigh, &facts, expected, true);
        let (r, facts) = unsigned_row(state, Op::BitAnd);
        check(
            Op::BitAnd,
            &facts,
            vec![
                holds(&[], LessEqual, &[(r, 1)], 0),
                holds(&[(r, 1)], LessEqual, &[], 10),
                holds(&[(r, 1)], LessEqual, &[], 4),
                when(
                    vec![nonnegative(a)],
                    vec![atom(&[], LessEqual, &[(r, 1)], 0), ordered(r, a)],
                ),
                when(
                    vec![nonnegative(b)],
                    vec![atom(&[], LessEqual, &[(r, 1)], 0), ordered(r, b)],
                ),
            ],
            true,
        );
        let (r, facts) = unsigned_row(state, Op::BitOr);
        let mut expected = within(r, 2, 14);
        expected.push(when(
            vec![nonnegative(a), nonnegative(b)],
            vec![ordered(a, r), ordered(b, r)],
        ));
        check(Op::BitOr, &facts, expected, true);
        let (r, facts) = unsigned_row(state, Op::BitXor);
        check(Op::BitXor, &facts, within(r, 0, 14), true);
        let (r, facts) = applied(
            state,
            Op::BitNot,
            IntegerType::U64,
            unsigned,
            &[a],
            &ab[..1],
        );
        check(
            Op::BitNot,
            &facts,
            vec![holds(&[(r, 1)], Equal, &[(a, -1)], max)],
            true,
        );
        let (r, facts) = applied(
            state,
            Op::PopulationCount,
            IntegerType::U64,
            unsigned,
            &[a],
            &ab[..1],
        );
        check(Op::PopulationCount, &facts, within(r, 1, 4), true);
        let (r, facts) = applied(
            state,
            Op::LeadingZeros,
            IntegerType::U64,
            unsigned,
            &[a],
            &ab[..1],
        );
        check(Op::LeadingZeros, &facts, within(r, 60, 62), true);
        let (r, facts) = applied(
            state,
            Op::TrailingZeros,
            IntegerType::U64,
            unsigned,
            &[a],
            &ab[..1],
        );
        check(Op::TrailingZeros, &facts, within(r, 0, 3), true);
        for operation in [Op::RotateLeft, Op::RotateRight] {
            let (_, facts) = unsigned_row(state, operation);
            check(operation, &facts, Vec::new(), true);
        }
        let (_, facts) = applied(
            state,
            Op::ByteSwap,
            IntegerType::U64,
            unsigned,
            &[a],
            &ab[..1],
        );
        check(Op::ByteSwap, &facts, Vec::new(), true);

        let (r, facts) = applied(
            state,
            Op::AbsoluteExact,
            IntegerType::I64,
            signed,
            &[c],
            &cd[..1],
        );
        let mut expected = within(r, 0, 5);
        expected.push(Fact::Relation(ordered(c, r)));
        check(Op::AbsoluteExact, &facts, expected, true);
        let (r, facts) = applied(
            state,
            Op::AbsoluteWrap,
            IntegerType::I64,
            signed,
            &[c],
            &cd[..1],
        );
        let mut expected = within(r, 0, 5);
        expected.push(Fact::Relation(ordered(c, r)));
        check(Op::AbsoluteWrap, &facts, expected, true);
        // The background's `ineg` item: r == -a, beside its hull.
        let (r, facts) = applied(
            state,
            Op::NegateExact,
            IntegerType::I64,
            signed,
            &[c],
            &cd[..1],
        );
        check(
            Op::NegateExact,
            &facts,
            vec![holds(&[(r, 1)], Equal, &[(c, -1)], 0)],
            true,
        );
        let (r, facts) = applied(
            state,
            Op::NegateWrap,
            IntegerType::I64,
            signed,
            &[c],
            &cd[..1],
        );
        check(Op::NegateWrap, &facts, within(r, -5, 3), true);
        let (r, facts) = signed_row(state, Op::DivideExact);
        let mut expected = within(r, -5, 5);
        expected.push(when(
            vec![nonnegative(c), nonnegative(d)],
            vec![ordered(r, c)],
        ));
        check(Op::DivideExact, &facts, expected, true);
        let (r, facts) = signed_row(state, Op::RemainderExact);
        let mut expected = within(r, -3, 5);
        expected.push(when(
            vec![nonnegative(c), nonnegative(d)],
            vec![
                atom(&[], LessEqual, &[(r, 1)], 0),
                ordered(r, c),
                atom(&[(r, 1)], LessEqual, &[(d, 1)], -1),
            ],
        ));
        check(Op::RemainderExact, &facts, expected, true);
        // The background's `inot` item over a signed type: r == M + m - a.
        let (r, facts) = applied(state, Op::BitNot, IntegerType::I64, signed, &[c], &cd[..1]);
        check(
            Op::BitNot,
            &facts,
            vec![holds(&[(r, 1)], Equal, &[(c, -1)], -1)],
            true,
        );

        for operation in INTEGER_OPERATIONS {
            let (family, mode) = integer_row(operation);
            if matches!(mode, Mode::Checked | Mode::Defined) || matches!(family, Family::Compare(_))
            {
                let (_, facts) = unsigned_row(state, operation);
                check(operation, &facts, Vec::new(), true);
            }
        }
        let missing = INTEGER_OPERATIONS
            .iter()
            .filter(|operation| !covered.contains(*operation))
            .collect::<Vec<_>>();
        assert!(
            missing.is_empty(),
            "every integer row is covered: {missing:?}"
        );
    });
}

/// [OP-17] the background's items over constant divisors and conversions:
/// `%` by a constant `k` of an unsigned type rebuilds its operand from the
/// quotient, `reinterpret` of a negative value into an unsigned type adds
/// `2^K`.
#[test]
fn remainder_by_a_constant_and_reinterpret_publish_exact_relations() {
    with_row_state(|state, [a, _, c, _, _, _], [unsigned, _]| {
        let four = state
            .constant(IntegerType::U64, 4)
            .expect("a constant")
            .expect("u64 names 4");
        let (r, facts) = applied(
            state,
            IrIntegerOperation::RemainderExact,
            IntegerType::U64,
            unsigned,
            &[a, four],
            &[Some((2, 10)), Some((4, 4))],
        );
        let quotient = state
            .apply_row(
                &IrOperation::Integer {
                    operation: IrIntegerOperation::DivideExact,
                    operand_type: unsigned,
                    arguments: vec![IrValueId(0); 2],
                },
                vec![a, four],
            )
            .expect("the row applies");
        assert!(
            facts.contains(&holds(
                &[(r, 1)],
                Written::Equal,
                &[(a, 1), (quotient, -4)],
                0
            )),
            "r == a - 4 * q: {facts:?}"
        );
        let r = state
            .apply_row(
                &IrOperation::Reinterpret {
                    source_type: unsigned,
                    destination_type: unsigned,
                    value: IrValueId(0),
                },
                vec![c],
            )
            .expect("the row applies");
        let facts = reinterpret_facts(IntegerType::I64, IntegerType::U64, c, r, Some((-3, -1)));
        let modulus = 1_i128 << 64;
        assert!(
            facts.contains(&when(
                vec![atom(&[(c, 1)], Written::LessEqual, &[], -1)],
                vec![atom(&[(r, 1)], Written::Equal, &[(c, 1)], modulus)]
            )),
            "r == a + 2^64 where a <= -1: {facts:?}"
        );
        assert!(
            facts.contains(&holds(&[], Written::LessEqual, &[(r, 1)], 3 - modulus)),
            "the interval moves by 2^64: {facts:?}"
        );
    });
}

/// [OP-17] a fact whose computation does not fit i128 is not published, and
/// a row publishes nothing at a point whose facts the theory step finds
/// contradictory with no case tried, and publishes where only the whole state is
/// contradictory [STATE-1]; a branch's facts, which are no row's, are
/// published on its edges at a point contradictory either way [STATE-2].
#[test]
fn a_row_publishes_nothing_over_i128_or_at_a_contradictory_point() {
    with_row_state(|state, [a, b, _, _, _, _], [unsigned, _]| {
        let big = Some((1_i128 << 70, 1_i128 << 71));
        let (_, facts) = applied(
            state,
            IrIntegerOperation::MultiplyExact,
            IntegerType::U64,
            unsigned,
            &[a, b],
            &[big, big],
        );
        assert!(
            facts.is_empty(),
            "a product hull beyond i128 publishes nothing: {facts:?}"
        );
    });
    let items = "fn summed(a: u64, b: u64) -> r: u64 pure {\n  let s = a + b;\n  if a < b {\n    return s;\n  }\n  return a;\n}\n";
    for (whole, no_split, published) in [
        (true, true, false),
        (true, false, true),
        (false, false, true),
    ] {
        let mut derivation = Scripted::all(Outcome::Proved);
        derivation.contradictory = whole;
        derivation.no_split = Some(no_split);
        with_sources_of(items, "summed", &mut derivation, |kept, state, _| {
            let (at, result, _) = define_of(&kept.form, IrIntegerOperation::AddExact);
            let result = state.class(result).expect("a class");
            let (a, b) = (entry_of(kept, state, "a"), entry_of(kept, state, "b"));
            let facts = state.facts(next(at)).expect("facts");
            let sum = holds(&[(result, 1)], Written::Equal, &[(a, 1), (b, 1)], 0);
            assert_eq!(
                facts.contains(&sum),
                published,
                "whole {whole}, with no split {no_split}: {facts:?}"
            );
            let (yes, _) = bool_targets(&kept.form, None);
            let taken = state.facts(point(yes, 0)).expect("facts");
            assert!(
                taken.contains(&holds(&[(a, 1)], Written::Less, &[(b, 1)], 0)),
                "the branch's edge holds its fact: {taken:?}"
            );
        });
    }
}

const SUM: &str = "fn sum(a: u64, b: u64) -> r: u64 pure contract {\n  requires a <= 10_u64;\n  requires b <= 10_u64;\n} {\n  let s = a + b;\n  return s;\n}\n";

/// [OP-17] a partial row's result facts are published only where its
/// domain record's outcome is proved, an outcome judged once and kept in
/// the record's answer.
#[test]
fn a_row_publishes_only_once_its_domain_is_proved() {
    for (outcome, published) in [
        (Outcome::Proved, true),
        (
            Outcome::Open {
                undecided: Vec::new(),
            },
            false,
        ),
    ] {
        let mut derivation = Scripted::all(outcome.clone());
        with_sources_of(SUM, "sum", &mut derivation, |kept, state, sources| {
            let (at, result, _) = define_of(&kept.form, IrIntegerOperation::AddExact);
            let result = state.class(result).expect("a class");
            let (a, b) = (entry_of(kept, state, "a"), entry_of(kept, state, "b"));
            let facts = state.facts(next(at)).expect("facts");
            let sum_fact = holds(&[(result, 1)], Written::Equal, &[(a, 1), (b, 1)], 0);
            assert_eq!(
                facts.contains(&sum_fact),
                published,
                "under {outcome:?}: {facts:?}"
            );
            let judged = &answer_of(kept, sources, RecordKind::IntegerDomain).outcome;
            assert_eq!(*judged, outcome);
            if let Outcome::Open { undecided: joins } = judged {
                assert!(
                    joins.is_empty(),
                    "the test derivation leaves no join undecided"
                );
            }
        });
        let domains = derivation
            .judged
            .iter()
            .filter(|(_, goal)| {
                matches!(
                    &goal.claim,
                    Claim::Relation(Relation::Atom(
                        crate::semantic::kernel::relation::Atom::Domain(_)
                    ))
                )
            })
            .count();
        assert_eq!(domains, 1, "the domain goal is judged once");
    }
}

/// [OP-17] a result fact after "when G" is a `When` fact over the operands'
/// values, and one "for each integer j >= 0" a `Family`.
#[test]
fn when_g_is_a_when_fact_and_for_each_j_is_a_family() {
    with_row_state(|state, [a, b, _, _, _, _], [unsigned, _]| {
        let (r, facts) = applied(
            state,
            IrIntegerOperation::DivideExact,
            IntegerType::U64,
            unsigned,
            &[a, b],
            &[None, None],
        );
        let nonnegative = |value: ValueId| atom(&[(value, 1)], Written::GreaterEqual, &[], 0);
        assert!(facts.contains(&when(
            vec![nonnegative(a), nonnegative(b)],
            vec![atom(&[(r, 1)], Written::LessEqual, &[(a, 1)], 0)]
        )));
        // For each j >= 0: a - (j + 1) * b <= -1 gives r <= j.
        assert!(facts.contains(&Fact::Family {
            when: FamilySum {
                terms: vec![(a, 1, 0), (b, -1, -1)],
                constant: (1, 0),
            },
            then: FamilySum {
                terms: vec![(r, 1, 0)],
                constant: (0, -1),
            },
        }));
    });
}

/// [OP-17] a partial row's domain record is answered before the step, with
/// the positive domain atom over its operands' values.
#[test]
fn partial_rows_answer_their_domain_records_before_the_step() {
    let mut derivation = Scripted::all(Outcome::Proved);
    let mut seen = None;
    with_sources_of(SUM, "sum", &mut derivation, |kept, state, sources| {
        let (at, _, _) = define_of(&kept.form, IrIntegerOperation::AddExact);
        let (a, b) = (entry_of(kept, state, "a"), entry_of(kept, state, "b"));
        let expected = Goal::relation(domain_atom(
            "+defined",
            vec![CheckedType::Integer(IntegerType::U64)],
            &[a, b],
            true,
        ));
        assert_eq!(
            answer_of(kept, sources, RecordKind::IntegerDomain).goal,
            expected
        );
        seen = Some((at, expected));
    });
    let (at, expected) = seen.expect("the sources form");
    let (judged_at, _) = derivation
        .judged
        .iter()
        .find(|(_, goal)| *goal == expected)
        .expect("the domain goal is judged");
    assert!(
        judged_at.block == at.block && judged_at.index < at.index,
        "the record is judged before the step: {judged_at:?} and {at:?}"
    );
}

/// [OP-18] a constant operand's interval is its one value, so `*` by it
/// publishes the exact multiple.
#[test]
fn a_constant_operand_is_one_valued_interval() {
    let items = "fn triple(a: u64) -> r: u64 pure contract {\n  requires a <= 10_u64;\n} {\n  let s = a * 3_u64;\n  return s;\n}\n";
    with_sources_of(items, "triple", &mut proved(), |kept, state, _| {
        let (at, result, arguments) = define_of(&kept.form, IrIntegerOperation::MultiplyExact);
        let three = state.class(arguments[1]).expect("a class");
        assert_eq!(type_interval(state, three), Some((3, 3)));
        let result = state.class(result).expect("a class");
        let a = entry_of(kept, state, "a");
        let facts = state.facts(next(at)).expect("facts");
        assert!(
            facts.contains(&holds(&[(result, 1)], Written::Equal, &[(a, 3)], 0)),
            "r == 3 * a: {facts:?}"
        );
    });
}

/// [MSR-1, STATE-2] where it is read, a constant array's `len` is its length
/// and a window's is at most its capacity. Each is a fact of the measure's
/// cell and no other fact names the length, so it gives a join no state form
/// [STATE-4].
#[test]
fn measure_reads_state_their_cells() {
    let items = "fn sized(a: Array<u64, 4>) -> r: u64 pure {\n  let n = a.len;\n  return n;\n}\n\nfn filled(row: &Slots<u64, 4>) -> r: u64 reads(row) {\n  let n = row^.len;\n  return n;\n}\n";
    let forms = forms_of(items, &["sized", "filled"]);
    for (name, expect) in [("sized", Some(4)), ("filled", None)] {
        let form = kept(&forms, name);
        let mut state = form.state().expect("the state forms");
        form.sources(&mut state, &mut proved())
            .expect("the sources form");
        let (at, result, place) = instructions(&form.form)
            .into_iter()
            .find_map(|(at, instruction)| match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Read { result, place, .. })
                    if matches!(
                        form.form.analysis.places[place.index()].steps.last(),
                        Some(crate::ir::IrStep::Measure(CheckedMeasure::Length))
                    ) =>
                {
                    Some((at, *result, *place))
                }
                _ => None,
            })
            .expect("a measure read");
        let n = state.class(result).expect("a class");
        let facts = state.facts(next(at)).expect("facts");
        let relation = match expect {
            Some(length) => atom(&[(n, 1)], Written::Equal, &[], length),
            None => {
                let keep = form.form.analysis.places[place.index()].steps.len() - 1;
                let capacity = state.place_measure(at, place, keep, CheckedMeasure::Capacity);
                let capacity = capacity.expect("the capacity forms").expect("a capacity");
                atom(&[(n, 1)], Written::LessEqual, &[(capacity, 1)], 0)
            }
        };
        let naming = facts
            .iter()
            .filter(|fact| fact.values().contains(&n))
            .collect::<Vec<_>>();
        assert_eq!(naming, [&Fact::Measured { relation }], "{name}: {facts:?}");
    }
}

/// [REF-4] a range formed once both its formation records are proved has
/// length `hi - lo`.
#[test]
fn range_formation_states_its_length_after_its_records() {
    let items = "fn slice(a: Array<u64, 8>, i: u64, j: u64) -> r: u64 pure contract {\n  requires i <= j;\n  requires j <= 8_u64;\n} {\n  let s = &a[i..j];\n  return i;\n}\n";
    for (mut derivation, published) in [(proved(), true), (open(), false)] {
        with_sources_of(items, "slice", &mut derivation, |kept, state, _| {
            let at = instructions(&kept.form)
                .into_iter()
                .find_map(|(at, instruction)| match instruction {
                    IrInstruction::Analysis(IrAnalysisInstruction::Borrow { .. }) => Some(at),
                    _ => None,
                })
                .expect("a range borrow");
            let (i, j) = (entry_of(kept, state, "i"), entry_of(kept, state, "j"));
            let facts = state.facts(next(at)).expect("facts");
            let length = facts.iter().any(|fact| match fact {
                Fact::Relation(Relation::Atom(
                    crate::semantic::kernel::relation::Atom::Compare(compare),
                )) => {
                    compare.terms().iter().any(|(value, _)| *value == i)
                        && compare.terms().iter().any(|(value, _)| *value == j)
                        && compare.terms().len() == 3
                }
                _ => false,
            });
            assert_eq!(length, published, "len == j - i: {facts:?}");
        });
    }
}

/// [REF-4, OWN-7, STATE-3] a range's `len` is the difference of the
/// endpoints its formation captured, so a call that writes through the
/// range leaves it the value it had before the call, while the element the
/// call writes is a value of its own.
#[test]
fn a_call_that_writes_through_a_range_keeps_its_length_and_renews_its_elements() {
    let items = "fn fill(destination: &[u64]) -> r: unit writes(destination) contract {\n  requires 1_u64 <= destination^.len;\n} {\n  set destination^[0_u64] = 7_u64;\n  return unit;\n}\n\nfn caller() -> r: u64 pure {\n  let a = array_filled::<u64, 8>(value: 1_u64);\n  let window = &a[2_u64..6_u64];\n  fill(destination: window);\n  let n = window^.len;\n  let x = window^[0_u64];\n  return x;\n}\n";
    with_sources_of(items, "caller", &mut proved(), |kept, state, _| {
        let found = instructions(&kept.form);
        let borrow = found
            .iter()
            .find_map(|(at, instruction)| match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Borrow { .. }) => Some(*at),
                _ => None,
            })
            .expect("a range borrow");
        let call = found
            .iter()
            .find_map(|(at, instruction)| match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Call { .. })
                    if at.block == borrow.block && at.index > borrow.index =>
                {
                    Some(*at)
                }
                _ => None,
            })
            .expect("the call of fill after the borrow");
        // The body's one measure read, `window^.len`, and its one element
        // read, `window^[0_u64]`, each by the last step of its place.
        let read = |last: &dyn Fn(&crate::ir::IrStep) -> bool| {
            found
                .iter()
                .find_map(|(at, instruction)| match instruction {
                    IrInstruction::Analysis(IrAnalysisInstruction::Read {
                        result, place, ..
                    }) if kept.form.analysis.places[place.index()]
                        .steps
                        .last()
                        .is_some_and(last) =>
                    {
                        Some((*at, *result, *place))
                    }
                    _ => None,
                })
                .expect("the read")
        };
        let steps =
            |place: crate::ir::IrPlaceId| kept.form.analysis.places[place.index()].steps.len();

        let (length_at, length, place) =
            read(&|step| matches!(step, crate::ir::IrStep::Measure(CheckedMeasure::Length)));
        let (root, mut path) = state
            .place_path(length_at, place, steps(place) - 1)
            .expect("the place resolves")
            .expect("window names one place");
        path.push(Step::Measure(CheckedMeasure::Length));
        assert!(
            matches!(
                path.as_slice(),
                [Step::Range { .. }, Step::Measure(CheckedMeasure::Length)]
            ),
            "{path:?}"
        );
        let before = state
            .value_at(call, root, &path)
            .expect("a value")
            .expect("a's length before the call");
        let after = state
            .value_at(length_at, root, &path)
            .expect("a value")
            .expect("a's length after the call");
        assert_eq!(after, before, "the call keeps the range's len");
        let formed = found
            .iter()
            .find_map(|(at, instruction)| match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Borrow { result, .. })
                    if *at == borrow =>
                {
                    Some(*result)
                }
                _ => None,
            })
            .expect("the range borrow's result");
        let own = state
            .reference_measure(formed, CheckedMeasure::Length)
            .expect("a value")
            .expect("a range reference has its own len");
        assert_eq!(
            state.class(length).expect("a class"),
            own,
            "window^.len reads the reference's own len"
        );

        let (element_at, element, place) =
            read(&|step| matches!(step, crate::ir::IrStep::Index { .. }));
        let (root, path) = state
            .place_path(element_at, place, steps(place))
            .expect("the place resolves")
            .expect("window names one place");
        let old = state
            .value_at(call, root, &path)
            .expect("a value")
            .expect("the element before the call");
        assert_ne!(
            state.class(element).expect("a class"),
            old,
            "the element the call writes is new"
        );
    });
}

/// [CONST-2] a read of a named constant lies between the least and
/// greatest integer it holds there.
#[test]
fn constant_reads_lie_in_the_declarations_range() {
    let items = "const table: Array<u8, 3> =[4_u8, 9_u8, 7_u8];\n\nfn look(i: u64) -> r: u8 pure contract {\n  requires i < 3_u64;\n} {\n  let x = table[i];\n  return x;\n}\n";
    with_sources_of(items, "look", &mut proved(), |kept, state, _| {
        let (at, result) = instructions(&kept.form)
            .into_iter()
            .find_map(|(at, instruction)| match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Read { result, place, .. })
                    if matches!(
                        kept.form.analysis.roots
                            [kept.form.analysis.places[place.index()].base.index()]
                        .key,
                        IrRootKey::Storage(CheckedPlaceRoot::Constant(_))
                    ) =>
                {
                    Some((at, *result))
                }
                _ => None,
            })
            .expect("a read of the constant");
        let x = state.class(result).expect("a class");
        let facts = state.facts(next(at)).expect("facts");
        assert!(
            facts.contains(&holds(&[], Written::LessEqual, &[(x, 1)], -4)),
            "4 <= x: {facts:?}"
        );
        assert!(
            facts.contains(&holds(&[(x, 1)], Written::LessEqual, &[], 9)),
            "x <= 9: {facts:?}"
        );
    });
}

/// The `Bool` match ending `block`'s targets, by tag.
fn bool_targets(form: &IrFunction, scrutinee: Option<IrValueId>) -> (usize, usize) {
    form.blocks
        .iter()
        .find_map(|block| match &block.terminator {
            IrTerminator::Match {
                scrutinee: tested,
                enum_type: crate::ir::IrEnumType::Bool,
                targets,
            } if scrutinee.is_none_or(|scrutinee| scrutinee == *tested) => {
                let target = |tag| {
                    targets
                        .iter()
                        .find(|target| target.tag() == tag)
                        .map(|target| target.block().index())
                };
                Some((target(1)?, target(0)?))
            }
            _ => None,
        })
        .expect("a Bool match")
}

/// [STATE-2] a branch condition holds on its true edge and its negation on
/// its false edge.
#[test]
fn a_branch_condition_holds_on_its_true_edge_and_its_negation_on_the_false() {
    let items = "fn smaller(a: u64, b: u64) -> r: u64 pure {\n  if a < b {\n    return a;\n  }\n  return b;\n}\n";
    with_sources_of(items, "smaller", &mut proved(), |kept, state, _| {
        let (yes, no) = bool_targets(&kept.form, None);
        let (a, b) = (entry_of(kept, state, "a"), entry_of(kept, state, "b"));
        let taken = state.facts(point(yes, 0)).expect("facts");
        let skipped = state.facts(point(no, 0)).expect("facts");
        let less = holds(&[(a, 1)], Written::Less, &[(b, 1)], 0);
        let not_less = holds(&[(a, 1)], Written::GreaterEqual, &[(b, 1)], 0);
        assert!(
            taken.contains(&less) && !taken.contains(&not_less),
            "{taken:?}"
        );
        assert!(
            skipped.contains(&not_less) && !skipped.contains(&less),
            "{skipped:?}"
        );
    });
}

/// [STATE-2] an edge's facts enter only through their arm: a counted
/// loop's exit fact is guarded where a `break` also reaches the exit; a
/// checked row's `Ok` edge holds the exact row's domain and the payload's
/// value.
#[test]
fn an_exit_edge_fact_is_guarded_where_a_break_also_arrives() {
    let items = "fn early(n: u64) -> r: u64 pure {\n  for @each (i in 0_u64..n) {\n    if i == 5_u64 {\n      break @each;\n    }\n  }\n  return n;\n}\n\nfn add(a: u64, b: u64) -> r: u64 pure {\n  let s = match a +checked b {\n    Ok(value: w) => {\n      give w;\n    }\n    Err(error: e) => {\n      give 0_u64;\n    }\n  }\n  return s;\n}\n";
    let forms = forms_of(items, &["early", "add"]);
    let form = kept(&forms, "early");
    let mut state = form.state().expect("the state forms");
    form.sources(&mut state, &mut proved())
        .expect("the sources form");
    let (_, test, arguments) = define_of(&form.form, IrIntegerOperation::Less);
    let (_, exit) = bool_targets(&form.form, Some(test));
    let binder = state.class(arguments[0]).expect("a class");
    let n = entry_of(form, &mut state, "n");
    let left = holds(&[(binder, 1)], Written::GreaterEqual, &[(n, 1)], 0);
    // The exit edge's own target holds the fact plainly; the block the
    // loop's exit and the `break` both reach holds it guarded.
    let facts = state.facts(point(exit, 0)).expect("facts");
    assert!(
        facts.contains(&left),
        "the exit edge holds its fact: {facts:?}"
    );
    let after = (0..form.form.blocks.len())
        .map(block_id)
        .find(|block| !state.is_header(*block) && state.arm_sources(*block).len() == 2)
        .expect("the block the exit and the break reach");
    let facts = state.facts(point(after.index(), 0)).expect("facts");
    assert!(
        facts
            .iter()
            .any(|fact| matches!(fact, Fact::Guarded { fact, .. } if **fact == left)),
        "the exit fact is guarded by the break's arm: {facts:?}"
    );
    assert!(
        !facts.contains(&left),
        "the exit fact is not plain: {facts:?}"
    );

    let form = kept(&forms, "add");
    let mut state = form.state().expect("the state forms");
    form.sources(&mut state, &mut proved())
        .expect("the sources form");
    let (_, result, _) = define_of(&form.form, IrIntegerOperation::AddChecked);
    let value = state.class(result).expect("a class");
    let ty = state.type_of(value).expect("a type");
    let ok = state.variant_tag(ty, "Ok").expect("an Ok variant");
    let target = form
        .form
        .blocks
        .iter()
        .find_map(|block| match &block.terminator {
            IrTerminator::Match {
                scrutinee, targets, ..
            } if *scrutinee == result => targets
                .iter()
                .find(|target| target.tag() == ok)
                .map(|target| target.block().index()),
            _ => None,
        })
        .expect("the Ok edge");
    let (a, b) = (
        entry_of(form, &mut state, "a"),
        entry_of(form, &mut state, "b"),
    );
    let facts = state.facts(point(target, 0)).expect("facts");
    let domain = Fact::Relation(domain_atom(
        "+defined",
        vec![CheckedType::Integer(IntegerType::U64)],
        &[a, b],
        true,
    ));
    assert!(
        holds_somehow(&facts, &domain),
        "the Ok edge holds the domain: {facts:?}"
    );
}

/// [STATE-5] a counted loop's binder is at least its lower endpoint at the
/// header, and at most its upper where the lower is at most the upper on
/// entry.
#[test]
fn counted_binder_header_facts() {
    let items = "fn span(lo: u64, hi: u64) -> r: u64 pure contract {\n  requires lo <= hi;\n} {\n  let total = 0_u64;\n  for @each (i in lo..hi) {\n    set total = i;\n  }\n  return total;\n}\n";
    for (mut derivation, upper) in [(proved(), true), (open(), false)] {
        with_sources_of(items, "span", &mut derivation, |kept, state, _| {
            let (at, _, arguments) = define_of(&kept.form, IrIntegerOperation::Less);
            let binder = state.class(arguments[0]).expect("a class");
            let (lo, hi) = (entry_of(kept, state, "lo"), entry_of(kept, state, "hi"));
            let facts = state.facts(at).expect("facts");
            assert!(
                facts.contains(&holds(&[(lo, 1)], Written::LessEqual, &[(binder, 1)], 0)),
                "lo <= i: {facts:?}"
            );
            assert_eq!(
                facts.contains(&holds(&[(binder, 1)], Written::LessEqual, &[(hi, 1)], 0)),
                upper,
                "i <= hi: {facts:?}"
            );
        });
    }
}

/// [REL-3] a function's requirements hold from its entry, in written order.
#[test]
fn entry_requirements_are_facts_in_written_order() {
    let items = "fn ordered(a: u64, b: u64) -> r: u64 pure contract {\n  requires a < 10_u64;\n  requires b < a;\n} {\n  return a;\n}\n";
    with_sources_of(items, "ordered", &mut proved(), |kept, state, _| {
        let (a, b) = (entry_of(kept, state, "a"), entry_of(kept, state, "b"));
        let facts = state.facts(return_point(&kept.form)).expect("facts");
        let first = facts
            .iter()
            .position(|fact| *fact == holds(&[(a, 1)], Written::Less, &[], 10))
            .expect("a < 10 holds");
        let second = facts
            .iter()
            .position(|fact| *fact == holds(&[(b, 1)], Written::Less, &[(a, 1)], 0))
            .expect("b < a holds");
        assert!(first < second, "in written order: {facts:?}");
    });
}

const NEED: &str = "fn need(x: u64) -> r: u64 pure contract {\n  requires x < 10_u64;\n} {\n  return x;\n}\n\nfn caller(a: u64) -> r: u64 pure contract {\n  requires a < 5_u64;\n} {\n  let y = a + 1_u64;\n  let z = need(x: y);\n  return z;\n}\n";

/// [REL-3] a call's requirement record is answered with the callee's
/// requirement over the arguments' values before the call.
#[test]
fn a_call_requirement_record_is_answered_with_the_arguments_values() {
    with_sources_of(NEED, "caller", &mut proved(), |kept, state, sources| {
        let (_, sum, _) = define_of(&kept.form, IrIntegerOperation::AddExact);
        let y = state.class(sum).expect("a class");
        let answer = answer_of(kept, sources, RecordKind::CallRequirement);
        assert_eq!(
            answer.goal,
            Goal::relation(atom(&[(y, 1)], Written::Less, &[], 10))
        );
        assert_eq!(answer.outcome, Outcome::Proved);
    });
}

/// [CALL-6] after a call, an entry read names the argument's value before
/// it, an exit read of a written referent its new version, the result
/// binder the result, and a routed postcondition holds where the result
/// holds its variant.
#[test]
fn a_calls_postconditions_hold_on_its_new_versions() {
    let items = "fn bump(cell: &Inner, k: u64) -> r: u64 writes(cell) contract {\n  ensures cell^.x == k;\n  ensures r == entry(cell)^.x;\n} {\n  let old = cell^.x;\n  set cell^.x = k;\n  return old;\n}\n\nfn bounded() -> s: Slot pure contract {\n  ensures when Full(value: v): v <= 5_u64;\n} {\n  return Slot::Full(value: 3_u64);\n}\n\nfn user(seed: u64) -> r: u64 pure {\n  let s = Inner(x: seed);\n  let got = bump(cell: &s, k: 7_u64);\n  let o = bounded();\n  return got;\n}\n";
    with_sources_of(items, "user", &mut proved(), |kept, state, _| {
        let calls = instructions(&kept.form)
            .into_iter()
            .filter_map(|(at, instruction)| match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Call { result, call }) => {
                    Some((at, *result, call))
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        let [(bump_at, got, bump), (bounded_at, o, _)] = calls.as_slice() else {
            panic!("two calls: {calls:?}");
        };
        let seed = entry_of(kept, state, "seed");
        let got = state.class(*got).expect("a class");
        let k = state.class(bump.arguments[1].value).expect("a class");
        let s_root = root(
            &kept.form,
            IrRootKey::Storage(CheckedPlaceRoot::Binding(
                match &kept.function.body.as_ref().expect("a body")[0] {
                    crate::semantic::model::CheckedStatement::Let { binding, .. } => *binding,
                    other => panic!("a let: {other:?}"),
                },
            )),
        );
        let after = next(*bump_at);
        let new_x = state
            .value_at(after, s_root, &[Step::Field(0)])
            .expect("a value")
            .expect("s.x holds a value");
        let facts = state.facts(after).expect("facts");
        assert!(
            facts.contains(&holds(&[(new_x, 1)], Written::Equal, &[(k, 1)], 0)),
            "s.x == k: {facts:?}"
        );
        assert!(
            facts.contains(&holds(&[(got, 1)], Written::Equal, &[(seed, 1)], 0)),
            "r == entry x: {facts:?}"
        );
        let o = state.class(*o).expect("a class");
        let ty = state.type_of(o).expect("a type");
        let full = state.variant_tag(ty, "Full").expect("a Full variant");
        let payload = state
            .sub(
                o,
                vec![Step::Payload {
                    variant: full,
                    field: 0,
                }],
            )
            .expect("a payload");
        let facts = state.facts(next(*bounded_at)).expect("facts");
        let routed = Fact::When {
            guard: Box::new(Fact::Selection {
                value: o,
                selected: Selected::Tag(full),
            }),
            fact: Box::new(holds(&[(payload, 1)], Written::LessEqual, &[], 5)),
        };
        assert!(
            facts.contains(&routed),
            "the routed postcondition: {facts:?}"
        );
        assert!(
            !facts.contains(&holds(&[(payload, 1)], Written::LessEqual, &[], 5)),
            "not unconditionally: {facts:?}"
        );
    });
}

/// [REL-3, CALL-6, REL-6] a function that writes a result list names its
/// result at ordinal k as field k of the value it returns: each clause is
/// owed of that field at the exits, a routed one of its variant field where
/// that result holds the variant, and after a call each holds of the call's
/// fields.
#[test]
fn a_result_lists_clauses_read_each_ordinal() {
    let items = "fn split(w: u64) -> (head: Inner, tail: Slot) pure contract {\n  requires w <= 9_u64;\n  ensures head.x <= 9_u64;\n  ensures when Full(value: v): v <= 9_u64;\n} {\n  let head = Inner(x: w);\n  let tail = Slot::Full(value: w);\n  return head, tail;\n}\n\nfn user(seed: u64) -> r: u64 pure contract {\n  requires seed <= 9_u64;\n} {\n  let (h, t) = split(w: seed);\n  return h.x;\n}\n";
    let forms = forms_of(items, &["split", "user"]);
    let form = kept(&forms, "split");
    let mut state = form.state().expect("the state forms");
    let sources = form
        .sources(&mut state, &mut proved())
        .expect("the sources form");
    let w = entry_of(form, &mut state, "w");
    let bound = Goal::relation(atom(&[(w, 1)], Written::LessEqual, &[], 9));
    for (record, entry) in form.function.obligations.iter().enumerate() {
        if !matches!(entry.subject, ObligationSubject::Postcondition { .. }) {
            continue;
        }
        let Slot::Exits(exits) = &sources.answers[record] else {
            panic!("exits: {:?}", sources.answers[record]);
        };
        let [ExitAnswer::Judged { answer, .. }] = exits.as_slice() else {
            panic!("one judged exit: {exits:?}");
        };
        assert_eq!(
            answer.goal.claim, bound.claim,
            "each clause reads its own result's field"
        );
    }
    assert!(sources.unanswered.is_empty(), "{:?}", sources.unanswered);

    let form = kept(&forms, "user");
    let mut state = form.state().expect("the state forms");
    form.sources(&mut state, &mut proved())
        .expect("the sources form");
    let (at, result) = instructions(&form.form)
        .into_iter()
        .find_map(|(at, instruction)| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Call { result, .. }) => {
                Some((at, *result))
            }
            _ => None,
        })
        .expect("the call");
    let results = state.class(result).expect("a class");
    let head_x = state
        .sub(results, vec![Step::Field(0), Step::Field(0)])
        .expect("head's x");
    let tail = state.sub(results, vec![Step::Field(1)]).expect("tail");
    let ty = state.type_of(tail).expect("a type");
    let full = state.variant_tag(ty, "Full").expect("a Full variant");
    let payload = state
        .sub(
            tail,
            vec![Step::Payload {
                variant: full,
                field: 0,
            }],
        )
        .expect("a payload");
    let facts = state.facts(next(at)).expect("facts");
    assert!(
        facts.contains(&holds(&[(head_x, 1)], Written::LessEqual, &[], 9)),
        "head.x <= 9: {facts:?}"
    );
    let routed = Fact::When {
        guard: Box::new(Fact::Selection {
            value: tail,
            selected: Selected::Tag(full),
        }),
        fact: Box::new(holds(&[(payload, 1)], Written::LessEqual, &[], 9)),
    };
    assert!(
        facts.contains(&routed),
        "the routed clause, on the tail: {facts:?}"
    );
}

/// [STATE-2, REL-6] Halo's `exchange`: the requirement on `saved`'s length
/// is a fact on the length's entry value, and the exit goal on `active`'s
/// length names that same value, which `swap` moved there; the length fact
/// follows the value.
#[test]
fn an_exchange_exit_goal_names_the_value_the_entry_fact_bounds() {
    let items = "fn exchange(active: &Box<Slots<u64>>, saved: &Box<Slots<u64>>) -> r: unit writes(active), writes(saved) contract {\n  requires saved^.inner.len >= 256_u64;\n  ensures active^.inner.len >= 256_u64;\n} {\n  swap(first: active, second: saved);\n  return unit;\n}\n";
    with_sources_of(items, "exchange", &mut proved(), |kept, state, sources| {
        let swap = instructions(&kept.form)
            .into_iter()
            .find_map(|(at, instruction)| {
                matches!(
                    instruction,
                    IrInstruction::Analysis(IrAnalysisInstruction::Call { .. })
                )
                .then_some(at)
            })
            .expect("the swap");
        let length = [Step::Deref, Step::Measure(CheckedMeasure::Length)];
        let saved = state
            .value_at(swap, storage_root(kept, "saved"), &length)
            .expect("a value")
            .expect("saved's length holds a value");
        let record = kept
            .function
            .obligations
            .iter()
            .position(|record| matches!(record.subject, ObligationSubject::Postcondition { .. }))
            .expect("a postcondition record");
        let Slot::Exits(exits) = &sources.answers[record] else {
            panic!("exits: {:?}", sources.answers[record]);
        };
        let [
            ExitAnswer::Judged {
                point: exit,
                answer,
                ..
            },
        ] = exits.as_slice()
        else {
            panic!("one judged exit: {exits:?}");
        };
        let Claim::Relation(goal) = &answer.goal.claim else {
            panic!("a relation: {:?}", answer.goal);
        };
        let mut named = Vec::new();
        crate::semantic::kernel::state::facts::relation_keys(goal, &mut named);
        assert_eq!(
            named,
            vec![saved],
            "the exit goal names saved's entry length: {goal:?}"
        );
        let facts = state.facts(*exit).expect("facts");
        assert!(
            facts.contains(&Fact::Relation(goal.clone())),
            "the entry requirement is that fact on that value: {facts:?}"
        );
    });
}

/// [STATE-1, OP-11] `place_back` then `take_back` hands over the placed
/// value, and the window's length returns to what it was.
#[test]
fn place_back_then_take_back() {
    let items = "fn cycle(row: &Slots<u64, 4>, x: u64) -> r: u64 writes(row) contract {\n  requires row^.len < 4_u64;\n} {\n  place_back(window: row, value: x);\n  let t = take_back(window: row);\n  return t;\n}\n";
    with_sources_of(items, "cycle", &mut proved(), |kept, state, _| {
        let calls = instructions(&kept.form)
            .into_iter()
            .filter_map(|(at, instruction)| match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Call { result, call }) => {
                    Some((at, *result, call))
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        let [(placed_at, _, place), (taken_at, taken, _)] = calls.as_slice() else {
            panic!("two calls: {calls:?}");
        };
        let x = state.class(place.arguments[1].value).expect("a class");
        let taken = state.class(*taken).expect("a class");
        let handed = match state.node(taken) {
            Node::Cond { then, .. } => *then,
            _ => taken,
        };
        assert_eq!(
            handed,
            x,
            "take_back hands over the placed value: {:?}",
            state.node(taken)
        );
        let (window_root, window) = state
            .window(place, 0)
            .expect("a window")
            .expect("one place");
        let mut length = window;
        length.push(Step::Measure(CheckedMeasure::Length));
        let before = state
            .value_at(*placed_at, window_root, &length)
            .expect("a value");
        let between = state
            .value_at(next(*placed_at), window_root, &length)
            .expect("a value");
        let after = state
            .value_at(next(*taken_at), window_root, &length)
            .expect("a value");
        let (Some(before), Some(between), Some(after)) = (before, between, after) else {
            panic!("the lengths have values");
        };
        // Each call writes the length, so it is a new value there, which
        // the callee's `ensures` relates to the length before the call.
        let facts = state.facts(next(*placed_at)).expect("facts");
        assert!(
            facts.contains(&holds(&[(between, 1)], Written::Equal, &[(before, 1)], 1)),
            "place_back's length is one more: {facts:?}"
        );
        let facts = state.facts(next(*taken_at)).expect("facts");
        assert!(
            facts.contains(&holds(&[(after, 1)], Written::Equal, &[(between, 1)], -1)),
            "take_back's length is one less: {facts:?}"
        );
    });
}

const EXITS: &str = "fn capped(a: u64) -> r: u64 pure contract {\n  ensures r <= 10_u64;\n} {\n  if a < 5_u64 {\n    return a;\n  }\n  return 7_u64;\n}\n\nfn pick(a: u64) -> s: Slot pure contract {\n  ensures when Full(value: v): v <= 9_u64;\n} {\n  if a < 9_u64 {\n    return Slot::Full(value: a);\n  }\n  return Slot::Empty();\n}\n\nfn never() -> s: Slot pure contract {\n  ensures when Full(value: v): v <= 9_u64;\n} {\n  return Slot::Empty();\n}\n";

/// The source path of the instruction at `at`.
fn origin_path(form: &IrFunction, at: Point) -> Vec<u32> {
    let node = form.blocks[at.block.index()].origins[at.index].node;
    form.analysis.nodes[node.index()].components().to_vec()
}

/// [REL-6] a postcondition record is answered at each exit, in source
/// order, two exits with different outcomes keeping both; an exit that
/// returns another variant than the route's is not selected, and a clause
/// no exit selects is listed.
#[test]
fn postcondition_records_are_answered_at_each_exit() {
    let forms = forms_of(EXITS, &["capped", "pick", "never"]);
    let exits_of = |name: &str, outcomes: Vec<Outcome>| {
        let form = kept(&forms, name);
        let mut state = form.state().expect("the state forms");
        let mut outcomes = outcomes.into_iter();
        let mut derivation = Scripted {
            outcome: Box::new(move |_: &Goal| outcomes.next().unwrap_or(Outcome::Proved)),
            ..Scripted::all(Outcome::Proved)
        };
        let sources = form
            .sources(&mut state, &mut derivation)
            .expect("the sources form");
        let record = form
            .function
            .obligations
            .iter()
            .position(|record| matches!(record.subject, ObligationSubject::Postcondition { .. }))
            .expect("a postcondition record");
        (form, sources, record)
    };
    let (form, sources, record) = exits_of("capped", vec![Outcome::Proved, Outcome::Refuted]);
    let Slot::Exits(exits) = &sources.answers[record] else {
        panic!("exits: {:?}", sources.answers[record]);
    };
    let outcomes = exits
        .iter()
        .map(|exit| match exit {
            ExitAnswer::Judged { answer, .. } => answer.outcome.clone(),
            ExitAnswer::NotSelected { .. } => {
                panic!("an unrouted clause is selected at every exit")
            }
        })
        .collect::<Vec<_>>();
    assert_eq!(outcomes.len(), 2, "one answer per exit");
    assert!(
        outcomes.contains(&Outcome::Proved) && outcomes.contains(&Outcome::Refuted),
        "{outcomes:?}"
    );
    assert!(
        origin_path(&form.form, exits[0].point()) < origin_path(&form.form, exits[1].point()),
        "in source order"
    );
    let (_, sources, record) = exits_of("pick", Vec::new());
    let Slot::Exits(exits) = &sources.answers[record] else {
        panic!("exits: {:?}", sources.answers[record]);
    };
    assert!(
        matches!(
            exits.as_slice(),
            [ExitAnswer::Judged { .. }, ExitAnswer::NotSelected { .. }]
        ),
        "{exits:?}"
    );
    let (_, sources, record) = exits_of("never", Vec::new());
    assert_eq!(
        sources.unselected,
        vec![u32::try_from(record).expect("a record number")]
    );
}

/// [REF-4, DIAG-1] Reporting an open bound on a captured length must
/// not look for a length on the element type of the range.
#[test]
fn an_open_bound_can_name_the_length_of_a_range_of_structs() {
    let items = "fn index(a: Array<Inner, 4>, b: Array<u64, 4>) -> r: u64 pure {
  let part = &a[0_u64..2_u64];
  return b[part^.len];
}
";
    with_sources_of(items, "index", &mut open(), |form, _, sources| {
        let bound = answer_of(form, sources, RecordKind::Bounds);
        assert!(matches!(bound.outcome, Outcome::Open { .. }), "{bound:?}");
    });
}

/// [OP-4, REF-4] a subscript's bounds record and a range formation's two
/// records are answered over the place's values.
#[test]
fn bounds_and_range_formation_records_are_answered() {
    let items = "fn index(a: Array<u64, 4>, i: u64) -> r: u64 pure contract {\n  requires i < 4_u64;\n} {\n  let x = a[i];\n  return x;\n}\n\nfn slice(a: Array<u64, 8>, i: u64, j: u64) -> r: u64 pure contract {\n  requires i <= j;\n  requires j <= 8_u64;\n} {\n  let s = &a[i..j];\n  return i;\n}\n";
    let forms = forms_of(items, &["index", "slice"]);
    let form = kept(&forms, "index");
    let mut state = form.state().expect("the state forms");
    let mut derivation = Scripted::all(Outcome::Proved);
    let sources = form
        .sources(&mut state, &mut derivation)
        .expect("the sources form");
    let i = entry_of(form, &mut state, "i");
    let answer = answer_of(form, &sources, RecordKind::Bounds);
    let (at, _) = derivation
        .judged
        .iter()
        .find(|(_, goal)| *goal == answer.goal)
        .expect("judged");
    let length = state
        .value_at(
            *at,
            storage_root(form, "a"),
            &[Step::Measure(CheckedMeasure::Length)],
        )
        .expect("a value")
        .expect("a.len holds a value");
    assert_eq!(
        answer.goal,
        Goal::relation(atom(&[(i, 1)], Written::Less, &[(length, 1)], 0))
    );

    let form = kept(&forms, "slice");
    let mut state = form.state().expect("the state forms");
    let mut derivation = Scripted::all(Outcome::Proved);
    let sources = form
        .sources(&mut state, &mut derivation)
        .expect("the sources form");
    let (i, j) = (
        entry_of(form, &mut state, "i"),
        entry_of(form, &mut state, "j"),
    );
    let low = answer_of(form, &sources, RecordKind::RangeFormation(0));
    assert_eq!(
        low.goal,
        Goal::relation(atom(&[(i, 1)], Written::LessEqual, &[(j, 1)], 0))
    );
    let high = answer_of(form, &sources, RecordKind::RangeFormation(1));
    let (at, _) = derivation
        .judged
        .iter()
        .find(|(_, goal)| *goal == high.goal)
        .expect("judged");
    let length = state
        .value_at(
            *at,
            storage_root(form, "a"),
            &[Step::Measure(CheckedMeasure::Length)],
        )
        .expect("a value")
        .expect("a.len holds a value");
    assert_eq!(
        high.goal,
        Goal::relation(atom(&[(j, 1)], Written::LessEqual, &[(length, 1)], 0))
    );
}

/// [DIAG-2] each record has one key from its rule, site and subject: a
/// subscript's `OP-4` at its site, a call requirement's callee and clause,
/// a postcondition's block and ordinal, shared by its exits.
#[test]
fn keys_follow_the_goal_s_key() {
    let items = format!(
        "{NEED}\nfn index(a: Array<u64, 4>, i: u64) -> r: u64 pure contract {{\n  requires i < 4_u64;\n}} {{\n  let x = a[i];\n  return x;\n}}\n\n{EXITS}"
    );
    let forms = forms_of(&items, &["caller", "index", "capped"]);
    for name in ["caller", "index", "capped"] {
        let form = kept(&forms, name);
        let mut state = form.state().expect("the state forms");
        let sources = form
            .sources(&mut state, &mut proved())
            .expect("the sources form");
        assert_eq!(sources.keys.len(), form.function.obligations.len());
        for (key, record) in sources.keys.iter().zip(&form.function.obligations) {
            assert_eq!(
                (key.module.as_str(), key.function.as_str()),
                (form.names.module.as_str(), name)
            );
            match &record.subject {
                ObligationSubject::Source { conjunct, .. }
                    if super::obligations::kind(&form.function, record) == RecordKind::Bounds =>
                {
                    assert_eq!((key.role.as_str(), key.n), ("OP-4", u32::from(*conjunct)));
                    assert_eq!(key.node, path_text(&record.site));
                }
                ObligationSubject::CallRequirement {
                    requires_clause,
                    subject: None,
                    ..
                } => {
                    assert_eq!(
                        key.role,
                        format!("requires:need:{}", path_text(requires_clause))
                    );
                    assert_eq!(
                        (key.node.as_str(), key.n),
                        (path_text(&record.site).as_str(), 0)
                    );
                }
                ObligationSubject::Postcondition { relation_ordinal } => {
                    let block = &form.function.postconditions[*relation_ordinal as usize]
                        .selector
                        .block;
                    assert_eq!((key.role.as_str(), key.n), ("ensures", *relation_ordinal));
                    assert_eq!(key.node, path_text(block));
                }
                _ => {}
            }
        }
        for (position, key) in sources.keys.iter().enumerate() {
            assert!(
                !sources.keys[position + 1..].contains(key),
                "two obligations share {key:?}"
            );
        }
    }
}

const PAIR: &str = "fn need2(x: u64, y: u64) -> r: u64 pure contract {\n  define low = x < 10_u64;\n  define high = y < 10_u64;\n  requires band(low, high);\n} {\n  return x;\n}\n\nfn pair(a: u64, b: u64) -> r: u64 pure contract {\n  requires a < 5_u64;\n  requires b < 5_u64;\n} {\n  let z = need2(x: a, y: b);\n  return z;\n}\n";

/// [DIAG-1, DIAG-5, DER-2, REL-6] payloads spell values as written: an
/// operation by its source text, an overwritten binding's earlier value
/// described in words, a call's new content by the read that names it, a
/// constant as a literal of its type; the disposition is refuted, unproved
/// or over the ceiling the derivation names, and repairs follow it; a
/// contract's payload names its clause, its instance and its first atom not
/// derived.
#[test]
fn payloads_spell_values_as_written() {
    for outcome in [
        Outcome::Open {
            undecided: Vec::new(),
        },
        Outcome::OverCeiling(Ceiling::Atoms),
        Outcome::OverCeiling(Ceiling::Instances),
        Outcome::Refuted,
    ] {
        with_sources_of(
            SUM,
            "sum",
            &mut Scripted::all(outcome.clone()),
            |kept, _, sources| {
                let payload = answer_of(kept, sources, RecordKind::IntegerDomain)
                    .payload
                    .clone()
                    .expect("an unproved goal has a payload");
                assert_eq!(payload.rule, "OP-17");
                assert_eq!(payload.construct, "a + b");
                assert_eq!(payload.obligation, "a +defined b");
                assert_eq!(payload.clause, None, "a row's goal is no contract's clause");
                assert_eq!(
                    (payload.instance.clone(), payload.first_not_derived.clone()),
                    (None, None),
                    "OP-17 names neither"
                );
                match outcome {
                    Outcome::Refuted => {
                        assert_eq!(payload.disposition, Disposition::Refuted);
                        assert_eq!(
                            payload.repairs,
                            vec![words::change_what_reaches("a + b", "a +defined b")]
                        );
                    }
                    Outcome::OverCeiling(ceiling) => {
                        assert_eq!(payload.disposition, Disposition::OverCeiling(ceiling));
                        // Every unproved route adds a fact, which keeps the
                        // problem over the ceiling; the one route moves the
                        // computation out.
                        assert_eq!(
                            payload.repairs,
                            vec![words::move_computation_out("a + b", "a +defined b")]
                        );
                    }
                    _ => {
                        assert_eq!(payload.disposition, Disposition::Unproved);
                        assert!(
                            payload
                                .repairs
                                .contains(&words::add_requirement("a +defined b")),
                            "{:?}",
                            payload.repairs
                        );
                        assert!(
                            payload.repairs.contains(&words::add_guard(
                                "a + b",
                                "a +defined b",
                                "a +defined b"
                            )),
                            "{:?}",
                            payload.repairs
                        );
                    }
                }
                for text in std::iter::once(&payload.obligation).chain(&payload.repairs) {
                    assert!(
                        !text.contains('?') && !text.contains("ValueId") && !text.contains("Node"),
                        "spelled as written: {text}"
                    );
                }
            },
        );
    }
    let items = "fn touch(value: &Inner) -> result: unit writes(value.x) {\n  set value^.x = 7_u64;\n  return unit;\n}\n\nfn stale(c: &Inner) -> r: u64 writes(c) {\n  let v = c^.x;\n  set c^.x = 5_u64;\n  set v = 6_u64;\n  return v;\n}\n\nfn renewed(c: &Inner) -> r: u64 writes(c) {\n  touch(value: c);\n  let v = c^.x;\n  return v;\n}\n";
    let forms = forms_of(items, &["stale", "renewed"]);
    for (name, after_write, spelled) in [
        ("stale", false, "c^.x".to_owned()),
        (
            "stale",
            true,
            described("the value c^.x held before a later write"),
        ),
        ("renewed", false, "c^.x".to_owned()),
    ] {
        let form = kept(&forms, name);
        let mut state = form.state().expect("the state forms");
        let reads = instructions(&form.form)
            .into_iter()
            .filter_map(|(at, instruction)| match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Read { result, .. }) => {
                    Some((at, *result))
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        let (read_at, read) = reads
            .into_iter()
            .find(|(at, _)| {
                let node = form.form.blocks[at.block.index()].origins[at.index].node;
                form.names.nodes[node.index()].as_deref() == Some("c^.x")
            })
            .expect("a read of c^.x");
        let value = state.class(read).expect("a class");
        // At the return of `stale`, `c^.x` and `v` were both written after
        // the read, so no place holds the value it gave.
        let at = if after_write {
            return_point(&form.form)
        } else {
            next(read_at)
        };
        let context = super::Context {
            function: &form.function,
            contracts: &form.contracts,
            names: &form.names,
            taken: None,
            vacuity: super::Vacuity::Unasked,
            alone: None,
        };
        let text =
            super::spelling(&mut state, &mut proved(), &context, at, value).expect("a spelling");
        assert_eq!(text, spelled, "{name}");
    }

    // The call's requirement is a conjunction the derivation leaves open,
    // with only its second atom in the residual.
    let mut derivation = Scripted {
        outcome: Box::new(|goal: &Goal| match &goal.claim {
            Claim::Relation(Relation::And(_)) => Outcome::Open {
                undecided: Vec::new(),
            },
            _ => Outcome::Proved,
        }),
        residual: Box::new(|goal: &Goal| match &goal.claim {
            Claim::Relation(Relation::And(parts)) => {
                Some(parts.iter().skip(1).take(1).cloned().collect::<Vec<_>>())
            }
            _ => None,
        }),
        ..Scripted::all(Outcome::Proved)
    };
    with_sources_of(PAIR, "pair", &mut derivation, |kept, _, sources| {
        let payload = answer_of(kept, sources, RecordKind::CallRequirement)
            .payload
            .clone()
            .expect("an open goal has a payload");
        assert_eq!(payload.rule, "REL-6");
        assert_eq!(payload.construct, "need2(x: a, y: b)");
        assert_eq!(payload.clause.as_deref(), Some("band(low, high)"));
        assert_eq!(payload.instance.as_deref(), Some("need2"));
        assert_eq!(payload.obligation, "band(a <= 9_u64, b <= 9_u64)");
        assert_eq!(payload.first_not_derived.as_deref(), Some("b <= 9_u64"));
        assert_eq!(payload.disposition, Disposition::Unproved);
    });

    // A coefficient is a literal of its type, a composite spelling is one
    // factor in parentheses, and a conversion row names its two types.
    let items = "fn shape(x: u64) -> r: u64 pure contract {\n  requires x < 100_u64;\n} {\n  let s = x + 1_u64;\n  return s;\n}\n";
    let forms = forms_of(items, &["shape"]);
    let form = kept(&forms, "shape");
    let mut state = form.state().expect("the state forms");
    let (at, sum_value, arguments) = define_of(&form.form, IrIntegerOperation::AddExact);
    let s = state.class(sum_value).expect("a class");
    let x = state.class(arguments[0]).expect("a class");
    let u64_type = CheckedType::Integer(IntegerType::U64);
    let negated_first = Relation::Atom(Atom::Domain(DomainAtom {
        row: SelectedRow {
            family: "-defined",
            types: vec![u64_type],
        },
        operands: vec![
            Linear {
                terms: vec![(s, Num::from(-1_i128))],
                constant: Num::ZERO,
            },
            Linear::term(x),
        ],
        positive: true,
    }));
    let context = super::Context {
        function: &form.function,
        contracts: &form.contracts,
        names: &form.names,
        taken: None,
        vacuity: super::Vacuity::Unasked,
        alone: None,
    };
    for (relation, spelled) in [
        (
            atom(&[(s, 2)], Written::LessEqual, &[(x, 1)], 0),
            "2_u64 * (x + 1_u64) <= x",
        ),
        (
            atom(&[(x, 3)], Written::LessEqual, &[(s, 2)], 7),
            "3_u64 * x <= 2_u64 * (x + 1_u64) + 7_u64",
        ),
        (negated_first, "(0_u64 - (x + 1_u64)) -defined x"),
        (
            domain_atom(
                "cvt.defined",
                vec![u64_type, CheckedType::Integer(IntegerType::U8)],
                &[s],
                true,
            ),
            "cvt.defined::<u64, u8>(x + 1_u64)",
        ),
    ] {
        let text =
            super::relation_spelling(&mut state, &mut proved(), &context, next(at), &relation)
                .expect("a spelling");
        assert_eq!(text, spelled, "{relation:?}");
    }
}

/// [OP-17] a checked row's `Ok` edge publishes the exact row's result facts
/// over the operands' intervals read before the checked step, not where the
/// result is tested: a guard between the two narrows nothing.
#[test]
fn a_checked_rows_ok_facts_read_the_intervals_before_its_step() {
    let items = "fn mul(a: u64, b: u64) -> r: u64 pure {\n  let p = a *checked b;\n  if a < 5_u64 {\n    let s = match p {\n      Ok(value: w) => {\n        give w;\n      }\n      Err(error: e) => {\n        give 0_u64;\n      }\n    }\n    return s;\n  }\n  return 0_u64;\n}\n";
    let forms = forms_of(items, &["mul"]);
    let form = kept(&forms, "mul");
    let mut state = form.state().expect("the state forms");
    let (step, result, arguments) = define_of(&form.form, IrIntegerOperation::MultiplyChecked);
    let (a, b) = (
        state.class(arguments[0]).expect("a class"),
        state.class(arguments[1]).expect("a class"),
    );
    // Before the step `a` is at most 10; where `p` is tested, at most 4.
    let mut derivation = Narrowing {
        at: step,
        before: HashMap::from([(a, (0, 10)), (b, (0, 3))]),
        after: HashMap::from([(a, (0, 4)), (b, (0, 3))]),
    };
    form.sources(&mut state, &mut derivation)
        .expect("the sources form");
    let value = state.class(result).expect("a class");
    let ty = state.type_of(value).expect("a type");
    let ok = state.variant_tag(ty, "Ok").expect("an Ok variant");
    let operand_type = match &form.form.blocks[step.block.index()].instructions[step.index] {
        IrInstruction::Define {
            operation: IrOperation::Integer { operand_type, .. },
            ..
        } => *operand_type,
        other => panic!("the checked step: {other:?}"),
    };
    let exact = state
        .apply_row(
            &IrOperation::Integer {
                operation: IrIntegerOperation::MultiplyExact,
                operand_type,
                arguments: vec![IrValueId(0); 2],
            },
            vec![a, b],
        )
        .expect("the row applies");
    let mut targets = Vec::new();
    for block in &form.form.blocks {
        if let IrTerminator::Match {
            scrutinee,
            targets: arms,
            ..
        } = &block.terminator
            && state.class(*scrutinee).expect("a class") == value
        {
            targets.extend(
                arms.iter()
                    .filter(|arm| arm.tag() == ok)
                    .map(|arm| arm.block().index()),
            );
        }
    }
    let [target] = targets.as_slice() else {
        panic!("one Ok edge: {targets:?}");
    };
    let facts = state.facts(point(*target, 0)).expect("facts");
    let before = holds(&[(exact, 1)], Written::LessEqual, &[], 30);
    let narrowed = holds(&[(exact, 1)], Written::LessEqual, &[], 12);
    assert!(
        holds_somehow(&facts, &before),
        "the hull of [0, 10] by [0, 3]: {facts:?}"
    );
    assert!(
        !holds_somehow(&facts, &narrowed),
        "no hull over the tested point's intervals: {facts:?}"
    );
}

/// [FN-5] a call through a function-kind formal is judged by the formal's
/// contract, whose relations the contract table holds apart from the
/// supplied function's.
#[test]
fn a_formals_call_is_judged_by_the_formals_contract() {
    let items = "interface Make {\n  fn make(value: u64) -> result: u64 pure contract {\n    ensures result == value;\n  };\n}\n\nfn same(value: u64) -> result: u64 pure contract {\n  ensures result == value;\n} {\n  return value;\n}\n\nbinding Same : Make {\n  make = same;\n}\n\nfn relay<interface Make>(value: u64) -> result: u64 pure {\n  let made = Make::make(value: value);\n  return made;\n}\n\nfn use_relay() -> result: u64 pure {\n  return relay::<Same>(value: 1_u64);\n}\n";
    with_sources_of(items, "relay", &mut proved(), |_, _, sources| {
        assert!(
            sources.unformed.is_empty(),
            "the formal's contract is formed: {:?}",
            sources.unformed
        );
    });
}

/// [STATE-2] a source fact crosses a join guarded by the arms that lack it
/// and does not reach the next iteration's header; the walk forms each
/// block's entry about once, so its work grows linearly with the blocks.
#[test]
fn facts_cross_joins_by_the_state_rule_and_the_walk_is_linear() {
    let items = "fn joined(a: u64, b: u64, flag: Bool) -> r: u64 pure contract {\n  requires b <= a;\n} {\n  let d = 0_u64;\n  if flag {\n    set d = a - b;\n  }\n  let t = d;\n  loop @spin {\n    let e = a - b;\n    if t == e {\n      break @spin;\n    }\n    set t = e;\n  }\n  return t;\n}\n";
    with_sources_of(items, "joined", &mut proved(), |kept, state, _| {
        let subtractions = instructions(&kept.form)
            .into_iter()
            .filter_map(|(at, instruction)| match instruction {
                IrInstruction::Define {
                    result,
                    operation:
                        IrOperation::Integer {
                            operation: IrIntegerOperation::SubtractExact,
                            ..
                        },
                    ..
                } => Some((at, *result)),
                _ => None,
            })
            .collect::<Vec<_>>();
        let [(first_at, first), (second_at, second)] = subtractions.as_slice() else {
            panic!("two subtractions: {subtractions:?}");
        };
        let (a, b) = (entry_of(kept, state, "a"), entry_of(kept, state, "b"));
        let (first, second) = (
            state.class(*first).expect("a class"),
            state.class(*second).expect("a class"),
        );
        assert_eq!(first, second, "a - b is one value");
        let fact = holds(&[(first, 1)], Written::Equal, &[(a, 1), (b, -1)], 0);
        assert!(state.facts(next(*first_at)).expect("facts").contains(&fact));
        let header = kept
            .form
            .blocks
            .iter()
            .enumerate()
            .find(|(block, _)| state.is_header(block_id(*block)))
            .map(|(block, _)| block)
            .expect("a loop header");
        let join_facts = state.facts(point(header, 0)).expect("facts");
        assert!(
            join_facts.iter().any(
                |held| matches!(held, Fact::Guarded { fact: guarded, .. } if **guarded == fact)
            ),
            "guarded by the arm that lacks it: {join_facts:?}"
        );
        assert!(
            !join_facts.contains(&fact),
            "not plain at the header: {join_facts:?}"
        );
        assert!(
            state.in_loop(second_at.block),
            "the second subtraction is the loop's, whose fact the header does not take"
        );
    });
    let builds = |count: usize| {
        let mut body = String::from(
            "fn chain(a: u64) -> r: u64 pure contract {\n  requires a <= 1000_u64;\n} {\n  let s = 0_u64;\n",
        );
        for step in 1..=count {
            // Each arm's exact `+` adds its result facts in its block.
            body.push_str(&format!(
                "  if a < {step}_u64 {{\n    set s = a + {step}_u64;\n  }}\n"
            ));
        }
        body.push_str("  return s;\n}\n");
        let forms = forms_of(&body, &["chain"]);
        let form = kept(&forms, "chain");
        let mut state = form.state().expect("the state forms");
        form.sources(&mut state, &mut Reading)
            .expect("the sources form");
        state.entry_builds()
    };
    // Each join's bounds read every fact its arms hold, which grows with
    // the chain, so the chain is kept short; doubling it at most doubles
    // the entries formed, where forming every entry again on each addition
    // quadruples them.
    let (half, whole) = (builds(16), builds(32));
    assert!(
        whole * 2 <= half * 5,
        "{whole} entry builds at 32 ifs against {half} at 16"
    );
}

/// [REL-3, REL-6] the contract table holds each requirement the entry owes
/// and each postcondition the exits owe, in source order.
#[test]
fn the_contract_table_matches_the_proof_instructions() {
    let items = "fn both(a: u64, b: u64) -> r: u64 pure contract {\n  requires a < 10_u64;\n  requires b < a;\n  ensures r <= a;\n  ensures r >= b;\n} {\n  return a;\n}\n";
    let forms = forms_of(items, &["both"]);
    let form = kept(&forms, "both");
    let function = &form.function;
    let requirements = form.contracts.requirements(function.id);
    assert_eq!(requirements.len(), function.requirements.len());
    for (contract, requirement) in requirements.iter().zip(&function.requirements) {
        assert!(
            contract
                .node
                .components()
                .starts_with(requirement.clause.components())
        );
    }
    for (_, instruction) in instructions(&form.form) {
        if let IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::Requirement {
            ordinal,
        })) = instruction
        {
            let clause = &function.requirements[*ordinal as usize].clause;
            assert!(
                form.contracts
                    .requirement(function.id, clause)
                    .is_some_and(|contract| contract.formed.is_ok())
            );
        }
    }
    let postconditions = form.contracts.postconditions(function.id);
    assert_eq!(postconditions.len(), function.postconditions.len());
    for (contract, postcondition) in postconditions.iter().zip(&function.postconditions) {
        assert_eq!(contract.node, postcondition.selector.block);
        assert!(contract.formed.is_ok());
    }
}

/// [OP-17] a value a fact names by applying a row is the program's own
/// application of that row to the same operands.
#[test]
fn row_values_named_by_facts_are_the_programs_values() {
    let items = "fn rebuild(a: u64, b: u64) -> r: u64 pure contract {\n  requires b >= 1_u64;\n  requires b <= 100_u64;\n  requires a <= 100_u64;\n} {\n  let q = a / b;\n  let p = q * b;\n  return p;\n}\n";
    with_sources_of(items, "rebuild", &mut proved(), |kept, state, _| {
        let (at, _, _) = define_of(&kept.form, IrIntegerOperation::DivideExact);
        let (_, product, _) = define_of(&kept.form, IrIntegerOperation::MultiplyExact);
        let product = state.class(product).expect("a class");
        let a = entry_of(kept, state, "a");
        let facts = state.facts(next(at)).expect("facts");
        assert!(
            facts.contains(&holds(&[(product, 1)], Written::LessEqual, &[(a, 1)], 0)),
            "q * b <= a names the program's q * b: {facts:?}"
        );
    });
}

/// [MSR-6] a const generic is a value, so a postcondition owed at the exits
/// and a call requirement owed once that read one are answered.
#[test]
fn a_record_that_reads_a_const_generic_is_answered() {
    let items = "fn under<const n: u64>() -> r: u64 pure contract {\n  ensures r == n;\n} {\n  return n;\n}\n\nfn over<const n: u64>(i: u64) -> r: u64 pure contract {\n  requires i < n;\n} {\n  return i;\n}\n\nfn caller<const n: u64>(i: u64) -> r: u64 pure contract {\n  requires i < n;\n} {\n  let got = over::<n>(i: i);\n  return got;\n}\n";
    let forms = forms_of(items, &["under", "caller"]);
    for (name, kind) in [
        ("under", RecordKind::Postcondition),
        ("caller", RecordKind::CallRequirement),
    ] {
        let form = kept(&forms, name);
        let mut state = form.state().expect("the state forms");
        let sources = form
            .sources(&mut state, &mut proved())
            .expect("the sources form");
        let record = form
            .function
            .obligations
            .iter()
            .position(|record| super::obligations::kind(&form.function, record) == kind)
            .unwrap_or_else(|| panic!("{name} has a {kind:?} record"));
        assert!(
            sources.unanswered.is_empty(),
            "{name}: {:?}",
            sources.unanswered
        );
        let proved = match &sources.answers[record] {
            Slot::One(answer) => answer.outcome == Outcome::Proved,
            Slot::Exits(exits) => exits
                .iter()
                .all(|exit| matches!(exit, ExitAnswer::Judged { answer, .. } if answer.outcome == Outcome::Proved)),
            Slot::Inputs(_) | Slot::Unowed | Slot::Unanswered | Slot::Condition(_) => false,
        };
        assert!(proved, "{name}: {:?}", sources.answers[record]);
    }
}
