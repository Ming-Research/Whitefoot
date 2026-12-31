//! The accumulating accesses of members [PAR-4], judged by values.
//!
//! A write accumulates a cell by an operation where the value it writes is
//! one row of the operation table that has an accumulation identity at the
//! cell's type [OP-17], applied in either order to the value the cell holds
//! where it is written and to a value that does not name that value; by a
//! mark where the value it writes reads no storage: built of constants,
//! literals and whole const items, which are values. Two marks are one where
//! their values are equal [EXEC-1].
//!
//! A read accumulates the cell it reads where an accumulating write of its
//! member into that cell takes the value it reads as its old value, and that
//! value reaches nothing else of the member. What it reaches is followed from
//! instruction to instruction: the row of such a write that takes it as its
//! old value, and that row's result; the write of the result into the cell;
//! and copies into bindings that end with the member, each of whose reads is
//! followed in turn, whatever else the binding is given. Those are the
//! bindings an iteration declares and those declared in the blocks of a
//! statement; the binding a statement declares itself outlives it. A write
//! into another cell, a copy into any other binding, a use after the member,
//! an operand of any other instruction, a call's access of a copy, a subscript or a branch
//! is something else. What a later read of the cell gives back is that read's
//! own to answer for, so two places of one storage that may be one cell,
//! `cells[x]` and `cells[y]`, are judged each by its own reads and writes,
//! and the pair judgment asks that both take one row. A read of one
//! place whose value equals another cell's old value accumulates neither.
//! So every accumulating access accesses the cell it accumulates, and two
//! accesses of two members are a pair of accumulating accesses of one cell
//! where both accumulate with the same row or the same mark, which the pair
//! judgment asks only of accesses it does not find disjoint.
//!
//! Through a call, a reference argument's accesses accumulate where the
//! callee's body accesses that parameter's referent only by accesses that
//! accumulate with one row or one mark and by reads of measures no such write
//! reaches, written there or in the row of a call, the chain of such calls acyclic: a summary per callee and
//! parameter, read from the callee's analysis phase in the same inventory. A
//! write reaches no measure where the type of the value it writes, and every
//! part of it, has none: a row's value is a number or a truth value, and a
//! mark's is read off the constant. A mark that is no constant has no value
//! outside its function, so it gives no summary, nor does a callee with none,
//! or a chain that returns to itself.

use std::cell::OnceCell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::{Mutex, MutexGuard, PoisonError};

use super::super::state::accesses::{Access, AccessKind, Accessed};
use super::super::state::values::{Node, ValueId};
use super::super::state::{Point, State, StateFailure};
use super::judge::iteration_roots;
use super::{Accumulation, Marked, Program};
use crate::ir::{
    IrAnalysisInstruction, IrBlockId, IrBooleanOperation, IrInstruction, IrIntegerOperation,
    IrPlaceId, IrRootId, IrRootKey, IrValueId,
};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::model::{CheckedType, CheckedValue};
use crate::semantic::place_graph::PlaceId;
use crate::{IrConstant, IrOperation, IrType};

/// One access of a member: where it stands and its place among its
/// instruction's accesses.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Met {
    pub(crate) point: Point,
    pub(crate) index: usize,
    pub(crate) access: Access,
}

/// The accumulating accesses of a set of members, by point and place.
pub(crate) type Tags = HashMap<(Point, usize), Accumulation>;

/// The writes of a member that accumulate by an operation, by the place each
/// writes and the value the place holds before it.
#[derive(Default)]
struct Foldings {
    /// The row that takes an old value of a place.
    rows: HashMap<(PlaceId, ValueId), &'static str>,
    /// Each old value of a place with the result of the row that takes it.
    results: HashSet<(PlaceId, ValueId, ValueId)>,
    /// Each write with its place and what it writes.
    writes: HashSet<(PlaceId, Point, ValueId)>,
}

/// One member: its instructions, its accesses, and the roots that end with it.
pub(crate) type Member<'m> = (&'m [Point], &'m [Met], &'m HashSet<IrRootId>);

/// Where a function uses each value.
pub(crate) struct Uses(HashMap<IrValueId, Vec<Use>>);

/// A member's instructions, and its accesses by the root each may be of.
struct Within<'m> {
    points: HashSet<Point>,
    accesses: HashMap<IrRootId, Vec<&'m Met>>,
    /// The accesses that may be of any root.
    anywhere: Vec<&'m Met>,
}

/// One use of a value.
#[derive(Clone, Copy)]
enum Use {
    /// An operand of the instruction at a point.
    Operand(Point),
    /// A subscript of a place, or an operand of a terminator.
    Selects,
}

/// How a callee's body accesses the referent of one of its parameters.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Summary {
    /// What every write of the referent accumulates by.
    pub(crate) by: Accumulation,
    /// Whether the body, or a call it passes the referent on to, reads a
    /// measure of the referent or of a part of it.
    pub(crate) reads_measure: bool,
}

/// A question about a callee's body: the callee and the position of its
/// parameter.
pub(crate) type Question = (u32, usize);

/// Each question a judgment asked with its answer.
pub(crate) type Asked = BTreeMap<Question, Option<Summary>>;

/// An answer kept by an earlier check, with every answer it was formed from.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct KeptAnswer {
    pub(crate) summary: Option<Summary>,
    pub(crate) asked: Asked,
}

/// The answers earlier checks kept, each for exactly the body and the
/// boundaries its callee has now [MOD-8]. One stands while every answer it was
/// formed from is the present one.
pub(crate) trait AnswerRecords: Sync {
    fn load(&self, question: Question) -> Option<KeptAnswer>;
    fn store(&self, question: Question, answer: &KeptAnswer);
}

/// The summaries found of one inventory's calls, by callee and parameter,
/// which its functions share. An answer does not depend on the order they are
/// asked in: a body asks only of the calls that carry the referent asked
/// about, and has an answer only where each of them has. So a question met
/// while it is visited lies on a cycle of calls that carry the cell, and every
/// question on that cycle has none, wherever the cycle is entered.
#[derive(Default)]
pub(crate) struct Answers<'r> {
    known: Mutex<HashMap<Question, Option<Summary>>>,
    records: Option<&'r dyn AnswerRecords>,
}

impl<'r> Answers<'r> {
    /// No answer yet, and those earlier checks kept in `records`.
    pub(crate) fn kept_in(records: Option<&'r dyn AnswerRecords>) -> Self {
        Self {
            known: Mutex::default(),
            records,
        }
    }

    fn known(&self) -> MutexGuard<'_, HashMap<Question, Option<Summary>>> {
        self.known.lock().unwrap_or_else(PoisonError::into_inner)
    }
}

/// What the body being read has asked so far.
#[derive(Default)]
struct Reading {
    asked: Asked,
    /// Whether a chain of the calls it asked about returned to it: its answer
    /// then rests on a question still being answered, which `asked` does not
    /// hold, and is not kept.
    cyclic: bool,
}

/// The summaries of the calls of one inventory, as one function asks them.
pub(crate) struct Summaries<'a, 'p> {
    program: &'a Program<'p>,
    answers: &'a Answers<'a>,
    /// The questions being answered, each asked by the body of the one before.
    visiting: Vec<Question>,
    /// What the function itself asked, then each body being read.
    readings: Vec<Reading>,
}

impl<'a, 'p> Summaries<'a, 'p> {
    pub(crate) fn new(program: &'a Program<'p>, answers: &'a Answers<'a>) -> Self {
        Self {
            program,
            answers,
            visiting: Vec::new(),
            readings: vec![Reading::default()],
        }
    }

    /// Every question the function itself asked, with its answer.
    pub(crate) fn asked(mut self) -> Asked {
        self.readings.swap_remove(0).asked
    }

    /// Whether each answer of `asked` is the present one; one that can no
    /// longer be worked out is not.
    pub(crate) fn stand(&mut self, asked: &Asked) -> bool {
        asked.iter().all(|((callee, position), kept)| {
            self.summary(*callee, *position)
                .is_ok_and(|now| now == *kept)
        })
    }

    /// How `callee`'s body accumulates the referent of its parameter at
    /// `position`, if it does.
    fn summary(&mut self, callee: u32, position: usize) -> Result<Option<Summary>, StateFailure> {
        let question = (callee, position);
        let known = self.answers.known().get(&question).cloned();
        let summary = match known {
            Some(known) => known,
            None => {
                if let Some(entered) = self
                    .visiting
                    .iter()
                    .position(|visited| *visited == question)
                {
                    // The readings follow the function's own.
                    for reading in &mut self.readings[entered + 1..] {
                        reading.cyclic = true;
                    }
                    return Ok(None);
                }
                self.visiting.push(question);
                let summary = self.answered(question);
                self.visiting.pop();
                let summary = summary?;
                self.answers.known().insert(question, summary.clone());
                summary
            }
        };
        if let Some(reading) = self.readings.last_mut() {
            reading.asked.insert(question, summary.clone());
        }
        Ok(summary)
    }

    /// The answer kept for `question` where it stands, or else the one its
    /// callee's body gives, which is then kept.
    fn answered(&mut self, question: Question) -> Result<Option<Summary>, StateFailure> {
        let records = self.answers.records;
        if let Some(kept) = records.and_then(|records| records.load(question)) {
            self.readings.push(Reading::default());
            let stands = self.stand(&kept.asked);
            let cyclic = self.readings.pop().is_none_or(|reading| reading.cyclic);
            if stands && !cyclic {
                return Ok(kept.summary);
            }
        }
        self.readings.push(Reading::default());
        let summary = self.read(question.0, question.1);
        let reading = self.readings.pop().unwrap_or_default();
        let summary = summary?;
        if let Some(records) = records
            && !reading.cyclic
        {
            let kept = KeptAnswer {
                summary: summary.clone(),
                asked: reading.asked,
            };
            records.store(question, &kept);
        }
        Ok(summary)
    }

    fn read(&mut self, callee: u32, position: usize) -> Result<Option<Summary>, StateFailure> {
        let program = self.program;
        let Some((function, form)) = program.bodies.body(callee)? else {
            return Ok(None);
        };
        let Some(parameter) = function.parameters.get(position) else {
            return Ok(None);
        };
        let form = form.as_ref();
        let key = IrRootKey::Storage(CheckedPlaceRoot::Binding(parameter.binding));
        let Some(root) = form
            .analysis
            .roots
            .iter()
            .position(|root| root.key == key)
            .and_then(crate::ir::IrRootId::from_index)
        else {
            return Ok(None);
        };
        let mut state = State::new(form, function.id, program.callees, program.types)?;
        let (mut points, mut member) = (Vec::new(), Vec::new());
        for (block, instructions) in form.blocks.iter().enumerate() {
            let block = IrBlockId(
                u32::try_from(block).map_err(|_| StateFailure("too many blocks".to_owned()))?,
            );
            if !state.reachable(block) {
                continue;
            }
            for index in 0..instructions.instructions.len() {
                let point = Point { block, index };
                points.push(point);
                for (place, access) in state.accesses(point)?.into_iter().enumerate() {
                    member.push(Met {
                        point,
                        index: place,
                        access,
                    });
                }
            }
        }
        let own = iteration_roots(&state, &points);
        let tags = accumulating(
            &mut state,
            &OnceCell::new(),
            &[(points.as_slice(), member.as_slice(), &own)],
            None,
        )?;
        let mut by = HashSet::new();
        let mut reads_measure = false;
        for met in &member {
            if !met.access.place.may_reach(root) {
                continue;
            }
            if !matches!(met.access.place, Accessed::Places { .. }) {
                return Ok(None);
            }
            let instruction = &form.blocks[met.point.block.index()].instructions[met.point.index];
            let passed = match (called(instruction), met.access.argument) {
                (Some(callee), Some(argument)) => self.summary(callee, argument as usize)?,
                _ => None,
            };
            if let Some(passed) = passed {
                by.insert(passed.by);
                reads_measure |= passed.reads_measure;
            } else if let Some(accumulation) = tags.get(&(met.point, met.index)) {
                by.insert(accumulation.clone());
            } else if met.access.kind == AccessKind::Read && state.in_measure(&met.access.place) {
                reads_measure = true;
            } else {
                return Ok(None);
            }
        }
        let mut by = by.into_iter();
        let (Some(by), None) = (by.next(), by.next()) else {
            return Ok(None);
        };
        let portable = match &by {
            Accumulation::Row(_) => true,
            Accumulation::Mark(Marked::Constant(value)) => !(reads_measure && has_measure(value)),
            Accumulation::Mark(Marked::Value(_)) => false,
        };
        Ok(portable.then_some(Summary { by, reads_measure }))
    }
}

/// The function an instruction calls, where it calls one.
fn called(instruction: &IrInstruction) -> Option<u32> {
    match instruction {
        IrInstruction::Analysis(
            IrAnalysisInstruction::Call { call, .. }
            | IrAnalysisInstruction::ContextStart { call, .. },
        ) => Some(call.callee.0),
        _ => None,
    }
}

/// Whether the type of a constant, or of a part of it, has a measure
/// [TYPE-12]: an array's does.
fn has_measure(value: &CheckedValue) -> bool {
    match value {
        CheckedValue::Array { .. } => true,
        CheckedValue::Struct { fields, .. } | CheckedValue::Enum { fields, .. } => {
            fields.iter().any(has_measure)
        }
        _ => value.ty().measured().is_some(),
    }
}

/// The accumulating accesses of `members`, each member's instructions at
/// its points judged with its own accesses; through calls only where
/// `summaries` is given. `uses` keeps the function's, found where a member
/// accumulates by an operation.
pub(crate) fn accumulating(
    state: &mut State<'_>,
    uses: &OnceCell<Uses>,
    members: &[Member<'_>],
    mut summaries: Option<&mut Summaries<'_, '_>>,
) -> Result<Tags, StateFailure> {
    let form = state.form();
    let mut tags = Tags::new();
    for &(points, member, own) in members {
        let mut foldings = Foldings::default();
        for met in member {
            let instruction = &form.blocks[met.point.block.index()].instructions[met.point.index];
            match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Write { place, value, .. })
                    if met.access.kind == AccessKind::Write =>
                {
                    let written = state.class(*value)?;
                    if let Some((old, row)) = folding(state, met.point, *place, written)? {
                        // Its access of another atomic target that may be the
                        // same object names no place there, but is of the one
                        // cell it accumulates [SHARE-2].
                        tags.insert((met.point, met.index), Accumulation::Row(row));
                        if let Accessed::Places { node, .. } = &met.access.place {
                            foldings.rows.entry((*node, old)).or_insert(row);
                            foldings.results.insert((*node, old, written));
                            foldings.writes.insert((*node, met.point, written));
                        }
                    } else if storage_free(state, written, &mut HashMap::new()) {
                        let marked = marked(state, written)?;
                        tags.insert((met.point, met.index), Accumulation::Mark(marked));
                    }
                }
                _ => {
                    if let (Some(callee), Some(summaries), Some(argument)) = (
                        called(instruction),
                        summaries.as_deref_mut(),
                        met.access.argument,
                    ) && let Some(summary) = summaries.summary(callee, argument as usize)?
                    {
                        tags.insert((met.point, met.index), summary.by);
                    }
                }
            }
        }
        if foldings.rows.is_empty() {
            continue;
        }
        let uses = uses.get_or_init(|| Uses::new(state));
        let within = Within::new(points, member);
        for met in member {
            let instruction = &form.blocks[met.point.block.index()].instructions[met.point.index];
            let IrInstruction::Analysis(IrAnalysisInstruction::Read { result, .. }) = instruction
            else {
                continue;
            };
            // A read accumulates only the cell it reads, by that cell's
            // accumulating writes [PAR-4].
            let Accessed::Places { node, .. } = met.access.place else {
                continue;
            };
            let read = state.class(*result)?;
            let Some(&row) = foldings.rows.get(&(node, read)) else {
                continue;
            };
            if reaches_only_foldings(state, uses, (&within, own), &foldings, (node, *result))? {
                tags.insert((met.point, met.index), Accumulation::Row(row));
            }
        }
    }
    Ok(tags)
}

/// The operation accumulation the write of `written` at `place` is, if it is
/// one, by the place's value before the write and the row: one with an
/// accumulation identity at the written type, one operand that value and the
/// other not naming it.
fn folding(
    state: &mut State<'_>,
    point: Point,
    place: IrPlaceId,
    written: ValueId,
) -> Result<Option<(ValueId, &'static str)>, StateFailure> {
    let Node::Operation { row, operands } = state.node(written).clone() else {
        return Ok(None);
    };
    let Some(operation) = state.operation_row(row) else {
        return Ok(None);
    };
    let Some(row) = identity_row(operation, state.type_of(written)) else {
        return Ok(None);
    };
    // A reference that names one of several places names no one cell for the
    // row to accumulate.
    if !state.names_one_place(point, place)? {
        return Ok(None);
    }
    let Some(old) = state.place_value(point, place)? else {
        return Ok(None);
    };
    let other = match operands.as_slice() {
        [left, right] if *left == old => *right,
        [left, right] if *right == old => *left,
        _ => return Ok(None),
    };
    if names(state, other, old, &mut HashMap::new()) {
        return Ok(None);
    }
    Ok(Some((old, row)))
}

/// The spellings of the rows that have an accumulation identity [OP-17].
const IDENTITY_ROWS: [&str; 11] = [
    "+wrap", "*wrap", "+sat", "imin", "imax", "iand", "ior", "ixor", "band", "bor", "bxor",
];

/// The row spelled `text`, of those that have an accumulation identity.
pub(crate) fn identity_row_spelled(text: &str) -> Option<&'static str> {
    IDENTITY_ROWS.into_iter().find(|row| *row == text)
}

/// The spelling of a row of the operation table that has an accumulation
/// identity at `ty` [OP-17].
fn identity_row(operation: &IrOperation, ty: Option<CheckedType>) -> Option<&'static str> {
    match (operation, ty?) {
        (IrOperation::Integer { operation, .. }, CheckedType::Integer(integer)) => {
            Some(match operation {
                IrIntegerOperation::AddWrap => "+wrap",
                IrIntegerOperation::MultiplyWrap => "*wrap",
                IrIntegerOperation::AddSaturating if !integer.signed() => "+sat",
                IrIntegerOperation::Minimum => "imin",
                IrIntegerOperation::Maximum => "imax",
                IrIntegerOperation::BitAnd => "iand",
                IrIntegerOperation::BitOr => "ior",
                IrIntegerOperation::BitXor => "ixor",
                _ => return None,
            })
        }
        (IrOperation::Boolean { operation, .. }, CheckedType::Bool) => Some(match operation {
            IrBooleanOperation::And => "band",
            IrBooleanOperation::Or => "bor",
            IrBooleanOperation::ExclusiveOr => "bxor",
            IrBooleanOperation::Not => return None,
        }),
        _ => None,
    }
}

/// Whether `value` reads no storage: built of constants, literals and whole
/// const items alone.
fn storage_free(state: &State<'_>, value: ValueId, seen: &mut HashMap<ValueId, bool>) -> bool {
    if let Some(free) = seen.get(&value) {
        return *free;
    }
    seen.insert(value, false);
    let free = match state.node(value) {
        Node::Constant(_)
        | Node::Identity { .. }
        | Node::ConstGeneric(_)
        | Node::DerivedConst(_)
        | Node::NamedConst(_) => true,
        Node::Operation { operands, .. } => operands
            .iter()
            .all(|operand| storage_free(state, *operand, seen)),
        Node::Construct { fields, .. } => {
            fields.iter().all(|field| storage_free(state, *field, seen))
        }
        Node::Sum { terms, .. } => terms
            .iter()
            .all(|(value, _)| storage_free(state, *value, seen)),
        Node::Product(factors) => factors
            .iter()
            .all(|factor| storage_free(state, *factor, seen)),
        Node::Opaque(defined) => literal(state, *defined).is_some(),
        _ => false,
    };
    seen.insert(value, free);
    free
}

/// The checked value of the literal instruction that defines `value`, if
/// one does.
fn literal<'s>(state: &'s State<'_>, value: IrValueId) -> Option<&'s CheckedValue> {
    state.form().blocks.iter().find_map(|block| {
        block
            .instructions
            .iter()
            .find_map(|instruction| match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Literal {
                    result,
                    value: checked,
                }) if *result == value => Some(checked),
                _ => None,
            })
    })
}

/// What a mark of the storage-free `value` writes, by value equality
/// [EXEC-1]: a constant by its checked value, whether a literal, a const item
/// or a struct of constants spells it; a literal that is no constant by the
/// first literal of the form with its value; any other value by itself.
fn marked(state: &mut State<'_>, value: ValueId) -> Result<Marked, StateFailure> {
    if let Some(constant) = constant(state, value) {
        return Ok(Marked::Constant(constant));
    }
    let Node::Opaque(defined) = *state.node(value) else {
        return Ok(Marked::Value(value));
    };
    let Some(checked) = literal(state, defined).cloned() else {
        return Ok(Marked::Value(value));
    };
    let first = state.form().blocks.iter().find_map(|block| {
        block
            .instructions
            .iter()
            .find_map(|instruction| match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Literal { result, value })
                    if *value == checked =>
                {
                    Some(*result)
                }
                _ => None,
            })
    });
    Ok(Marked::Value(state.class(first.unwrap_or(defined))?))
}

/// The constant `value` is, where every function of the inventory reads it as
/// one value: a value that names a const generic or a type parameter's
/// identity is its instance's.
fn constant(state: &State<'_>, value: ValueId) -> Option<CheckedValue> {
    fn fixed(value: &CheckedValue) -> bool {
        match value {
            CheckedValue::ConstGeneric { .. } | CheckedValue::NumericIdentity { .. } => false,
            CheckedValue::Array {
                elements: values, ..
            }
            | CheckedValue::Struct { fields: values, .. }
            | CheckedValue::Enum { fields: values, .. } => values.iter().all(fixed),
            CheckedValue::Unit
            | CheckedValue::Bool(_)
            | CheckedValue::Integer { .. }
            | CheckedValue::Float { .. } => true,
        }
    }
    let checked = match state.node(value) {
        Node::Operation { row, operands } if operands.is_empty() => {
            match state.operation_row(*row)? {
                IrOperation::Constant(constant) => match *constant {
                    IrConstant::Unit => CheckedValue::Unit,
                    IrConstant::Bool(value) => CheckedValue::Bool(value),
                    IrConstant::Integer { ty, bits } | IrConstant::Float { ty, bits } => {
                        match checked_type(state, ty)? {
                            CheckedType::Integer(ty) => CheckedValue::Integer { ty, bits },
                            CheckedType::Float(ty) => CheckedValue::Float { ty, bits },
                            _ => return None,
                        }
                    }
                },
                _ => return None,
            }
        }
        Node::NamedConst(_) => match state.declared_values(value).as_deref() {
            Some([declared]) => (*declared).clone(),
            _ => return None,
        },
        Node::Opaque(defined) => literal(state, *defined)?.clone(),
        Node::Construct {
            variant: None,
            fields,
            ..
        } => CheckedValue::Struct {
            ty: state.type_of(value)?,
            fields: fields
                .iter()
                .map(|field| constant(state, *field))
                .collect::<Option<Vec<_>>>()?,
        },
        _ => return None,
    };
    fixed(&checked).then_some(checked)
}

/// The checked type the type of a row names, where it names one.
fn checked_type(state: &State<'_>, ty: IrType) -> Option<CheckedType> {
    match ty {
        IrType::Checked(_) => state.checked(ty),
        IrType::Unit => Some(CheckedType::Unit),
        IrType::Bool => Some(CheckedType::Bool),
        _ => None,
    }
}

/// Whether `value` names `target`: is it, or is computed from it, or reads a
/// place at a subscript computed from it.
fn names(
    state: &State<'_>,
    value: ValueId,
    target: ValueId,
    seen: &mut HashMap<ValueId, bool>,
) -> bool {
    if value == target {
        return true;
    }
    if let Some(named) = seen.get(&value) {
        return *named;
    }
    seen.insert(value, false);
    let mut operands = Vec::new();
    match state.node(value) {
        Node::Operation {
            operands: values, ..
        } => operands.extend(values.iter().copied()),
        Node::Construct { fields, .. } => operands.extend(fields.iter().copied()),
        Node::Entry { path, .. }
        | Node::Leaf { path, .. }
        | Node::Header { path, .. }
        | Node::Fresh { path, .. } => {
            operands.extend(path.iter().flat_map(|step| step.values()));
        }
        Node::Sub { value, path } => {
            operands.push(*value);
            operands.extend(path.iter().flat_map(|step| step.values()));
        }
        Node::Cond {
            conditions,
            then,
            otherwise,
        } => {
            operands.extend([*then, *otherwise]);
            operands.extend(conditions.iter().flat_map(|condition| condition.operands()));
        }
        Node::Select { arms, .. } => operands.extend(arms.iter().copied()),
        Node::Sum { terms, .. } => operands.extend(terms.iter().map(|(value, _)| *value)),
        Node::Product(factors) => operands.extend(factors.iter().copied()),
        Node::InIteration { value, .. } => operands.push(*value),
        Node::ReadBack { read, written } => {
            operands.extend([*written, read.reference]);
            operands.extend(read.path.iter().flat_map(|step| step.values()));
        }
        // Nothing says which values it may be.
        Node::OverCeiling(_) => operands.push(target),
        Node::Opaque(_)
        | Node::Constant(_)
        | Node::ConstGeneric(_)
        | Node::Identity { .. }
        | Node::DerivedConst(_)
        | Node::NamedConst(_)
        | Node::Unspecified
        | Node::UnspecifiedEnd { .. }
        | Node::Iteration(_)
        | Node::Binder(_)
        | Node::Target { .. } => {}
        #[cfg(test)]
        Node::WaitParameter(_) => {}
    }
    let named = operands
        .into_iter()
        .any(|operand| names(state, operand, target, seen));
    seen.insert(value, named);
    named
}

impl Uses {
    /// The uses of every value in the reached blocks of the state's function.
    fn new(state: &State<'_>) -> Self {
        let form = state.form();
        let mut of: HashMap<IrValueId, Vec<Use>> = HashMap::new();
        for (block, body) in form.blocks.iter().enumerate() {
            let Some(block) = IrBlockId::from_index(block).filter(|block| state.reachable(*block))
            else {
                continue;
            };
            #[cfg(test)]
            super::alone::counted::add(body.instructions.len(), 0);
            for (index, instruction) in body.instructions.iter().enumerate() {
                for operand in instruction.operands() {
                    of.entry(operand)
                        .or_default()
                        .push(Use::Operand(Point { block, index }));
                }
                let place = match instruction {
                    IrInstruction::Analysis(instruction) => instruction.place(),
                    _ => None,
                };
                for operand in place
                    .into_iter()
                    .flat_map(|place| form.analysis.places[place.index()].operands())
                {
                    of.entry(operand).or_default().push(Use::Selects);
                }
            }
            for operand in body.terminator.operands() {
                if !state.is_content(operand) {
                    of.entry(operand).or_default().push(Use::Selects);
                }
            }
        }
        Self(of)
    }
}

impl<'m> Within<'m> {
    fn new(points: &[Point], member: &'m [Met]) -> Self {
        #[cfg(test)]
        super::alone::counted::add(points.len(), 0);
        let mut accesses: HashMap<IrRootId, Vec<&'m Met>> = HashMap::new();
        let mut anywhere = Vec::new();
        for met in member {
            match &met.access.place {
                Accessed::Places { roots, .. }
                | Accessed::Unresolved {
                    within: Some(roots),
                } => {
                    for root in roots {
                        accesses.entry(*root).or_default().push(met);
                    }
                }
                Accessed::Unresolved { within: None } => anywhere.push(met),
            }
        }
        Self {
            points: points.iter().copied().collect(),
            accesses,
            anywhere,
        }
    }

    /// The accesses that may be of `root`.
    fn accesses_of(&self, root: IrRootId) -> impl Iterator<Item = &'m Met> {
        self.accesses
            .get(&root)
            .into_iter()
            .flatten()
            .chain(&self.anywhere)
            .copied()
    }
}

/// Whether the value `result` a read of the place `cell` gives reaches, in
/// the whole function, only the accumulating writes of that place the member
/// `within` makes, as their old value: each use of it, of a row's result it is
/// the old value of and of each read of a binding either is copied into is
/// such a row, such a write, a copy into a whole binding that ends with the
/// member, one of `own`, or a proof. A binding's reads are followed with no
/// regard to order, so one that also gives another value is followed for both.
fn reaches_only_foldings(
    state: &mut State<'_>,
    uses: &Uses,
    (within, own): (&Within<'_>, &HashSet<IrRootId>),
    foldings: &Foldings,
    (cell, result): (PlaceId, IrValueId),
) -> Result<bool, StateFailure> {
    let form = state.form();
    let mut followed = HashSet::from([result]);
    let mut copies = HashSet::new();
    let mut next = vec![result];
    while let Some(value) = next.pop() {
        for used in uses.0.get(&value).into_iter().flatten() {
            #[cfg(test)]
            super::alone::counted::add(1, 0);
            let Use::Operand(point) = *used else {
                return Ok(false);
            };
            let instruction = &form.blocks[point.block.index()].instructions[point.index];
            if matches!(
                instruction,
                IrInstruction::Analysis(IrAnalysisInstruction::Proof(_))
            ) {
                continue;
            }
            if !within.points.contains(&point) {
                return Ok(false);
            }
            match instruction {
                IrInstruction::Define { result, .. } => {
                    let step = (cell, state.class(value)?, state.class(*result)?);
                    if !foldings.results.contains(&step) {
                        return Ok(false);
                    }
                    if followed.insert(*result) {
                        next.push(*result);
                    }
                }
                IrInstruction::Analysis(IrAnalysisInstruction::Write { place, value, .. }) => {
                    if foldings
                        .writes
                        .contains(&(cell, point, state.class(*value)?))
                    {
                        continue;
                    }
                    let place = &form.analysis.places[place.index()];
                    if !place.steps.is_empty() || !own.contains(&place.base) {
                        return Ok(false);
                    }
                    if !copies.insert(place.base) {
                        continue;
                    }
                    for met in within.accesses_of(place.base) {
                        #[cfg(test)]
                        super::alone::counted::add(1, 0);
                        match &form.blocks[met.point.block.index()].instructions[met.point.index] {
                            IrInstruction::Analysis(IrAnalysisInstruction::Read {
                                result, ..
                            }) => {
                                if followed.insert(*result) {
                                    next.push(*result);
                                }
                            }
                            IrInstruction::Analysis(IrAnalysisInstruction::Write { .. })
                                if met.access.kind == AccessKind::Write => {}
                            _ => return Ok(false),
                        }
                    }
                }
                _ => return Ok(false),
            }
        }
    }
    Ok(true)
}
