//! The accumulating accesses of members [PAR-4], judged by values.
//!
//! A write accumulates a cell by an operation where the value it writes is
//! one row of the operation table that has an accumulation identity at the
//! cell's type [OP-17], applied in either order to the value the cell holds
//! where it is written and to a value that does not name that value; by a
//! mark where the value it writes reads no storage. A read accumulates where
//! an accumulating write of its member takes the value it reads as its old
//! value, and that value reaches nothing else of the member: the row's
//! result that write writes, and copies into a binding, are all it reaches.
//! Two accesses of two members are a pair of accumulating accesses of one
//! cell where both accumulate with the same row or the same mark, which the
//! pair judgment asks only of accesses it does not find disjoint.
//!
//! Through a call, a reference argument's accesses accumulate where the
//! callee's body accesses that parameter's referent only by accesses that
//! accumulate with one row, the chain of such calls acyclic: a summary per
//! callee and parameter, read from the callee's analysis phase in the same
//! inventory. A callee with none, or a chain that returns to itself, gives no
//! accumulation.

use std::collections::{HashMap, HashSet};

use super::super::state::accesses::{Access, AccessKind, Accessed};
use super::super::state::values::{Node, ValueId};
use super::super::state::{Point, State, StateFailure};
use super::{Accumulation, Program};
use crate::IrOperation;
use crate::ir::{
    IrAnalysisInstruction, IrBlockId, IrBooleanOperation, IrInstruction, IrIntegerOperation, IrPlaceId, IrRootKey,
    IrValueId,
};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::model::CheckedType;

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

/// A write that accumulates by an operation.
struct Folding {
    point: Point,
    written: ValueId,
    old: ValueId,
    row: &'static str,
}

/// The summaries of the calls of one inventory, kept across its functions.
pub(crate) struct Summaries<'a, 'p> {
    program: &'a Program<'p>,
    known: HashMap<(u32, usize), Option<&'static str>>,
    visiting: HashSet<(u32, usize)>,
}

impl<'a, 'p> Summaries<'a, 'p> {
    pub(crate) fn new(program: &'a Program<'p>) -> Self {
        Self {
            program,
            known: HashMap::new(),
            visiting: HashSet::new(),
        }
    }

    /// The row by which every access of `callee`'s body to the referent of
    /// its parameter at `position` accumulates, if one does.
    fn summary(&mut self, callee: u32, position: usize) -> Result<Option<&'static str>, StateFailure> {
        let key = (callee, position);
        if let Some(known) = self.known.get(&key) {
            return Ok(*known);
        }
        if !self.visiting.insert(key) {
            return Ok(None);
        }
        let summary = self.read(callee, position);
        self.visiting.remove(&key);
        let summary = summary?;
        self.known.insert(key, summary);
        Ok(summary)
    }

    fn read(&mut self, callee: u32, position: usize) -> Result<Option<&'static str>, StateFailure> {
        let program = self.program;
        let Some(body) = program.bodies.get(&callee) else {
            return Ok(None);
        };
        let Some(parameter) = body.function.parameters.get(position) else {
            return Ok(None);
        };
        let form = &body.form;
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
        let mut state = State::new(form, body.function.id, program.callees, program.types)?;
        let mut member = Vec::new();
        for (block, instructions) in form.blocks.iter().enumerate() {
            let block = IrBlockId(u32::try_from(block).map_err(|_| StateFailure("too many blocks".to_owned()))?);
            if !state.reachable(block) {
                continue;
            }
            for index in 0..instructions.instructions.len() {
                let point = Point { block, index };
                for (place, access) in state.accesses(point)?.into_iter().enumerate() {
                    member.push(Met {
                        point,
                        index: place,
                        access,
                    });
                }
            }
        }
        let tags = accumulating(&mut state, std::slice::from_ref(&member), Some(self))?;
        let mut rows = HashSet::new();
        for met in &member {
            if !met.access.place.may_reach(root) {
                continue;
            }
            match (tags.get(&(met.point, met.index)), &met.access.place) {
                (Some(Accumulation::Row(row)), Accessed::Path { .. }) => {
                    rows.insert(*row);
                }
                _ => return Ok(None),
            }
        }
        Ok(match rows.into_iter().collect::<Vec<_>>().as_slice() {
            [row] => Some(*row),
            _ => None,
        })
    }
}

/// The accumulating accesses of `members`, each member's judged by its own
/// accesses; through calls only where `summaries` is given.
pub(crate) fn accumulating(
    state: &mut State<'_>,
    members: &[Vec<Met>],
    mut summaries: Option<&mut Summaries<'_, '_>>,
) -> Result<Tags, StateFailure> {
    let form = state.form();
    let mut tags = Tags::new();
    for member in members {
        let mut foldings = Vec::new();
        for met in member {
            let instruction = &form.blocks[met.point.block.index()].instructions[met.point.index];
            match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Write { place, value, .. })
                    if met.access.kind == AccessKind::Write =>
                {
                    let written = state.class(*value)?;
                    if let Some(folding) = folding(state, met.point, *place, written)? {
                        tags.insert((met.point, met.index), Accumulation::Row(folding.row));
                        foldings.push(folding);
                    } else if storage_free(state, written, &mut HashMap::new()) {
                        tags.insert((met.point, met.index), Accumulation::Mark(written));
                    }
                }
                IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) => {
                    if let (Some(summaries), Some(argument)) = (summaries.as_deref_mut(), met.access.argument)
                        && let Some(row) = summaries.summary(call.callee.0, argument as usize)?
                    {
                        tags.insert((met.point, met.index), Accumulation::Row(row));
                    }
                }
                _ => {}
            }
        }
        for met in member {
            let instruction = &form.blocks[met.point.block.index()].instructions[met.point.index];
            let IrInstruction::Analysis(IrAnalysisInstruction::Read { result, .. }) = instruction else {
                continue;
            };
            let read = state.class(*result)?;
            let Some(row) = foldings.iter().find(|folding| folding.old == read).map(|folding| folding.row) else {
                continue;
            };
            if reaches_only_foldings(state, member, read, &foldings)? {
                tags.insert((met.point, met.index), Accumulation::Row(row));
            }
        }
    }
    Ok(tags)
}

/// The operation accumulation a write of `written` at `place` is, if it is
/// one: a row with an accumulation identity at the written type, one operand
/// the place's value before the write and the other not naming it.
fn folding(state: &mut State<'_>, point: Point, place: IrPlaceId, written: ValueId) -> Result<Option<Folding>, StateFailure> {
    let Node::Operation { row, operands } = state.node(written).clone() else {
        return Ok(None);
    };
    let Some(operation) = state.operation_row(row) else {
        return Ok(None);
    };
    let Some(row) = identity_row(operation, state.type_of(written)) else {
        return Ok(None);
    };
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
    Ok(Some(Folding {
        point,
        written,
        old,
        row,
    }))
}

/// The spelling of a row of the operation table that has an accumulation
/// identity at `ty` [OP-17].
fn identity_row(operation: &IrOperation, ty: Option<CheckedType>) -> Option<&'static str> {
    match (operation, ty?) {
        (IrOperation::Integer { operation, .. }, CheckedType::Integer(integer)) => Some(match operation {
            IrIntegerOperation::AddWrap => "+wrap",
            IrIntegerOperation::MultiplyWrap => "*wrap",
            IrIntegerOperation::AddSaturating if !integer.signed() => "+sat",
            IrIntegerOperation::Minimum => "imin",
            IrIntegerOperation::Maximum => "imax",
            IrIntegerOperation::BitAnd => "iand",
            IrIntegerOperation::BitOr => "ior",
            IrIntegerOperation::BitXor => "ixor",
            _ => return None,
        }),
        (IrOperation::Boolean { operation, .. }, CheckedType::Bool) => Some(match operation {
            IrBooleanOperation::And => "band",
            IrBooleanOperation::Or => "bor",
            IrBooleanOperation::ExclusiveOr => "bxor",
            IrBooleanOperation::Not => return None,
        }),
        _ => None,
    }
}

/// Whether `value` reads no storage: built of constants and literals alone.
fn storage_free(state: &State<'_>, value: ValueId, seen: &mut HashMap<ValueId, bool>) -> bool {
    if let Some(free) = seen.get(&value) {
        return *free;
    }
    seen.insert(value, false);
    let free = match state.node(value) {
        Node::Constant(_) => true,
        Node::Operation { operands, .. } => operands.iter().all(|operand| storage_free(state, *operand, seen)),
        Node::Construct { fields, .. } => fields.iter().all(|field| storage_free(state, *field, seen)),
        Node::Offset { value, .. } => storage_free(state, *value, seen),
        Node::Opaque(defined) => is_literal(state, *defined),
        _ => false,
    };
    seen.insert(value, free);
    free
}

/// Whether `value` is defined by a literal instruction.
fn is_literal(state: &State<'_>, value: IrValueId) -> bool {
    let form = state.form();
    form.blocks.iter().any(|block| {
        block.instructions.iter().any(|instruction| {
            matches!(
                instruction,
                IrInstruction::Analysis(IrAnalysisInstruction::Literal { result, .. }) if *result == value
            )
        })
    })
}

/// Whether `value` names `target`: is it, or is computed from it, or reads a
/// place at a subscript computed from it.
fn names(state: &State<'_>, value: ValueId, target: ValueId, seen: &mut HashMap<ValueId, bool>) -> bool {
    if value == target {
        return true;
    }
    if let Some(named) = seen.get(&value) {
        return *named;
    }
    seen.insert(value, false);
    let mut operands = Vec::new();
    match state.node(value) {
        Node::Operation { operands: values, .. } => operands.extend(values.iter().copied()),
        Node::Construct { fields, .. } => operands.extend(fields.iter().copied()),
        Node::Entry { path, .. } | Node::Leaf { path, .. } | Node::Header { path, .. } | Node::Fresh { path, .. } => {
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
        Node::Offset { value, .. } => operands.push(*value),
        Node::Opaque(_) | Node::Constant(_) | Node::Unspecified => {}
    }
    let named = operands.into_iter().any(|operand| names(state, operand, target, seen));
    seen.insert(value, named);
    named
}

/// Whether the value `read` reaches, in `member`, only foldings that take it
/// as their old value: the row's result each writes, and copies into a whole
/// binding, are the only uses that name it.
fn reaches_only_foldings(
    state: &mut State<'_>,
    member: &[Met],
    read: ValueId,
    foldings: &[Folding],
) -> Result<bool, StateFailure> {
    let form = state.form();
    let mut points = member.iter().map(|met| met.point).collect::<Vec<_>>();
    points.dedup();
    let mut seen = HashMap::new();
    let mut blocks = Vec::new();
    for point in &points {
        if !blocks.contains(&point.block) {
            blocks.push(point.block);
        }
        let instruction = &form.blocks[point.block.index()].instructions[point.index];
        let mut named = false;
        for operand in instruction.operands() {
            let class = state.class(operand)?;
            named |= names(state, class, read, &mut seen);
        }
        let place = match instruction {
            IrInstruction::Analysis(instruction) => instruction.place(),
            _ => None,
        };
        let mut subscripted = false;
        if let Some(place) = place {
            for operand in form.analysis.places[place.index()].operands() {
                let class = state.class(operand)?;
                subscripted |= names(state, class, read, &mut seen);
            }
        }
        if subscripted {
            return Ok(false);
        }
        if !named {
            continue;
        }
        let allowed = match instruction {
            IrInstruction::Define { result, .. } => {
                let result = state.class(*result)?;
                foldings.iter().any(|folding| folding.old == read && folding.written == result)
            }
            IrInstruction::Analysis(IrAnalysisInstruction::Write { place, value, .. }) => {
                let written = state.class(*value)?;
                foldings
                    .iter()
                    .any(|folding| folding.point == *point && folding.old == read && folding.written == written)
                    || (form.analysis.places[place.index()].steps.is_empty() && written == read)
            }
            IrInstruction::Analysis(IrAnalysisInstruction::Proof(_)) => true,
            _ => false,
        };
        if !allowed {
            return Ok(false);
        }
    }
    for block in blocks {
        for operand in form.blocks[block.index()].terminator.operands() {
            if state.is_content(operand) {
                continue;
            }
            let class = state.class(operand)?;
            if names(state, class, read, &mut seen) {
                return Ok(false);
            }
        }
    }
    Ok(true)
}
