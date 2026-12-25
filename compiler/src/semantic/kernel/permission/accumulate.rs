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
//! value reaches nothing else of the member. What it reaches is followed by
//! value: the results of the rows that take it, or a result of such a row,
//! as their old value; the writes of those results into the cell; and copies
//! of them into bindings the member itself declares, whose reads give the
//! same values and are followed in turn. Two places of one storage that may be
//! one cell, `cells[x]` and `cells[y]`, are followed together where the
//! writes of both take one row: where they are one cell the second write
//! takes the first one's result as its old value, and where they are two the
//! value does not reach it. A write into another cell, a copy
//! into a binding the member does not declare, an operand of any other
//! instruction, a subscript or a branch is something else. A read of one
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

use std::collections::{HashMap, HashSet};

use super::super::state::accesses::{Access, AccessKind, Accessed};
use super::super::state::values::{Node, ValueId};
use super::super::state::{Point, State, StateFailure};
use super::judge::iteration_roots;
use super::{Accumulation, Marked, Program};
use crate::ir::{
    IrAnalysisInstruction, IrBlockId, IrBooleanOperation, IrInstruction, IrIntegerOperation, IrPlaceId,
    IrRootId, IrRootKey, IrValueId,
};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::model::{CheckedType, CheckedValue};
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

/// A write that accumulates by an operation.
struct Folding {
    point: Point,
    /// The cell it writes.
    cell: Accessed,
    written: ValueId,
    old: ValueId,
    /// The operand of the row that is not the old value.
    added: ValueId,
    row: &'static str,
}

/// How a callee's body accesses the referent of one of its parameters.
#[derive(Clone, Debug)]
struct Summary {
    /// What every write of the referent accumulates by.
    by: Accumulation,
    /// Whether the body, or a call it passes the referent on to, reads a
    /// measure of the referent or of a part of it.
    reads_measure: bool,
}

/// The summaries of the calls of one inventory, kept across its functions.
pub(crate) struct Summaries<'a, 'p> {
    program: &'a Program<'p>,
    known: HashMap<(u32, usize), Option<Summary>>,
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

    /// How `callee`'s body accumulates the referent of its parameter at
    /// `position`, if it does.
    fn summary(&mut self, callee: u32, position: usize) -> Result<Option<Summary>, StateFailure> {
        let key = (callee, position);
        if let Some(known) = self.known.get(&key) {
            return Ok(known.clone());
        }
        if !self.visiting.insert(key) {
            return Ok(None);
        }
        let summary = self.read(callee, position);
        self.visiting.remove(&key);
        let summary = summary?;
        self.known.insert(key, summary.clone());
        Ok(summary)
    }

    fn read(&mut self, callee: u32, position: usize) -> Result<Option<Summary>, StateFailure> {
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
        let (mut points, mut member) = (Vec::new(), Vec::new());
        for (block, instructions) in form.blocks.iter().enumerate() {
            let block = IrBlockId(u32::try_from(block).map_err(|_| StateFailure("too many blocks".to_owned()))?);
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
        let tags = accumulating(&mut state, &[(points.as_slice(), member.as_slice())], Some(self))?;
        let mut by = HashSet::new();
        let mut reads_measure = false;
        for met in &member {
            if !met.access.place.may_reach(root) {
                continue;
            }
            if !matches!(met.access.place, Accessed::Places { .. }) {
                return Ok(None);
            }
            if let Some(accumulation) = tags.get(&(met.point, met.index)) {
                by.insert(accumulation.clone());
                let instruction = &form.blocks[met.point.block.index()].instructions[met.point.index];
                if let (Some(callee), Some(argument)) = (called(instruction), met.access.argument) {
                    let passed = self.summary(callee, argument as usize)?;
                    reads_measure |= passed.is_some_and(|passed| passed.reads_measure);
                }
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
            IrAnalysisInstruction::Call { call, .. } | IrAnalysisInstruction::ContextStart { call, .. },
        ) => Some(call.callee.0),
        _ => None,
    }
}

/// Whether the type of a constant, or of a part of it, has a measure
/// [TYPE-12]: an array's does.
fn has_measure(value: &CheckedValue) -> bool {
    match value {
        CheckedValue::Array { .. } => true,
        CheckedValue::Struct { fields, .. } => fields.iter().any(has_measure),
        _ => value.ty().measured().is_some(),
    }
}

/// The accumulating accesses of `members`, each member's instructions at
/// its points judged with its own accesses; through calls only where
/// `summaries` is given.
pub(crate) fn accumulating(
    state: &mut State<'_>,
    members: &[(&[Point], &[Met])],
    mut summaries: Option<&mut Summaries<'_, '_>>,
) -> Result<Tags, StateFailure> {
    let form = state.form();
    let mut tags = Tags::new();
    for &(points, member) in members {
        let own = iteration_roots(state, points);
        let mut foldings = Vec::new();
        for met in member {
            let instruction = &form.blocks[met.point.block.index()].instructions[met.point.index];
            match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Write { place, value, .. })
                    if met.access.kind == AccessKind::Write =>
                {
                    let written = state.class(*value)?;
                    if let Some(folding) = folding(state, met, *place, written)? {
                        tags.insert((met.point, met.index), Accumulation::Row(folding.row));
                        foldings.push(folding);
                    } else if storage_free(state, written, &mut HashMap::new()) {
                        let marked = marked(state, written)?;
                        tags.insert((met.point, met.index), Accumulation::Mark(marked));
                    }
                }
                _ => {
                    if let (Some(callee), Some(summaries), Some(argument)) =
                        (called(instruction), summaries.as_deref_mut(), met.access.argument)
                        && let Some(summary) = summaries.summary(callee, argument as usize)?
                    {
                        tags.insert((met.point, met.index), summary.by);
                    }
                }
            }
        }
        for met in member {
            let instruction = &form.blocks[met.point.block.index()].instructions[met.point.index];
            let IrInstruction::Analysis(IrAnalysisInstruction::Read { result, .. }) = instruction else {
                continue;
            };
            // A read accumulates only the cell it reads, by that cell's
            // accumulating writes [PAR-4].
            if !matches!(met.access.place, Accessed::Places { .. }) {
                continue;
            }
            let of_cell = foldings
                .iter()
                .filter(|folding| folding.cell == met.access.place)
                .collect::<Vec<_>>();
            let read = state.class(*result)?;
            let Some(row) = of_cell.iter().find(|folding| folding.old == read).map(|folding| folding.row) else {
                continue;
            };
            let others = foldings
                .iter()
                .filter(|folding| folding.row == row && folding.cell != met.access.place)
                .collect::<Vec<_>>();
            if reaches_only_foldings(state, points, &own, read, (of_cell, &others))? {
                tags.insert((met.point, met.index), Accumulation::Row(row));
            }
        }
    }
    Ok(tags)
}

/// The operation accumulation the write `met` of `written` at `place` is, if
/// it is one: a row with an accumulation identity at the written type, one
/// operand the place's value before the write and the other not naming it.
fn folding(state: &mut State<'_>, met: &Met, place: IrPlaceId, written: ValueId) -> Result<Option<Folding>, StateFailure> {
    let point = met.point;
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
    Ok(Some(Folding {
        point,
        cell: met.access.place.clone(),
        written,
        old,
        added: other,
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

/// Whether `value` reads no storage: built of constants, literals and whole
/// const items alone.
fn storage_free(
    state: &State<'_>,
    value: ValueId,
    seen: &mut HashMap<ValueId, bool>,
) -> bool {
    if let Some(free) = seen.get(&value) {
        return *free;
    }
    seen.insert(value, false);
    let free = match state.node(value) {
        Node::Constant(_) | Node::ConstGeneric(_) | Node::DerivedConst(_) | Node::NamedConst(_) => true,
        Node::Operation { operands, .. } => operands
            .iter()
            .all(|operand| storage_free(state, *operand, seen)),
        Node::Construct { fields, .. } => fields
            .iter()
            .all(|field| storage_free(state, *field, seen)),
        Node::Sum { terms, .. } => terms.iter().all(|(value, _)| storage_free(state, *value, seen)),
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
        block.instructions.iter().find_map(|instruction| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Literal { result, value: checked }) if *result == value => {
                Some(checked)
            }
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
        block.instructions.iter().find_map(|instruction| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Literal { result, value }) if *value == checked => {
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
            CheckedValue::Array { elements: values, .. } | CheckedValue::Struct { fields: values, .. } => {
                values.iter().all(fixed)
            }
            CheckedValue::Unit | CheckedValue::Bool(_) | CheckedValue::Integer { .. } | CheckedValue::Float { .. } => true,
        }
    }
    let checked = match state.node(value) {
        Node::Operation { row, operands } if operands.is_empty() => match state.operation_row(*row)? {
            IrOperation::Constant(constant) => match *constant {
                IrConstant::Unit => CheckedValue::Unit,
                IrConstant::Bool(value) => CheckedValue::Bool(value),
                IrConstant::Integer { ty, bits } | IrConstant::Float { ty, bits } => match checked_type(state, ty)? {
                    CheckedType::Integer(ty) => CheckedValue::Integer { ty, bits },
                    CheckedType::Float(ty) => CheckedValue::Float { ty, bits },
                    _ => return None,
                },
            },
            _ => return None,
        },
        Node::NamedConst(_) => match state.declared_values(value).as_deref() {
            Some([declared]) => (*declared).clone(),
            _ => return None,
        },
        Node::Opaque(defined) => literal(state, *defined)?.clone(),
        Node::Construct { variant: None, fields, .. } => CheckedValue::Struct {
            ty: state.type_of(value)?,
            fields: fields.iter().map(|field| constant(state, *field)).collect::<Option<Vec<_>>>()?,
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
        Node::Sum { terms, .. } => operands.extend(terms.iter().map(|(value, _)| *value)),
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
        | Node::DerivedConst(_)
        | Node::NamedConst(_)
        | Node::Unspecified
        | Node::Iteration(_)
        | Node::Binder(_)
        | Node::Target { .. } => {}
        #[cfg(test)]
        Node::WaitParameter(_) => {}
    }
    let named = operands.into_iter().any(|operand| names(state, operand, target, seen));
    seen.insert(value, named);
    named
}

/// What the value of a place before a write is followed by: the value read,
/// the values it reaches, and what is known of the values met.
struct Followed<'v> {
    read: ValueId,
    chain: &'v HashSet<ValueId>,
    /// Whether each value names `read`.
    named: &'v mut HashMap<ValueId, bool>,
    /// Whether each value is read back.
    back: HashMap<ValueId, bool>,
}

impl Followed<'_> {
    /// Whether `old`, a place's value before a write, reads back a value the
    /// read one reaches where the place is the one that value was written to,
    /// and names the read value in no other way.
    fn read_back(&mut self, state: &State<'_>, old: ValueId) -> bool {
        if let Some(back) = self.back.get(&old) {
            return *back;
        }
        self.back.insert(old, false);
        let Node::Cond { conditions, then, otherwise } = state.node(old) else {
            return false;
        };
        let tested = conditions
            .iter()
            .flat_map(|condition| condition.operands())
            .any(|operand| names(state, operand, self.read, self.named));
        if tested {
            return false;
        }
        let carried = [*then, *otherwise].map(|arm| (arm, self.chain.contains(&arm) || self.read_back(state, arm)));
        let back = carried.iter().any(|(_, carried)| *carried)
            && carried
                .iter()
                .all(|(arm, carried)| *carried || !names(state, *arm, self.read, self.named));
        self.back.insert(old, back);
        back
    }
}

/// Whether the value `read` reaches, in the member at `points`, only
/// `foldings`, its cell's, and those of `others`, which write other places by
/// the same row, that take it as their old value and not as their other
/// operand. The values it reaches are `read`, each folding's result whose old
/// value is one of them, and what another place's old value is where that
/// place is the cell; the only uses that name `read` are those rows, the
/// writes of those values by foldings, an earlier one's that `read` reads back
/// included, and copies of them into a whole binding the member declares, one
/// of `own`.
fn reaches_only_foldings(
    state: &mut State<'_>,
    points: &[Point],
    own: &HashSet<IrRootId>,
    read: ValueId,
    (mut foldings, others): (Vec<&Folding>, &[&Folding]),
) -> Result<bool, StateFailure> {
    let mut chain = HashSet::from([read]);
    let mut seen = HashMap::new();
    loop {
        let before = chain.len();
        for other in others {
            if chain.contains(&other.written) {
                continue;
            }
            let mut followed = Followed { read, chain: &chain, named: &mut seen, back: HashMap::new() };
            if followed.read_back(state, other.old) {
                chain.extend([other.old, other.written]);
                foldings.push(*other);
            }
        }
        for folding in &foldings {
            if chain.contains(&folding.old) {
                chain.insert(folding.written);
            }
        }
        if chain.len() == before {
            break;
        }
    }
    if foldings
        .iter()
        .any(|folding| chain.contains(&folding.old) && names(state, folding.added, read, &mut seen))
    {
        return Ok(false);
    }
    let form = state.form();
    let mut blocks = Vec::new();
    for point in points {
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
                foldings
                    .iter()
                    .any(|folding| chain.contains(&folding.old) && folding.written == result)
            }
            IrInstruction::Analysis(IrAnalysisInstruction::Write { place, value, .. }) => {
                let written = state.class(*value)?;
                let place = &form.analysis.places[place.index()];
                chain.contains(&written)
                    && (foldings
                        .iter()
                        .any(|folding| folding.point == *point && folding.written == written)
                        || (place.steps.is_empty() && own.contains(&place.base)))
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
