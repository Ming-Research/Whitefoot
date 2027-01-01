//! The table: the value a content holds at a path, from how the content was
//! defined, and the value class of every value of the function.
//!
//! A read is a lookup. A write gives its root a new content that holds the
//! written value at the written path, keeps every path [`compare`] finds
//! disjoint, holds a conditional value where the two paths meet only under a
//! condition, and a new value everywhere else; a path above the write is the
//! new content's own aggregate, whose parts are each looked up. A write
//! through a reference that names one of several places leaves, at each, what
//! a write there leaves under the condition that selects that place, and the
//! value before it elsewhere (`targets`). Where such writes leave more
//! conditional values at a path than a problem holds atoms, the content
//! holds a value over that ceiling there (`reading`). A call writes its row's substituted
//! paths with new values, or does what its storage row's Result value cell
//! says. A rebinding changes only the reference variable; a hold renews its
//! root. A join keeps a value every arm gives and selects by arm otherwise
//! (past the ceiling, `unread`), and a loop header keeps the entry value of a
//! path no write in the loop may reach. A storage row changes of the places its declared row writes only
//! those its Result cells do not give unchanged [STATE-3, OP-17]: a growth the
//! capacity, a row at a ring's front all but the capacity, and a row at an
//! index no slot below it. A header reads the same description of the first
//! two as the state after the row (`StorageRow::changes`); it keeps no slot
//! for the third, since a header's subscript stands for any offset [STATE-5].

use std::borrow::Cow;
use std::collections::HashMap;

use super::super::number::Num;
use super::accesses::{AccessKind, Accessed};
use super::compare::{Meet, Overlap, Tails, compare, in_bases, may_change, may_overlap};
use super::graph::Def;
use super::rows::{GivenResult, MeasureAfter, StorageRow, Term};
use super::sums::integer_constant;
use super::targets::{Arm, Naming, Offset, Placed, Raw, RawPath, Target, WriteFold};
use super::types::{Named, Types};
use super::unread::Inputs;
use super::values::{Condition, Node, Path, Step, Taken, Unread, ValueId, Values};
use super::{Point, State, StateFailure};
use crate::IrOperation;
use crate::ir::{
    IrAnalysisCall, IrAnalysisInstruction, IrInstruction, IrIntegerOperation, IrParameterOf,
    IrPlaceId, IrRootId, IrRootKey, IrType, IrValueId,
};
use crate::semantic::calls::Entries;
use crate::semantic::model::{
    CheckedConst, CheckedMeasure, CheckedType, CheckedValue, IntegerType, MeasureCell,
};
use crate::semantic::place_graph::PlaceId;
use crate::semantic::places::WindowPart;

/// How the subscripts of a path become values.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum Subscripts {
    /// The value each subscript captures ([`State::subscript_value`]).
    Classes,
    /// One unknown value for every subscript and for the unknown steps of a
    /// loop-carried reference, which so equal no other: a loop header asks only
    /// whether a path is disjoint from what its loop writes, which no
    /// subscript's value decides, and so reads no value of the loop.
    Unspecified,
}

/// What one content's definition says of one path.
#[derive(Clone, Copy)]
pub(super) enum Looked {
    /// The value.
    Value(ValueId),
    /// Whatever the previous content holds there.
    Through(IrValueId),
    /// More conditional values than a problem holds atoms [DER-2].
    Over,
}

/// What a write leaves at a path.
enum Written {
    New,
    Value(ValueId),
    /// What the path of another content holds, read only where the write
    /// gives the value asked for.
    Held(IrValueId, Path),
    /// Written to a window's slots from its length on, at a [`Step::Part`]:
    /// the elements of the window `from` names, as it stood at `at`, slot `k`
    /// taking the one at `k` and the sum of `shift` [OP-17].
    Moved {
        from: Naming,
        at: Point,
        shift: Vec<(ValueId, Num)>,
    },
}

/// The paths a write writes, each with what it leaves there.
type Writes = Vec<(Path, Written)>;

/// A reference argument a call writes through.
struct WrittenArgument {
    position: usize,
    namings: Vec<Naming>,
    /// The places it may write, at the row's `entries` below the one it
    /// names.
    nodes: Vec<PlaceId>,
    entries: Vec<RawPath>,
}

impl State<'_> {
    /// The value class of `value`.
    pub(crate) fn class(&mut self, value: IrValueId) -> Result<ValueId, StateFailure> {
        if let Some(class) = self.classes.get(&value) {
            return Ok(*class);
        }
        if !self.classing.insert(value) {
            return Err(StateFailure(format!(
                "the class of value {} depends on itself",
                value.0
            )));
        }
        let class = self.class_of(value);
        self.classing.remove(&value);
        let class = class?;
        self.classes.insert(value, class);
        if let Some(ty) = self.value_type(value) {
            // A range parameter's content carries its element type in the
            // IR. The content itself names the entire run, even at a join.
            let named = if self
                .graph
                .content_roots
                .get(&value)
                .is_some_and(|root| self.runs.contains(root))
            {
                Named::Run(ty)
            } else {
                Named::Value(ty)
            };
            self.values.note_named(class, named)?;
        }
        Ok(class)
    }

    /// A value's checked type.
    pub(super) fn value_type(&self, value: IrValueId) -> Option<CheckedType> {
        match self.form.values.get(value.index())? {
            IrType::Checked(ty) => self.form.analysis.types.get(ty.index()).copied(),
            _ => None,
        }
    }

    fn class_of(&mut self, value: IrValueId) -> Result<ValueId, StateFailure> {
        let form = self.form;
        match self.graph.defs.get(value.index()).copied().flatten() {
            None if self.is_content(value) => self.leaf(value, Vec::new()),
            None => Err(StateFailure(format!("value {} has no definition", value.0))),
            Some(Def::Parameter { block, slot }) => {
                let role = form.blocks[block]
                    .parameter_roles
                    .get(slot)
                    .ok_or_else(|| {
                        StateFailure(format!("block {block} has a parameter with no role"))
                    })?;
                match role.of {
                    IrParameterOf::Content(_) => self.leaf(value, Vec::new()),
                    IrParameterOf::Delivered => {
                        let mut arms = Vec::new();
                        for edge in self.graph.arms(block) {
                            let argument = *edge.arguments.get(slot).ok_or_else(|| {
                                StateFailure(format!("a jump to block {block} lacks an argument"))
                            })?;
                            arms.push(self.class(argument)?);
                        }
                        self.select(block, arms)
                    }
                }
            }
            Some(Def::Instruction { block, index }) => {
                let point = Point::at(block, index)?;
                match &form.blocks[block].instructions[index] {
                    IrInstruction::Define { operation, .. } => self.operation(operation),
                    IrInstruction::Analysis(instruction) => {
                        self.instruction_class(value, point, instruction)
                    }
                    IrInstruction::IndexedMark { .. }
                    | IrInstruction::StoreSlice { .. }
                    | IrInstruction::Store { .. }
                    | IrInstruction::Drops(_) => Err(StateFailure(format!(
                        "value {} is defined by a run-phase instruction",
                        value.0
                    ))),
                }
            }
        }
    }

    fn operation(&mut self, operation: &IrOperation) -> Result<ValueId, StateFailure> {
        let operands = operation.operands();
        let mut classes = Vec::with_capacity(operands.len());
        for operand in operands {
            classes.push(self.class(operand)?);
        }
        self.apply_row(operation, classes)
    }

    fn instruction_class(
        &mut self,
        value: IrValueId,
        point: Point,
        instruction: &IrAnalysisInstruction,
    ) -> Result<ValueId, StateFailure> {
        match instruction {
            IrAnalysisInstruction::ContextStart { .. }
            | IrAnalysisInstruction::ContextAwait { .. } => {
                Ok(self.values.intern(Node::Opaque(value)))
            }
            IrAnalysisInstruction::EntryContent { .. }
            | IrAnalysisInstruction::Write { .. }
            | IrAnalysisInstruction::Rebind { .. }
            | IrAnalysisInstruction::Hold { .. } => self.leaf(value, Vec::new()),
            IrAnalysisInstruction::Call { result, call } => {
                if *result == value {
                    self.call_result(point, call, value)
                } else {
                    self.leaf(value, Vec::new())
                }
            }
            IrAnalysisInstruction::Read { place, .. }
            | IrAnalysisInstruction::Take { place, .. } => {
                match self.place_value(point, *place)? {
                    Some(class) => Ok(class),
                    None => Ok(self.values.intern(Node::Opaque(value))),
                }
            }
            // [MSR-6] every read of a const generic is the one symbolic
            // constant it is at the symbolic instance.
            IrAnalysisInstruction::Literal {
                value: CheckedValue::ConstGeneric { declaration, ty },
                ..
            } => self.const_generic(*declaration, *ty),
            IrAnalysisInstruction::Literal {
                value:
                    CheckedValue::NumericIdentity {
                        ty: CheckedType::GenericInt(parameter),
                        one,
                    },
                ..
            } => {
                let value = self.values.intern(Node::Identity {
                    parameter: *parameter,
                    one: *one,
                });
                self.values
                    .note_type(value, CheckedType::GenericInt(*parameter))?;
                Ok(value)
            }
            IrAnalysisInstruction::Literal { .. } | IrAnalysisInstruction::Borrow { .. } => {
                Ok(self.values.intern(Node::Opaque(value)))
            }
            IrAnalysisInstruction::Construct {
                nominal,
                variant,
                fields,
                ..
            } => {
                let mut classes = Vec::with_capacity(fields.len());
                for field in fields {
                    classes.push(self.class(*field)?);
                }
                Ok(self.values.intern(Node::Construct {
                    nominal: *nominal,
                    variant: *variant,
                    fields: classes,
                }))
            }
            IrAnalysisInstruction::Destructure {
                value: whole,
                variant,
                fields,
                ..
            } => {
                let (ordinal, _) = fields
                    .iter()
                    .find(|(_, field)| *field == value)
                    .ok_or_else(|| {
                        StateFailure(format!("value {} is no field it destructures", value.0))
                    })?;
                let step = match variant {
                    Some(variant) => Step::Payload {
                        variant: *variant,
                        field: *ordinal,
                    },
                    None => Step::Field(*ordinal),
                };
                let whole = self.class(*whole)?;
                self.sub(whole, vec![step])
            }
            IrAnalysisInstruction::Project {
                value: whole, step, ..
            } => {
                let whole = self.class(*whole)?;
                let start = self.values.named(whole);
                let path = match Raw::of(*step) {
                    Some(step) => self.convert(start, &[step], None)?,
                    None => None,
                };
                match path {
                    Some(path) => self.sub(whole, path),
                    None => Ok(self.values.intern(Node::Opaque(value))),
                }
            }
            IrAnalysisInstruction::Await { .. }
            | IrAnalysisInstruction::Release { .. }
            | IrAnalysisInstruction::Discard { .. }
            | IrAnalysisInstruction::Proof(_) => Err(StateFailure(format!(
                "value {} is defined by an instruction that defines none",
                value.0
            ))),
            // The expansion's placeholders, which the lowering rewrites put
            // in after the analysis phase this state is formed over.
            IrAnalysisInstruction::ContextJoin { .. }
            | IrAnalysisInstruction::Atomic(_)
            | IrAnalysisInstruction::ByteProbe { .. }
            | IrAnalysisInstruction::LoopSplit { .. }
            | IrAnalysisInstruction::GuardedCall { .. } => Err(StateFailure(format!(
                "value {} is defined by an instruction of a later phase",
                value.0
            ))),
        }
    }

    /// A call's result: the value its storage row hands over, or a new value.
    fn call_result(
        &mut self,
        point: Point,
        call: &IrAnalysisCall,
        value: IrValueId,
    ) -> Result<ValueId, StateFailure> {
        let row = self.storage_row(call)?;
        let handed = match row {
            Some(StorageRow::TakeBack | StorageRow::RemoveAt | StorageRow::TakeFront) => {
                self.handed_over(point, call, row)?
            }
            _ => None,
        };
        Ok(match handed {
            Some(handed) => handed,
            None => self.own_result(call, value)?,
        })
    }

    /// A new value for a call's result, with the argument it holds where the
    /// callee is a construction given one [STATE-3, OP-13].
    fn own_result(
        &mut self,
        call: &IrAnalysisCall,
        value: IrValueId,
    ) -> Result<ValueId, StateFailure> {
        let result = self.values.intern(Node::Opaque(value));
        if call.formal_effects.is_none()
            && let Some(given) = self
                .callees
                .get(call.callee.0 as usize)
                .and_then(|callee| callee.given_result)
            && let Some(position) = given.argument()
        {
            let argument = call.arguments.get(position).ok_or_else(|| {
                StateFailure(format!(
                    "callee {} lacks argument {position}",
                    call.callee.0
                ))
            })?;
            let held = self.class(argument.value)?;
            self.given.insert(result, (given, held));
        }
        Ok(result)
    }

    /// Where `path` below `value` leads into what a construction was given:
    /// that argument's value and the path below it.
    pub(super) fn given_below(
        &mut self,
        value: ValueId,
        path: &[Step],
    ) -> Result<Option<(ValueId, Path)>, StateFailure> {
        let (result, above) = match self.values.node(value) {
            Node::Sub { value, path } => (*value, path.as_slice()),
            _ => (value, [].as_slice()),
        };
        let Some((given, held)) = self.given.get(&result).copied() else {
            return Ok(None);
        };
        let full = [above, path].concat();
        let full = self.element_path(&full)?;
        Ok(given.below(&full).map(|rest| (held, rest.to_vec())))
    }

    /// The content of the box or the frozen object `value`, a construction's
    /// result.
    pub(crate) fn given_content(&self, value: ValueId) -> Option<ValueId> {
        match self.given.get(&value) {
            Some((GivenResult::Content, held)) => Some(*held),
            _ => None,
        }
    }

    /// Whether `value` is a construction's result that holds an argument, or
    /// a part of one's own.
    pub(super) fn is_given(&self, value: ValueId) -> bool {
        let result = match self.values.node(value) {
            Node::Sub { value, .. } => *value,
            _ => value,
        };
        self.given.contains_key(&result)
    }

    /// The element a taking storage row hands over: the last filled one, the
    /// one at the index, or the first.
    fn handed_over(
        &mut self,
        point: Point,
        call: &IrAnalysisCall,
        row: Option<StorageRow>,
    ) -> Result<Option<ValueId>, StateFailure> {
        let Some(naming) = self.argument_naming(call, 0)? else {
            return Ok(None);
        };
        let taken = match row {
            Some(StorageRow::TakeBack) => Taken::Last,
            Some(StorageRow::RemoveAt) => match call.arguments.get(1) {
                Some(index) => Taken::At(self.class(index.value)?),
                None => return Ok(None),
            },
            _ => Taken::First,
        };
        self.taken(&naming, point, taken)
    }

    /// The storage row a call's callee is, for a direct call.
    pub(crate) fn storage_row(
        &self,
        call: &IrAnalysisCall,
    ) -> Result<Option<StorageRow>, StateFailure> {
        let callee = self
            .callees
            .get(call.callee.0 as usize)
            .ok_or_else(|| StateFailure(format!("callee {} has no row", call.callee.0)))?;
        Ok(if call.formal_effects.is_none() {
            callee.storage_row
        } else {
            None
        })
    }

    /// The value a content holds at a path: at a measure its type's cell
    /// fixes, that constant [MSR-1, TYPE-12].
    pub(crate) fn leaf(&mut self, content: IrValueId, path: Path) -> Result<ValueId, StateFailure> {
        if let Some((step @ Step::Measure(measure), prefix)) = path.split_last() {
            let measured = self.place_named(content, prefix)?;
            // A loop header can name the length of a reference holder.
            // Read its incoming reference at formation [REF-4], since the
            // holder itself has no storage beneath it.
            if measured.is_none()
                && prefix.is_empty()
                && let Some(length) = self.reference_measure(content, *measure)?
            {
                return Ok(length);
            }
            if let Some(constant) = self.fixed_constant(measured, step)? {
                return Ok(constant);
            }
        }
        let mut passed = Vec::new();
        let mut current = content;
        let (value, tally) = loop {
            let key = (current, path.clone());
            if let Some(value) = self.leaves.get(&key) {
                break (*value, self.tallies.get(&key).cloned().unwrap_or_default());
            }
            if !self.looking.insert(key.clone()) {
                for content in &passed {
                    self.looking.remove(&(*content, path.clone()));
                }
                return Err(StateFailure(format!(
                    "the value of content {} depends on itself",
                    current.0
                )));
            }
            passed.push(current);
            self.begin_counting();
            let looked = self.look(current, &path);
            let tally = self.end_counting();
            match looked {
                Ok(Looked::Through(previous)) => current = previous,
                Ok(Looked::Value(value)) => {
                    break self.settle_leaf(current, &path, Some(value), tally);
                }
                Ok(Looked::Over) => break self.settle_leaf(current, &path, None, tally),
                Err(failure) => {
                    for content in &passed {
                        self.looking.remove(&(*content, path.clone()));
                    }
                    return Err(failure);
                }
            }
        };
        for content in passed {
            let key = (content, path.clone());
            self.looking.remove(&key);
            if !tally.is_empty() {
                self.tallies.insert(key.clone(), tally.clone());
            }
            self.leaves.insert(key, value);
        }
        if let Some(named) = self.place_named(content, &path)? {
            self.values.note_named(value, named)?;
        }
        Ok(value)
    }

    /// The value or run `path` names below a storage root. A reference
    /// variable's content names neither.
    pub(super) fn place_named(
        &self,
        content: IrValueId,
        path: &[Step],
    ) -> Result<Option<Named>, StateFailure> {
        let root = self
            .graph
            .content_roots
            .get(&content)
            .ok_or_else(|| StateFailure(format!("value {} is no content", content.0)))?;
        match self.root_named(*root)? {
            Some(named) => Ok(Some(
                self.types
                    .walk(named, path, |value| self.values.named(value))?,
            )),
            None => Ok(None),
        }
    }

    /// What a storage root names: a value of the root's type, or, for the
    /// storage a range-reference parameter names, a run of elements of that
    /// type. A reference variable's root holds a path, and names neither.
    pub(super) fn root_named(&self, root: IrRootId) -> Result<Option<Named>, StateFailure> {
        let entry =
            self.form.analysis.roots.get(root.index()).ok_or_else(|| {
                StateFailure(format!("root {} is not in the function", root.index()))
            })?;
        let ty = self
            .form
            .analysis
            .types
            .get(entry.ty.index())
            .copied()
            .ok_or_else(|| {
                StateFailure(format!(
                    "root type {} is not in the function",
                    entry.ty.index()
                ))
            })?;
        Ok(match entry.key {
            IrRootKey::Storage(_) if self.runs.contains(&root) => Some(Named::Run(ty)),
            IrRootKey::Storage(_) => Some(Named::Value(ty)),
            IrRootKey::Holder(_) => None,
        })
    }

    fn fresh(&mut self, content: IrValueId, path: &[Step]) -> Result<ValueId, StateFailure> {
        let path = self.element_path(path)?;
        Ok(self.values.intern(Node::Fresh { content, path }))
    }

    fn aggregate(&mut self, content: IrValueId, path: &[Step]) -> ValueId {
        self.values.intern(Node::Leaf {
            content,
            path: path.to_vec(),
        })
    }

    /// What `content`'s definition says of `path`.
    pub(super) fn look(
        &mut self,
        content: IrValueId,
        path: &[Step],
    ) -> Result<Looked, StateFailure> {
        // A counted loop's binder at its header is a value of its own, and not
        // the value the entry passes, also where no backedge returns [STATE-5].
        if self.graph.binders.contains(&content) {
            return Ok(Looked::Value(self.header_value(content, path)?));
        }
        let form = self.form;
        let root = self
            .graph
            .content_roots
            .get(&content)
            .copied()
            .ok_or_else(|| StateFailure(format!("value {} is no content", content.0)))?;
        let previous = self.graph.previous.get(&content).copied();
        match self.graph.defs.get(content.index()).copied().flatten() {
            // One an overlapped member begins with (`Graph::resume`).
            None => Ok(Looked::Value(self.fresh(content, path)?)),
            Some(Def::Parameter { block, slot }) => {
                if self.graph.is_header(block) {
                    self.header(content, block, slot, root, path)
                } else {
                    let mut contents = Vec::new();
                    for edge in self.graph.arms(block) {
                        contents.push(*edge.arguments.get(slot).ok_or_else(|| {
                            StateFailure(format!("a jump to block {block} lacks an argument"))
                        })?);
                    }
                    self.set_aside(block, &mut contents)?;
                    // A reference variable's value says which places it
                    // names, and is no value a problem opens.
                    let holds_value = self.root_named(root)?.is_some();
                    let mut inputs = Inputs::default();
                    for argument in &contents {
                        let value = self.counted_leaf(*argument, path.to_vec())?;
                        if !holds_value {
                            inputs.push(value);
                        } else if self.gather(&mut inputs, value) {
                            return Ok(Looked::Value(
                                self.joined_past(block, &contents, path, inputs)?,
                            ));
                        }
                    }
                    Ok(Looked::Value(self.select(block, inputs.formed())?))
                }
            }
            Some(Def::Instruction { block, index }) => {
                let point = Point::at(block, index)?;
                let IrInstruction::Analysis(instruction) = &form.blocks[block].instructions[index]
                else {
                    return Err(StateFailure(format!(
                        "content {} is no analysis result",
                        content.0
                    )));
                };
                if self.reaches_states_held_together(root, instruction) {
                    return Ok(Looked::Value(self.fresh(content, path)?));
                }
                match instruction {
                    IrAnalysisInstruction::EntryContent { root, .. } => {
                        let path = self.element_path(path)?;
                        Ok(Looked::Value(
                            self.values.intern(Node::Entry { root: *root, path }),
                        ))
                    }
                    IrAnalysisInstruction::Write { place, value, .. } => {
                        self.written(content, root, previous, (point, *place), *value, path)
                    }
                    IrAnalysisInstruction::Call { call, .. }
                    | IrAnalysisInstruction::ContextStart { call, .. } => {
                        self.called(content, root, previous, point, call, path)
                    }
                    IrAnalysisInstruction::Rebind { value, .. } => {
                        let value = self.class(*value)?;
                        Ok(Looked::Value(self.sub(value, path.to_vec())?))
                    }
                    IrAnalysisInstruction::Hold { .. } => {
                        Ok(Looked::Value(self.fresh(content, path)?))
                    }
                    _ => Err(StateFailure(format!(
                        "content {} is defined by an instruction that writes no root",
                        content.0
                    ))),
                }
            }
        }
    }

    /// Whether `instruction` writes `root`, a state an atomic statement
    /// holds, and may write another state that statement holds: two targets
    /// of one statement may name one object, so a write through one target
    /// may change what the other's root holds.
    pub(super) fn reaches_states_held_together(
        &self,
        root: IrRootId,
        instruction: &IrAnalysisInstruction,
    ) -> bool {
        if !matches!(
            instruction,
            IrAnalysisInstruction::Write { .. } | IrAnalysisInstruction::Call { .. }
        ) {
            return false;
        }
        self.held_in.get(&root).is_some_and(|statement| {
            instruction
                .new_contents()
                .iter()
                .any(|write| write.root != root && self.held_in.get(&write.root) == Some(statement))
        })
    }

    /// A write's new content at `path`.
    fn written(
        &mut self,
        content: IrValueId,
        root: IrRootId,
        previous: Option<IrValueId>,
        (point, place): (Point, IrPlaceId),
        value: IrValueId,
        path: &[Step],
    ) -> Result<Looked, StateFailure> {
        let Some(naming) = self.place_naming(place, point, usize::MAX)? else {
            return Ok(Looked::Value(self.fresh(content, path)?));
        };
        if let Some(targets) = self.placed(std::slice::from_ref(&naming))? {
            // Of the roots the reference may name, the join's remaining
            // inputs name another [STATE-4]: this one is not written.
            if targets.iter().all(|(target, _)| *target != root) {
                return self.through(content, previous, path);
            }
            return match self.written_at(content, root, previous, &targets, value, path)? {
                Some(looked) => Ok(looked),
                None => Ok(Looked::Value(self.fresh(content, path)?)),
            };
        }
        let namings = vec![naming];
        let Some(nodes) = self.written_nodes(root, &namings, &[])? else {
            return Ok(Looked::Value(self.fresh(content, path)?));
        };
        let fold = self.write_fold(content, root, path, &nodes, &[])?;
        if fold.above {
            return Ok(Looked::Value(fold.aggregate));
        }
        let left = self.fold(namings, &fold, &mut |state, arm| match arm {
            Arm::Places(targets) if targets.iter().any(|(target, _)| *target == root) => {
                match state.written_at(content, root, previous, targets, value, path)? {
                    Some(looked) => state.looked(looked, path).map(Some),
                    None => Ok(None),
                }
            }
            _ => state.kept(content, previous, path).map(Some),
        })?;
        Ok(match self.folded(left, &fold) {
            Some(looked) => looked,
            None => Looked::Value(self.fresh(content, path)?),
        })
    }

    /// The fold of a write that gives `root` the content `content`, at
    /// `path`, through references to the places of `nodes`, whose conditional
    /// values count from now on.
    fn write_fold<'e>(
        &mut self,
        content: IrValueId,
        root: IrRootId,
        path: &[Step],
        nodes: &[PlaceId],
        entries: &'e [RawPath],
    ) -> Result<WriteFold<'e>, StateFailure> {
        self.count_conditions();
        // A slice's element lies above what is written below its slot in the
        // base [REF-4].
        let above = self
            .read_forms(path)?
            .iter()
            .any(|form| self.lies_above(root, form, nodes));
        Ok(WriteFold {
            path: self.places.path(root, path),
            aggregate: self.aggregate(content, path),
            above,
            entries,
        })
    }

    /// What a fold that gave `left` says of its path; `None` where it gave no
    /// value. Past the ceiling, a path above a written place is still the
    /// content's own aggregate.
    fn folded(&self, left: Option<ValueId>, fold: &WriteFold<'_>) -> Option<Looked> {
        if left != Some(fold.aggregate) && self.over() {
            return Some(if fold.above {
                Looked::Value(fold.aggregate)
            } else {
                Looked::Over
            });
        }
        left.map(Looked::Value)
    }

    /// A write of `value` at the one place of `targets`; `None` where it is
    /// not in `root`, or has no path there.
    fn written_at(
        &mut self,
        content: IrValueId,
        root: IrRootId,
        previous: Option<IrValueId>,
        targets: &[Target],
        value: IrValueId,
        path: &[Step],
    ) -> Result<Option<Looked>, StateFailure> {
        let [(target, raw)] = targets else {
            return Ok(None);
        };
        if *target != root {
            return Ok(None);
        }
        let start = self.root_named(root)?;
        let Some(written) = self.convert(start, raw, previous)? else {
            return Ok(None);
        };
        let value = self.class(value)?;
        self.apply(
            (content, root),
            (previous, None),
            path,
            vec![(written, Written::Value(value))],
        )
        .map(Some)
    }

    /// `previous`'s value at `path`, where there is a previous content.
    fn through(
        &mut self,
        content: IrValueId,
        previous: Option<IrValueId>,
        path: &[Step],
    ) -> Result<Looked, StateFailure> {
        Ok(match previous {
            Some(previous) => Looked::Through(previous),
            None => Looked::Value(self.fresh(content, path)?),
        })
    }

    /// The value `looked` says `path` holds.
    fn looked(&mut self, looked: Looked, path: &[Step]) -> Result<ValueId, StateFailure> {
        match looked {
            Looked::Value(value) => Ok(value),
            Looked::Through(previous) => self.counted_leaf(previous, path.to_vec()),
            Looked::Over => Err(StateFailure(
                "a write at one place forms no value past the ceiling".to_owned(),
            )),
        }
    }

    /// The value `path` held before `content`.
    fn kept(
        &mut self,
        content: IrValueId,
        previous: Option<IrValueId>,
        path: &[Step],
    ) -> Result<ValueId, StateFailure> {
        let looked = self.through(content, previous, path)?;
        self.looked(looked, path)
    }

    /// Whether `writes` give `path` a value that is nothing it held before,
    /// as [`Self::apply`] compares them.
    fn renews(
        &mut self,
        root: IrRootId,
        path: &[Step],
        writes: &[(Path, Written)],
    ) -> Result<bool, StateFailure> {
        for (written, _) in writes {
            let renewed = match self.beside(root, path, written)?.1 {
                Overlap::Disjoint | Overlap::Alternatives(_) => false,
                Overlap::Possible => true,
                Overlap::Meet { conditions, .. } => conditions.is_empty(),
            };
            if renewed {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `path`, a read's below `root`, as it is compared with `written`, and
    /// how the two stand. Unknown steps of a written path are any path to a
    /// place of the type they end at, so a read that no such place meets is
    /// apart from it [STATE-3, STATE-5].
    fn beside<'p>(
        &mut self,
        root: IrRootId,
        path: &'p [Step],
        written: &[Step],
    ) -> Result<(Cow<'p, [Step]>, Overlap), StateFailure> {
        let read = self.read_beside(path, written)?;
        let mut overlap = compare(&read, written);
        // An earlier pair of subscripts can make the overlap conditional
        // before comparison stops at the tail.
        if matches!(
            overlap,
            Overlap::Possible
                | Overlap::Meet {
                    meet: Meet::Stop,
                    ..
                }
        ) && let Some(at) = written
            .iter()
            .position(|step| matches!(step, Step::Tail(_)))
        {
            let place = self.places.path(root, written);
            for form in self.read_forms(path)? {
                let Some(tails) = self.tail_positions(root, &form, place)? else {
                    continue;
                };
                if !may_change(&mut self.places, root, &form, place, &tails) {
                    overlap = Overlap::Disjoint;
                    break;
                }
                if let Some(answer) = self.after_tail(&form, written, at, &tails)? {
                    overlap = answer;
                    if overlap == Overlap::Disjoint {
                        break;
                    }
                }
            }
        }
        Ok((read, overlap))
    }

    /// A header forgets all offsets [STATE-5]. At a write the steps on either
    /// side of its unknown tail retain their conditions [REF-1, STATE-3].
    /// A path into the read itself can change it without aligning a suffix.
    fn after_tail(
        &mut self,
        read: &[Step],
        written: &[Step],
        at: usize,
        tails: &Tails,
    ) -> Result<Option<Overlap>, StateFailure> {
        if tails.below || read.len() <= at || written.len() == at + 1 {
            return Ok(None);
        }
        let Overlap::Meet {
            conditions: prefix,
            meet: Meet::Equal,
        } = compare(&read[..at], &written[..at])
        else {
            // The comparison stopped before the tail, as at two pages.
            return Ok(None);
        };
        let Step::Tail(id) = written[at] else {
            return Ok(None);
        };
        let suffix = &written[at + 1..];
        let mut alternatives = Vec::new();
        let Some(positions) = tails.stands.get(&id) else {
            return Ok(None);
        };
        for &depth in positions {
            if depth < at {
                continue;
            }
            let rest = self.read_beside(&read[depth..], suffix)?;
            // A run starts at an unknown offset. Its first index may be
            // any slot of the base, but steps inside that slot still align.
            let answer = match (self.values.named(id), rest.as_ref(), suffix) {
                (Some(Named::Run(_)), [Step::Index(_), r @ ..], [Step::Index(_), w @ ..]) => {
                    compare(r, w)
                }
                (Some(Named::Run(_)), _, _) => return Ok(None),
                _ => compare(&rest, suffix),
            };
            let mut guard = prefix.clone();
            match answer {
                Overlap::Disjoint => continue,
                Overlap::Meet { conditions, .. } => guard.extend(conditions),
                Overlap::Possible | Overlap::Alternatives(_) => return Ok(None),
            }
            if guard.is_empty() {
                return Ok(None);
            }
            if !guard.iter().any(|c| never_holds(&self.values, c)) {
                alternatives.push(guard);
            }
        }
        Ok(Some(if alternatives.is_empty() {
            Overlap::Disjoint
        } else {
            Overlap::Alternatives(alternatives)
        }))
    }

    /// All alignments of one write give the same fresh read where they
    /// meet it. Only where every alignment misses does the old read survive.
    fn changed_under(
        &mut self,
        content: IrValueId,
        path: &[Step],
        alternatives: Vec<Vec<Condition>>,
        mut old: ValueId,
    ) -> Result<ValueId, StateFailure> {
        let new = self.fresh(content, path)?;
        for guard in alternatives {
            old = self.conditional(guard, new, old);
        }
        Ok(old)
    }

    /// Writes at exact paths, all reading what `path` held before them:
    /// `before` where it is given, and otherwise what `previous` holds there.
    fn apply(
        &mut self,
        (content, root): (IrValueId, IrRootId),
        (previous, before): (Option<IrValueId>, Option<ValueId>),
        path: &[Step],
        writes: Writes,
    ) -> Result<Looked, StateFailure> {
        // An element moved to and fro has another possible source for each
        // move, so the values are counted, and none is read past the ceiling.
        if writes
            .iter()
            .any(|(_, written)| matches!(written, Written::Moved { .. }))
        {
            self.count_conditions();
        }
        let mut outcomes = Vec::with_capacity(writes.len());
        let mut reads = Vec::with_capacity(writes.len());
        for (written, _) in &writes {
            let (read, overlap) = self.beside(root, path, written)?;
            outcomes.push(overlap);
            reads.push(read);
        }
        if outcomes.iter().all(|outcome| *outcome == Overlap::Disjoint) {
            return Ok(match before {
                Some(before) => Looked::Value(before),
                None => self.through(content, previous, path)?,
            });
        }
        if outcomes.contains(&Overlap::Possible) {
            return Ok(Looked::Value(self.fresh(content, path)?));
        }
        if outcomes.iter().any(|outcome| {
            matches!(
                outcome,
                Overlap::Meet {
                    conditions,
                    meet: Meet::Prefix,
                } if conditions.is_empty()
            )
        }) {
            return Ok(Looked::Value(self.aggregate(content, path)));
        }
        // What the path held before is read only where no write replaces it.
        let replaced = outcomes.iter().rposition(
            |outcome| matches!(outcome, Overlap::Meet { conditions, .. } if conditions.is_empty()),
        );
        let mut value = match (replaced, before) {
            (Some(_), _) => None,
            (None, Some(before)) => Some(before),
            (None, None) => Some(self.kept(content, previous, path)?),
        };
        for (((place, written), outcome), read) in writes
            .into_iter()
            .zip(outcomes)
            .zip(reads)
            .skip(replaced.unwrap_or(0))
        {
            if let Overlap::Alternatives(guards) = outcome {
                let old = value.ok_or_else(|| StateFailure("missing prior read".to_owned()))?;
                value = Some(self.changed_under(content, path, guards, old)?);
                continue;
            }
            let Overlap::Meet { conditions, meet } = outcome else {
                continue;
            };
            // What a write that never meets the path leaves is not read.
            if conditions
                .iter()
                .any(|condition| never_holds(&self.values, condition))
            {
                continue;
            }
            let below = match meet {
                // A page count changes with the length's word and is not the
                // length written there [TYPE-12]: the row gives it no value.
                Meet::Equal
                    if matches!(
                        (read.last(), place.last()),
                        (Some(Step::Measure(read)), Some(Step::Measure(written))) if read != written
                    ) =>
                {
                    None
                }
                Meet::Equal => Some(read.len()),
                Meet::Below(position) => Some(position),
                Meet::Prefix | Meet::Stop => None,
            };
            let then = match (below, written) {
                // Above the written place where the subscripts agree, and
                // what the path held before where they do not [STATE-3].
                _ if meet == Meet::Prefix => self.aggregate(content, path),
                (Some(position), Written::Value(written)) => {
                    self.sub(written, read[position..].to_vec())?
                }
                (Some(position), Written::Held(old, mut held)) => {
                    held.extend_from_slice(&read[position..]);
                    self.counted_leaf(old, held)?
                }
                (
                    None,
                    Written::Moved {
                        from,
                        at,
                        mut shift,
                    },
                ) if let Some(Condition::AtOrPast { index, .. }) = conditions.last() => {
                    if self.over() {
                        return Ok(Looked::Over);
                    }
                    shift.push((*index, Num::ONE));
                    let mut element = vec![Step::Index(self.sum(&shift, &Num::ZERO)?)];
                    element.extend_from_slice(&read[place.len()..]);
                    match self.counted_held(from, at, &element)? {
                        Some(moved) => moved,
                        None => self.fresh(content, path)?,
                    }
                }
                (_, Written::New | Written::Moved { .. }) | (None, _) => {
                    self.fresh(content, path)?
                }
            };
            value = Some(match value {
                Some(otherwise) => self.conditional(conditions, then, otherwise),
                None => then,
            });
        }
        Ok(Looked::Value(match value {
            Some(value) => value,
            None => self.fresh(content, path)?,
        }))
    }

    /// A call's new content at `path`.
    fn called(
        &mut self,
        content: IrValueId,
        root: IrRootId,
        previous: Option<IrValueId>,
        point: Point,
        call: &IrAnalysisCall,
        path: &[Step],
    ) -> Result<Looked, StateFailure> {
        if let Some(row) = self.storage_row(call)?
            && let Some(looked) = self.stored(row, (content, root, previous), point, call, path)?
        {
            return Ok(looked);
        }
        let declared = self.declared_row((content, root, previous), (point, call), path)?;
        if self.storage_row(call)? == Some(StorageRow::SplitOff) {
            return self.split((content, root, previous), call, path, declared);
        }
        Ok(declared)
    }

    /// `split_off`'s new content at `path`, where `declared` is what its
    /// declared row leaves there: a slot of the source below the index keeps
    /// its element [OP-10, OP-17], and every other path is as declared.
    fn split(
        &mut self,
        (content, root, previous): (IrValueId, IrRootId, Option<IrValueId>),
        call: &IrAnalysisCall,
        path: &[Step],
        declared: Looked,
    ) -> Result<Looked, StateFailure> {
        let (Looked::Value(renewed), Some(old)) = (declared, previous) else {
            return Ok(declared);
        };
        // Where the row writes below the path, the content's own aggregate
        // is the whole call's.
        if renewed == self.aggregate(content, path) {
            return Ok(declared);
        }
        if self.over() {
            return Ok(Looked::Over);
        }
        let (Some(naming), Some(index)) = (self.argument_naming(call, 0)?, call.arguments.get(1))
        else {
            return Ok(declared);
        };
        let index = self.class(index.value)?;
        let namings = vec![naming];
        if let Some(targets) = self.placed(&namings)? {
            let value = self.split_at((root, old), &targets, index, path, renewed)?;
            return Ok(Looked::Value(value));
        }
        let Some(nodes) = self.written_nodes(root, &namings, &[])? else {
            return Ok(declared);
        };
        let fold = self.write_fold(content, root, path, &nodes, &[])?;
        let left = self.fold(namings, &fold, &mut |state, arm| match arm {
            Arm::Places(targets) => state
                .split_at((root, old), targets, index, path, renewed)
                .map(Some),
            Arm::Apart => Ok(Some(renewed)),
        })?;
        Ok(self.folded(left, &fold).unwrap_or(declared))
    }

    /// [`Self::split`] where the source is the one place of `targets`: the
    /// value `old` holds at `path` where that is a slot of the source below
    /// `index`, or a part of one, and `renewed` elsewhere.
    fn split_at(
        &mut self,
        (root, old): (IrRootId, IrValueId),
        targets: &[Target],
        index: ValueId,
        path: &[Step],
        renewed: ValueId,
    ) -> Result<ValueId, StateFailure> {
        let [target] = targets else {
            return Ok(renewed);
        };
        let window = match self.target_path(target)? {
            Some(window) if target.0 == root => window,
            _ => return Ok(renewed),
        };
        let read = self.read_beside(path, &window)?;
        let Overlap::Meet {
            mut conditions,
            meet: Meet::Below(position),
        } = compare(&read, &window)
        else {
            return Ok(renewed);
        };
        // An element of a slice is the source's [REF-4].
        let below = self.element_path(&read[position..])?;
        let Some(Step::Index(slot)) = below.first().copied() else {
            return Ok(renewed);
        };
        // What a source that never meets the path keeps is not read.
        if conditions
            .iter()
            .any(|condition| never_holds(&self.values, condition))
        {
            return Ok(renewed);
        }
        conditions.push(Condition::Less(slot, index));
        let kept = self.counted_leaf(old, path.to_vec())?;
        Ok(self.conditional(conditions, kept, renewed))
    }

    /// What a call leaves at `path` by its declared row: at each path the row
    /// writes the value a storage row's Result cells give there and otherwise
    /// a new one ([`Self::row_writes`]), and the value before the call
    /// elsewhere.
    fn declared_row(
        &mut self,
        (content, root, previous): (IrValueId, IrRootId, Option<IrValueId>),
        (point, call): (Point, &IrAnalysisCall),
        path: &[Step],
    ) -> Result<Looked, StateFailure> {
        let Some(written) = self.written_arguments(call, root)? else {
            return Ok(Looked::Value(self.fresh(content, path)?));
        };
        let namings = written
            .iter()
            .map(|(_, naming)| naming.clone())
            .collect::<Vec<_>>();
        if let Some(targets) = self.placed(&namings)? {
            let mut writes = Vec::new();
            for ((position, _), target) in written.iter().zip(&targets) {
                // An argument that names a place elsewhere writes nothing here.
                if target.0 != root {
                    continue;
                }
                match self.row_writes((point, call), *position, root, target, previous)? {
                    Some(paths) => writes.extend(paths),
                    None => return Ok(Looked::Value(self.fresh(content, path)?)),
                }
            }
            return self.apply((content, root), (previous, None), path, writes);
        }
        // Each written argument names its place on its own, and what a row
        // path is written with is read as it stood before the call, so one
        // argument's writes follow another's.
        let mut arguments = Vec::with_capacity(written.len());
        for (position, naming) in written {
            let namings = vec![naming];
            let nodes = match self.row_entries(call, position, Entries::Writes)? {
                Some(entries) => self
                    .written_nodes(root, &namings, &entries)?
                    .map(|nodes| (nodes, entries)),
                None => None,
            };
            let Some((nodes, entries)) = nodes else {
                return Ok(Looked::Value(self.fresh(content, path)?));
            };
            arguments.push(WrittenArgument {
                position,
                namings,
                nodes,
                entries,
            });
        }
        let mut known = vec![None; arguments.len()];
        self.after_arguments(
            (content, root, previous),
            (point, call),
            path,
            &arguments,
            &mut known,
        )
    }

    /// What `path` holds once the call has written through `arguments`, in
    /// order. What the ones before the last left there is asked for, and so
    /// counted, only where the last one does not renew the path whatever it
    /// held; `known` holds the answers so far, by the number of arguments.
    fn after_arguments(
        &mut self,
        (content, root, previous): (IrValueId, IrRootId, Option<IrValueId>),
        (point, call): (Point, &IrAnalysisCall),
        path: &[Step],
        arguments: &[WrittenArgument],
        known: &mut [Option<Looked>],
    ) -> Result<Looked, StateFailure> {
        let Some((last, before)) = arguments.split_last() else {
            return self.through(content, previous, path);
        };
        if let Some(looked) = known[before.len()] {
            return Ok(looked);
        }
        let of = (content, root, previous);
        let fold = self.write_fold(content, root, path, &last.nodes, &last.entries)?;
        // An argument that cannot meet the path leaves it to the others.
        let looked = if self.apart(&last.namings, &fold)? {
            self.after_arguments(of, (point, call), path, before, known)?
        } else {
            let left = self.fold(last.namings.clone(), &fold, &mut |state, arm| {
                let writes = match arm {
                    Arm::Places([target]) if target.0 == root => {
                        match state.row_writes(
                            (point, call),
                            last.position,
                            root,
                            target,
                            previous,
                        )? {
                            Some(writes) => writes,
                            None => return Ok(None),
                        }
                    }
                    _ => Vec::new(),
                };
                let held = if state.renews(root, path, &writes)? {
                    None
                } else {
                    match state.after_arguments(of, (point, call), path, before, known)? {
                        Looked::Value(value) => Some(value),
                        Looked::Through(_) => None,
                        Looked::Over => return Ok(None),
                    }
                };
                match state.apply((content, root), (previous, held), path, writes)? {
                    Looked::Over => Ok(None),
                    looked => state.looked(looked, path).map(Some),
                }
            })?;
            match self.folded(left, &fold) {
                Some(looked) => looked,
                None => Looked::Value(self.fresh(content, path)?),
            }
        };
        known[before.len()] = Some(looked);
        Ok(looked)
    }

    /// The arguments a call's row may write `root` through, each with the
    /// place it names; `None` where one is not known, or there is none.
    pub(super) fn written_arguments(
        &mut self,
        call: &IrAnalysisCall,
        root: IrRootId,
    ) -> Result<Option<Vec<(usize, Naming)>>, StateFailure> {
        let callees = self.callees;
        let callee = callees
            .get(call.callee.0 as usize)
            .ok_or_else(|| StateFailure(format!("callee {} has no row", call.callee.0)))?;
        if call.arguments.len() != callee.parameter_declarations.len() {
            return Ok(None);
        }
        let mut written = Vec::new();
        for (position, argument) in call.arguments.iter().enumerate() {
            let Some(reference) = &argument.reference else {
                continue;
            };
            if !reference.written || !reference.roots.contains(&root) {
                continue;
            }
            match self.argument_naming(call, position)? {
                Some(naming) => written.push((position, naming)),
                None => return Ok(None),
            }
        }
        Ok((!written.is_empty()).then_some(written))
    }

    /// The paths a call's row writes, each with what it leaves there, where
    /// the argument at `position` names `target`, the actual paths
    /// substituted; `None` where the place is not in `root` or a path is not
    /// known. A storage row leaves the elements it moves and the measures its
    /// Result cells give [OP-17], and any other write a new value.
    fn row_writes(
        &mut self,
        (point, call): (Point, &IrAnalysisCall),
        position: usize,
        root: IrRootId,
        target: &Target,
        previous: Option<IrValueId>,
    ) -> Result<Option<Writes>, StateFailure> {
        if target.0 != root {
            return Ok(None);
        }
        let callees = self.callees;
        let entries = callees
            .get(call.callee.0 as usize)
            .and_then(|callee| call.row(callee, position, Entries::Writes))
            .unwrap_or_default();
        let Some(paths) = self.row_paths(call, &entries, target, previous)? else {
            return Ok(None);
        };
        let row = self.storage_row(call)?;
        let mut writes = Writes::with_capacity(paths.len());
        for path in paths {
            let written = match (row, path.split_last()) {
                (Some(row), Some((Step::Measure(measure), window))) => self
                    .measure_after(row, (point, call), (position, *measure), (root, window))?
                    .map(Written::Value),
                (
                    Some(row),
                    Some((
                        Step::Part {
                            part: WindowPart::Free,
                            length: Some(filled),
                        },
                        _,
                    )),
                ) => self.arriving(row, (point, call), position, *filled)?,
                _ => None,
            };
            writes.push((path, written.unwrap_or(Written::New)));
        }
        Ok(Some(writes))
    }

    /// What `row` leaves in the free slots of the window at `position`, which
    /// held `filled` elements before the call.
    fn arriving(
        &mut self,
        row: StorageRow,
        (point, call): (Point, &IrAnalysisCall),
        position: usize,
        filled: ValueId,
    ) -> Result<Option<Written>, StateFailure> {
        let Some(moves) = row.moves().filter(|moves| moves.to == position) else {
            return Ok(None);
        };
        let Some(from) = self.argument_naming(call, moves.from)? else {
            return Ok(None);
        };
        let mut shift = vec![(filled, Num::ONE.neg())];
        if let Some(first) = moves.first {
            let Some(first) = call.arguments.get(first) else {
                return Ok(None);
            };
            shift.push((self.class(first.value)?, Num::ONE));
        }
        Ok(Some(Written::Moved {
            from,
            at: point,
            shift,
        }))
    }

    /// The value `row` gives `measure` of the window at `position`, the place
    /// `window` of `root` there: a sum over what the call was given and the
    /// lengths before it, so that two lengths the row makes equal are one
    /// value. `None` where the row gives none, or a term is not known.
    fn measure_after(
        &mut self,
        row: StorageRow,
        (point, call): (Point, &IrAnalysisCall),
        (position, measure): (usize, CheckedMeasure),
        (root, window): (IrRootId, &[Step]),
    ) -> Result<Option<ValueId>, StateFailure> {
        let Some(after) = row
            .measures()
            .iter()
            .find(|after| after.window == position && after.measure == measure)
        else {
            return Ok(None);
        };
        // The one place this argument names here, whichever places a
        // selection leaves it to name.
        let own = match self.content_at(root, point) {
            Some(content)
                if after
                    .terms
                    .iter()
                    .any(|(term, _)| matches!(term, Term::Length(of) if *of == position)) =>
            {
                Some(self.length(content, window)?)
            }
            _ => None,
        };
        self.measure_sum(after, (point, call), Some((position, own)))
    }

    /// The sum `after` states over what `call` was given at `point`; the
    /// length of the window at an argument `own` names is the one it gives.
    fn measure_sum(
        &mut self,
        after: &MeasureAfter,
        (point, call): (Point, &IrAnalysisCall),
        own: Option<(usize, Option<ValueId>)>,
    ) -> Result<Option<ValueId>, StateFailure> {
        let mut terms = Vec::with_capacity(after.terms.len());
        for (term, coefficient) in after.terms {
            let value = match *term {
                Term::Length(of)
                    if let Some((position, length)) = own
                        && of == position =>
                {
                    length
                }
                Term::Length(of) => match self.argument_naming(call, of)? {
                    Some(naming) => {
                        self.held(naming, point, &[Step::Measure(CheckedMeasure::Length)])?
                    }
                    None => None,
                },
                Term::Argument(of) => match call.arguments.get(of) {
                    Some(argument) => Some(self.class(argument.value)?),
                    None => None,
                },
            };
            let Some(value) = value else {
                return Ok(None);
            };
            terms.push((value, Num::from(i128::from(*coefficient))));
        }
        self.sum(&terms, &Num::from(i128::from(after.constant)))
            .map(Some)
    }

    /// Each measure the storage row of `call` changes, as the call's argument
    /// reads it at `after`, with the sum its Result cell gives over what the
    /// arguments read at `before`, where the two are not one value already.
    pub(crate) fn measures_given(
        &mut self,
        call: &IrAnalysisCall,
        (before, after): (Point, Point),
    ) -> Result<Vec<(ValueId, ValueId)>, StateFailure> {
        let Some(row) = self.storage_row(call)? else {
            return Ok(Vec::new());
        };
        let mut given = Vec::new();
        for changed in row.measures() {
            let Some(naming) = self.argument_naming(call, changed.window)? else {
                continue;
            };
            let path = [changed.below, &[Step::Measure(changed.measure)]].concat();
            if let (Some(measure), Some(sum)) = (
                self.held(naming, after, &path)?,
                self.measure_sum(changed, (before, call), None)?,
            ) && measure != sum
            {
                given.push((measure, sum));
            }
        }
        Ok(given)
    }

    /// The length and the capacity at `after`, the point behind the call, of
    /// each window whose measures its storage row changes.
    pub(crate) fn measures_after(
        &mut self,
        call: &IrAnalysisCall,
        after: Point,
    ) -> Result<Vec<(ValueId, ValueId)>, StateFailure> {
        let Some(row) = self.storage_row(call)? else {
            return Ok(Vec::new());
        };
        let mut measures = Vec::new();
        for changed in row.measures() {
            let Some(naming) = self.argument_naming(call, changed.window)? else {
                continue;
            };
            let mut held = |measure| {
                let mut path = changed.below.to_vec();
                path.push(Step::Measure(measure));
                self.held(naming.clone(), after, &path)
            };
            if let (Some(length), Some(capacity)) = (
                held(CheckedMeasure::Length)?,
                held(CheckedMeasure::Capacity)?,
            ) {
                measures.push((length, capacity));
            }
        }
        Ok(measures)
    }

    /// The head `row` turns the ring at `window` to, as `old` holds the ring
    /// before the call: the value of `%` at the operands the Result value
    /// cell names, a constant capacity folded into the first [OP-17]. `None`
    /// for a row that turns none.
    fn turned_head(
        &mut self,
        row: StorageRow,
        old: IrValueId,
        window: &[Step],
    ) -> Result<Option<ValueId>, StateFailure> {
        let mut measured = |measure| {
            let mut path = window.to_vec();
            path.push(Step::Measure(measure));
            self.leaf(old, path)
        };
        let (head, mut capacity) = (
            measured(CheckedMeasure::Head)?,
            measured(CheckedMeasure::Capacity)?,
        );
        let constant = self.integer(capacity);
        // The type's constant is the program's own of that value.
        if let Some(constant) = constant.as_ref().and_then(Num::small) {
            capacity = self.subscript_constant(constant)?;
        }
        let back = Num::ONE.neg();
        let moved = match (row, constant) {
            (StorageRow::TakeFront, _) => self.affine(&[(head, Num::ONE)], &Num::ONE)?,
            (StorageRow::PlaceFront, Some(constant)) => {
                self.affine(&[(head, Num::ONE)], &constant.plus(&back))?
            }
            (StorageRow::PlaceFront, None) => {
                self.affine(&[(head, Num::ONE), (capacity, Num::ONE)], &back)?
            }
            _ => None,
        };
        let ty = CheckedType::Integer(IntegerType::U64);
        let (Some(moved), Some(operand_type)) = (moved, self.ir_type(ty)) else {
            return Ok(None);
        };
        let remainder = IrOperation::Integer {
            operation: IrIntegerOperation::RemainderExact,
            operand_type,
            arguments: vec![IrValueId(0); 2],
        };
        let value = self.apply_row(&remainder, vec![moved, capacity])?;
        self.values.note_type(value, ty)?;
        Ok(Some(value))
    }

    /// The one place the reference argument at `position` names, as a root
    /// and a path below it.
    #[cfg(test)]
    pub(crate) fn window(
        &mut self,
        call: &IrAnalysisCall,
        position: usize,
    ) -> Result<Option<(IrRootId, Path)>, StateFailure> {
        let Some(naming) = self.argument_naming(call, position)? else {
            return Ok(None);
        };
        self.single_path(&naming)
    }

    /// The `len` a content holds for the window at `window`.
    pub(super) fn length(
        &mut self,
        content: IrValueId,
        window: &[Step],
    ) -> Result<ValueId, StateFailure> {
        let mut path = window.to_vec();
        path.push(Step::Measure(CheckedMeasure::Length));
        self.leaf(content, path)
    }

    pub(super) fn zero(&mut self) -> Result<ValueId, StateFailure> {
        self.subscript_constant(0)
    }

    pub(super) fn offset(&mut self, value: ValueId, by: i128) -> Result<ValueId, StateFailure> {
        self.sum(&[(value, Num::ONE)], &Num::from(by))
    }

    /// A storage row's new content at `path`, where its Result value cell
    /// says more than its declared row; `None` where the declared row says
    /// all the cell does, or a window's place is not known.
    fn stored(
        &mut self,
        row: StorageRow,
        (content, root, previous): (IrValueId, IrRootId, Option<IrValueId>),
        point: Point,
        call: &IrAnalysisCall,
        path: &[Step],
    ) -> Result<Option<Looked>, StateFailure> {
        let windows = match row {
            // The declared rows of these write exactly what the cell moves,
            // clears or measures ([`Self::row_writes`]); [`Self::split`]
            // keeps the slots `split_off` leaves.
            StorageRow::Append | StorageRow::SplitOff | StorageRow::Clear => return Ok(None),
            StorageRow::Exchange => 2,
            _ => 1,
        };
        let mut namings = Vec::with_capacity(windows);
        for position in 0..windows {
            match self.argument_naming(call, position)? {
                Some(naming) => namings.push(naming),
                None => return Ok(None),
            }
        }
        if let Some(targets) = self.placed(&namings)? {
            return self.stored_at(
                row,
                (content, root, previous),
                point,
                (call, &targets),
                path,
            );
        }
        // A row over one window reads it as it was before the call.
        if row != StorageRow::Exchange && previous.is_none() {
            return Ok(None);
        }
        let Some(nodes) = self.written_nodes(root, &namings, &[])? else {
            return Ok(None);
        };
        let fold = self.write_fold(content, root, path, &nodes, &[])?;
        let left = self.fold(namings, &fold, &mut |state, arm| match arm {
            Arm::Places(targets) if targets.iter().any(|(target, _)| *target == root) => {
                match state.stored_at(
                    row,
                    (content, root, previous),
                    point,
                    (call, targets),
                    path,
                )? {
                    Some(looked) => state.looked(looked, path).map(Some),
                    None => Ok(None),
                }
            }
            _ => state.kept(content, previous, path).map(Some),
        })?;
        Ok(self.folded(left, &fold))
    }

    /// [`Self::stored`] where the call's windows are the places `targets`.
    fn stored_at(
        &mut self,
        row: StorageRow,
        (content, root, previous): (IrValueId, IrRootId, Option<IrValueId>),
        point: Point,
        (call, targets): (&IrAnalysisCall, &[Target]),
        path: &[Step],
    ) -> Result<Option<Looked>, StateFailure> {
        let mut windows = Vec::with_capacity(targets.len());
        for target in targets {
            match self.target_path(target)? {
                Some(window) => windows.push((target.0, window)),
                None => return Ok(None),
            }
        }
        let mut windows = windows.into_iter();
        let Some((window_root, window)) = windows.next() else {
            return Ok(None);
        };
        match row {
            StorageRow::Append | StorageRow::SplitOff | StorageRow::Clear => Ok(None),
            StorageRow::Exchange => {
                let (first_root, first) = (window_root, window);
                let Some((second_root, second)) = windows.next() else {
                    return Ok(None);
                };
                let held = |old: Option<IrValueId>, path: &Path| {
                    old.map_or(Written::New, |old| Written::Held(old, path.clone()))
                };
                let mut writes = Vec::new();
                if first_root == root {
                    writes.push((
                        first.clone(),
                        held(self.content_at(second_root, point), &second),
                    ));
                }
                if second_root == root {
                    writes.push((second, held(self.content_at(first_root, point), &first)));
                }
                if writes.is_empty() {
                    return Ok(None);
                }
                self.apply((content, root), (previous, None), path, writes)
                    .map(Some)
            }
            StorageRow::PlaceBack
            | StorageRow::TakeBack
            | StorageRow::Grow
            | StorageRow::GrowPaged => {
                let Some(old) = previous.filter(|_| window_root == root) else {
                    return Ok(None);
                };
                let mut length_path = window.clone();
                length_path.push(Step::Measure(CheckedMeasure::Length));
                let measured = |state: &mut Self, below: &[Step], measure| {
                    let measured = [window.as_slice(), below].concat();
                    let given =
                        state.measure_after(row, (point, call), (0, measure), (root, &measured))?;
                    Ok::<_, StateFailure>(given.map_or(Written::New, Written::Value))
                };
                let writes = match row {
                    StorageRow::PlaceBack => {
                        let length = self.length(old, &window)?;
                        let Some(placed) = call.arguments.get(1) else {
                            return Ok(None);
                        };
                        let placed = self.class(placed.value)?;
                        let after = measured(self, &[], CheckedMeasure::Length)?;
                        let mut slot = window;
                        slot.push(Step::Index(length));
                        vec![(slot, Written::Value(placed)), (length_path, after)]
                    }
                    StorageRow::TakeBack => {
                        let length = self.length(old, &window)?;
                        let last = self.offset(length, -1)?;
                        let after = measured(self, &[], CheckedMeasure::Length)?;
                        let mut slot = window;
                        slot.push(Step::Index(last));
                        vec![(slot, Written::New), (length_path, after)]
                    }
                    _ => {
                        let slot = self.unspecified();
                        let changed = row.changes(slot).unwrap_or_else(|| vec![Vec::new()]);
                        let mut writes = Writes::with_capacity(changed.len());
                        for below in changed {
                            let written = match below.split_last() {
                                Some((Step::Measure(measure), above)) => {
                                    measured(self, above, *measure)?
                                }
                                _ => Written::New,
                            };
                            writes.push(([window.as_slice(), &below].concat(), written));
                        }
                        writes
                    }
                };
                self.apply((content, root), (previous, None), path, writes)
                    .map(Some)
            }
            StorageRow::InsertAt
            | StorageRow::RemoveAt
            | StorageRow::PlaceFront
            | StorageRow::TakeFront => {
                let Some(old) = previous.filter(|_| window_root == root) else {
                    return Ok(None);
                };
                let (read, overlap) = self.beside(root, path, &window)?;
                let looked = match overlap {
                    Overlap::Disjoint => Looked::Through(old),
                    Overlap::Alternatives(guards) => {
                        let before = self.counted_leaf(old, path.to_vec())?;
                        Looked::Value(self.changed_under(content, path, guards, before)?)
                    }
                    Overlap::Possible => Looked::Value(self.fresh(content, path)?),
                    // What a row over no part of the path shifts is not read.
                    Overlap::Meet { conditions, .. }
                        if conditions
                            .iter()
                            .any(|condition| never_holds(&self.values, condition)) =>
                    {
                        Looked::Through(old)
                    }
                    Overlap::Meet { conditions, meet } => {
                        let then = match meet {
                            Meet::Equal | Meet::Prefix => self.aggregate(content, path),
                            Meet::Stop => self.fresh(content, path)?,
                            Meet::Below(position) => self.shifted(
                                row,
                                (content, root, old),
                                (&read[..position], &read[position..]),
                                (point, call),
                            )?,
                        };
                        if conditions.is_empty() {
                            Looked::Value(then)
                        } else {
                            let otherwise = self.counted_leaf(old, path.to_vec())?;
                            Looked::Value(self.conditional(conditions, then, otherwise))
                        }
                    }
                };
                Ok(Some(looked))
            }
        }
    }

    /// The value at `window ++ rest` after a row that moves elements by one
    /// slot [OP-10].
    fn shifted(
        &mut self,
        row: StorageRow,
        (content, root, old): (IrValueId, IrRootId, IrValueId),
        (window, rest): (&[Step], &[Step]),
        (point, call): (Point, &IrAnalysisCall),
    ) -> Result<ValueId, StateFailure> {
        let rest = &self.element_path(rest)?[..];
        let mut full = window.to_vec();
        full.extend_from_slice(rest);
        let index = match rest.first() {
            Some(Step::Measure(measure)) => {
                let word = measure.support_word();
                let slot = self.unspecified();
                let renewed = match row.changes(slot) {
                    Some(changed) => changed.contains(&vec![Step::Measure(word)]),
                    None => word == CheckedMeasure::Length,
                };
                if !renewed {
                    return self.counted_leaf(old, full);
                }
                let given = match word {
                    CheckedMeasure::Head => self.turned_head(row, old, window)?,
                    _ => self.measure_after(row, (point, call), (0, word), (root, window))?,
                };
                return match given {
                    Some(value) => Ok(value),
                    None => self.fresh(content, &full),
                };
            }
            Some(Step::Index(index)) => *index,
            _ => return self.fresh(content, &full),
        };
        let below = rest[1..].to_vec();
        let at = |index: ValueId| {
            let mut path = window.to_vec();
            path.push(Step::Index(index));
            path.extend_from_slice(&below);
            path
        };
        let argument = |position: usize| {
            call.arguments
                .get(position)
                .map(|argument| argument.value)
                .ok_or_else(|| StateFailure("a storage row's call lacks an argument".to_owned()))
        };
        match row {
            StorageRow::InsertAt => {
                let position = argument(1)?;
                let position = self.class(position)?;
                let placed = argument(2)?;
                let placed = self.class(placed)?;
                let placed = self.sub(placed, below.clone())?;
                let kept = self.counted_leaf(old, at(index))?;
                let before = self.offset(index, -1)?;
                let moved = self.counted_leaf(old, at(before))?;
                let above =
                    self.conditional(vec![Condition::Equal(index, position)], placed, moved);
                Ok(self.conditional(vec![Condition::Less(index, position)], kept, above))
            }
            StorageRow::RemoveAt => {
                let position = argument(1)?;
                let position = self.class(position)?;
                let kept = self.counted_leaf(old, at(index))?;
                let after = self.offset(index, 1)?;
                let moved = self.counted_leaf(old, at(after))?;
                Ok(self.conditional(vec![Condition::Less(index, position)], kept, moved))
            }
            StorageRow::PlaceFront => {
                let placed = argument(1)?;
                let placed = self.class(placed)?;
                let placed = self.sub(placed, below.clone())?;
                let zero = self.zero()?;
                let before = self.offset(index, -1)?;
                let moved = self.counted_leaf(old, at(before))?;
                Ok(self.conditional(vec![Condition::Equal(index, zero)], placed, moved))
            }
            _ => {
                let after = self.offset(index, 1)?;
                self.counted_leaf(old, at(after))
            }
        }
    }

    /// A loop header's content at `path`: the value it entered with where no
    /// write of the loop may reach the path, and one iteration's value
    /// elsewhere.
    fn header(
        &mut self,
        content: IrValueId,
        block: usize,
        slot: usize,
        root: IrRootId,
        path: &[Step],
    ) -> Result<Looked, StateFailure> {
        if self.untouched(block, root, path)? {
            let mut entries = Vec::new();
            for edge in self.graph.arms(block) {
                let argument = *edge.arguments.get(slot).ok_or_else(|| {
                    StateFailure(format!("a jump to block {block} lacks an argument"))
                })?;
                entries.push(self.counted_leaf(argument, path.to_vec())?);
            }
            if let Some(first) = entries.first().copied()
                && entries.iter().all(|entry| *entry == first)
            {
                return Ok(Looked::Value(first));
            }
        }
        Ok(Looked::Value(self.header_value(content, path)?))
    }

    /// The value one iteration starts with at `path`.
    fn header_value(&mut self, content: IrValueId, path: &[Step]) -> Result<ValueId, StateFailure> {
        let path = self.element_path(path)?;
        Ok(self.values.intern(Node::Header { content, path }))
    }

    /// Whether the loop whose header gives `content` changes a place below
    /// `path` there, so that parts of its value differ in what gives them
    /// [STATE-5].
    pub(crate) fn loop_changes_below(
        &mut self,
        content: IrValueId,
        path: &[Step],
    ) -> Result<bool, StateFailure> {
        let Some(root) = self.graph.content_roots.get(&content).copied() else {
            return Ok(false);
        };
        let Some(Def::Parameter { block, .. }) =
            self.graph.defs.get(content.index()).copied().flatten()
        else {
            return Ok(false);
        };
        if !self.graph.is_header(block) {
            return Ok(false);
        }
        Ok(match self.loop_writes(block, root)? {
            Some(writes) => self.lies_above(root, path, &writes),
            None => false,
        })
    }

    /// Whether no write of the loop at `block` may reach `path` below `root`.
    pub(super) fn untouched(
        &mut self,
        block: usize,
        root: IrRootId,
        path: &[Step],
    ) -> Result<bool, StateFailure> {
        Ok(match self.loop_writes(block, root)? {
            Some(writes) => {
                let forms = self.read_forms(path)?;
                let reads = forms
                    .iter()
                    .map(|form| self.places.path(root, form))
                    .collect::<Vec<_>>();
                for written in &writes {
                    if reads
                        .iter()
                        .any(|read| !may_overlap(&mut self.places, *read, *written))
                    {
                        continue;
                    }
                    // Every form names the read's own storage, so one that no
                    // write changes keeps it.
                    let mut kept = false;
                    for form in &forms {
                        if let Some(tails) = self.tail_positions(root, form, *written)?
                            && !may_change(&mut self.places, root, form, *written, &tails)
                        {
                            kept = true;
                            break;
                        }
                    }
                    if !kept {
                        return Ok(false);
                    }
                }
                true
            }
            None => false,
        })
    }

    /// The possible ends of unknown steps beside this read [STATE-3].
    fn tail_positions(
        &mut self,
        root: IrRootId,
        path: &[Step],
        written: PlaceId,
    ) -> Result<Option<Tails>, StateFailure> {
        // Unknown steps of the read itself have no position a written step
        // can be compared at.
        if path.iter().any(|step| matches!(step, Step::Tail(_))) {
            return Ok(None);
        }
        let Some(start) = self.root_named(root)? else {
            return Ok(None);
        };
        let mut named = vec![start];
        let mut last = start;
        for step in path {
            last = self
                .types
                .step(last, step, |value| self.values.named(value))?;
            named.push(last);
        }
        // A number, a truth value and a variant's number have no part.
        let below = !matches!(
            last,
            Named::Value(
                CheckedType::Integer(_)
                    | CheckedType::Bool
                    | CheckedType::Float(_)
                    | CheckedType::Unit
            ) | Named::Tag(_)
        );
        let mut stands = HashMap::new();
        for step in self.places.steps_along(written) {
            let Step::Tail(identity) = step else {
                continue;
            };
            let Some(end) = self.values.named(identity) else {
                return Ok(None);
            };
            let mut positions = Vec::new();
            for (position, at) in named.iter().enumerate() {
                // A run is formed over any storage of its elements.
                let run = matches!(end, Named::Run(element) if self.types.run_element(*at)? == Some(element));
                if *at == end || run {
                    positions.push(position);
                }
            }
            stands.insert(identity, positions);
        }
        Ok(Some(Tails { stands, below }))
    }

    /// The places an instruction of `header`'s loop changes through an access
    /// that may reach `root`, their subscripts unspecified; `None` where one
    /// is not known or may write the root's object as another atomic target's.
    pub(super) fn loop_writes(
        &mut self,
        header: usize,
        root: IrRootId,
    ) -> Result<Option<Vec<PlaceId>>, StateFailure> {
        if let Some(writes) = self.loop_written.get(&(header, root)) {
            return Ok(writes.clone());
        }
        let writes = self.find_loop_writes(header, root)?;
        self.loop_written.insert((header, root), writes.clone());
        Ok(writes)
    }

    /// The places of `root` that `header`'s loop changes [STATE-5], from each
    /// instruction's write accesses and what its storage row says of them:
    /// `None` where one is not resolved, or where an instruction gives the
    /// root a new content with no write access there.
    fn find_loop_writes(
        &mut self,
        header: usize,
        root: IrRootId,
    ) -> Result<Option<Vec<PlaceId>>, StateFailure> {
        let form = self.form;
        let mut writes = Vec::new();
        let mut named = HashMap::new();
        for block in self.graph.bodies[header].clone() {
            for (index, instruction) in form.blocks[block].instructions.iter().enumerate() {
                let IrInstruction::Analysis(instruction) = instruction else {
                    continue;
                };
                if !instruction
                    .new_contents()
                    .iter()
                    .any(|write| write.root == root)
                {
                    continue;
                }
                // Only a rebinding gives a reference variable a new content, and
                // it names no place through a reference: the value of a
                // reference reads no header's description.
                if matches!(form.analysis.roots[root.index()].key, IrRootKey::Holder(_))
                    && !matches!(instruction, IrAnalysisInstruction::Rebind { .. })
                {
                    return Ok(None);
                }
                let row = match instruction {
                    IrAnalysisInstruction::Call { call, .. }
                    | IrAnalysisInstruction::ContextStart { call, .. } => self.storage_row(call)?,
                    _ => None,
                };
                // The write may be of this root's object through the other
                // target, at a place no access of this root names.
                if self.reaches_states_held_together(root, instruction) {
                    return Ok(None);
                }
                let slot = self.unspecified();
                let changed = row
                    .and_then(|row| row.changes(slot))
                    .unwrap_or_else(|| vec![Vec::new()]);
                let mut reached = false;
                let mut resolved = false;
                for access in
                    self.accesses_with(Point::at(block, index)?, Subscripts::Unspecified)?
                {
                    if access.kind != AccessKind::Write {
                        continue;
                    }
                    if !access.place.may_reach(root) {
                        resolved |= matches!(access.place, Accessed::Places { .. });
                        continue;
                    }
                    match access.place {
                        Accessed::Places { node, .. } => {
                            let node = in_bases(&mut self.places, node, &mut named);
                            for below in &changed {
                                let node = below
                                    .iter()
                                    .fold(node, |at, step| self.places.step(at, *step));
                                if !writes.contains(&node) {
                                    writes.push(node);
                                }
                            }
                            reached = true;
                        }
                        Accessed::Unresolved { .. } => return Ok(None),
                    }
                }
                if !reached && !resolved {
                    return Ok(None);
                }
            }
        }
        Ok(Some(writes))
    }

    /// The places a place may name at `point`, as one node.
    pub(super) fn resolve_place(
        &mut self,
        place: IrPlaceId,
        point: Point,
        subscripts: Subscripts,
    ) -> Result<Option<Placed>, StateFailure> {
        match self.place_naming(place, point, usize::MAX)? {
            Some(naming) => self.named_node(&naming, subscripts),
            None => Ok(None),
        }
    }

    /// A path whose subscripts are values: the value each captures; a row's
    /// window part against the length the window had in `previous`. `None` where `start` names nothing.
    ///
    /// `start` is what the path's root names. The path is walked down it as
    /// it is converted, so that a subscript of a shared map becomes a
    /// [`Step::Key`] or a [`Step::Entries`] and every other subscript an
    /// integer [`Step::Index`].
    pub(super) fn convert(
        &mut self,
        start: Option<Named>,
        raw: &[Raw],
        previous: Option<IrValueId>,
    ) -> Result<Option<Path>, StateFailure> {
        let Some(mut at) = start else {
            return Ok(None);
        };
        let mut path = Vec::with_capacity(raw.len());
        for step in raw {
            let length = match (step, previous) {
                (Raw::Part(_), Some(previous)) => Some(self.length(previous, &path)?),
                _ => None,
            };
            let (step, below) = self.convert_step(at, *step, Subscripts::Classes, length)?;
            at = below;
            path.push(step);
        }
        Ok(Some(path))
    }

    /// One step below what `at` names, its subscripts as `subscripts` gives
    /// them, with what it names; `length` is the length a window part stands against.
    pub(super) fn convert_step(
        &mut self,
        at: Named,
        raw: Raw,
        subscripts: Subscripts,
        length: Option<ValueId>,
    ) -> Result<(Step, Named), StateFailure> {
        let mut named = None;
        let step = match raw {
            Raw::Field(field) => Step::Field(field),
            Raw::Payload { variant, field } => Step::Payload { variant, field },
            Raw::Deref => Step::Deref,
            Raw::Index(offset) => {
                let value = self.subscript(offset, subscripts)?;
                if self.types.is_map(at) {
                    named = match offset {
                        Offset::Ir(offset) => self.value_type(offset).map(Named::Value),
                        Offset::Value(offset) => self.values.named(offset),
                    };
                    Types::map_step(value, named)
                } else {
                    Step::Index(value)
                }
            }
            Raw::Page(offset) => Step::Page(self.subscript(offset, subscripts)?),
            Raw::Range { start, end } => Step::Range {
                start: self.subscript(start, subscripts)?,
                end: self.subscript(end, subscripts)?,
            },
            Raw::All => Step::All,
            Raw::Measure(measure) => Step::Measure(measure),
            Raw::Part(part) => Step::Part { part, length },
            Raw::Tag => Step::Tag,
            Raw::Tail(identity) => {
                named = self.values.named(identity);
                let steps = match (subscripts, named) {
                    // Where nothing selects, only the type the steps end at.
                    (Subscripts::Unspecified, Some(end)) => self.unspecified_at(end)?,
                    _ => self.subscript(Offset::Value(identity), subscripts)?,
                };
                Step::Tail(steps)
            }
        };
        let below = self.types.step(at, &step, |_| named)?;
        Ok((step, below))
    }

    /// The unknown steps that end at what `end` names, where no subscript has
    /// a value.
    fn unspecified_at(&mut self, end: Named) -> Result<ValueId, StateFailure> {
        let (ty, run) = match end {
            Named::Value(ty) => (ty, false),
            Named::Run(ty) => (ty, true),
            Named::Tag(_) => return Ok(self.unspecified()),
        };
        let value = self.values.intern(Node::UnspecifiedEnd { ty, run });
        self.values.note_named(value, end)?;
        Ok(value)
    }

    fn subscript(
        &mut self,
        offset: Offset,
        subscripts: Subscripts,
    ) -> Result<ValueId, StateFailure> {
        match (subscripts, offset) {
            (Subscripts::Classes, Offset::Ir(value)) => self.subscript_value(value),
            (Subscripts::Classes, Offset::Value(value)) => Ok(value),
            (Subscripts::Unspecified, _) => Ok(self.unspecified()),
        }
    }

    /// The value the subscript `offset` captures [OP-4]: of a map's
    /// byte-run key, the value of the bytes it names, over their whole run,
    /// where it was evaluated, so that two keys over one content are one;
    /// of every other subscript, its class. A key set's selection is one of
    /// its own for each formation [PRE-1].
    pub(super) fn subscript_value(&mut self, offset: IrValueId) -> Result<ValueId, StateFailure> {
        if self.is_key(offset)
            && self.value_type(offset) != Some(CheckedType::KeySet)
            && let Some(Def::Instruction { block, index }) =
                self.graph.defs.get(offset.index()).copied().flatten()
            && let Some(naming) = self.naming_of(offset)?
            && let Some(bytes) = self.held(naming, Point::at(block, index)?, &[])?
        {
            return Ok(bytes);
        }
        self.class(offset)
    }

    /// The value at `path` below `value`: at a measure its type's cell
    /// fixes, that constant, as [`Self::leaf`] gives it below a root
    /// [MSR-1, TYPE-12].
    pub(crate) fn sub(&mut self, value: ValueId, path: Path) -> Result<ValueId, StateFailure> {
        if let (Some(start), Some((step @ Step::Measure(_), prefix))) =
            (self.values.named(value), path.split_last())
        {
            let measured = self
                .types
                .walk(start, prefix, |value| self.values.named(value))?;
            if let Some(constant) = self.fixed_constant(Some(measured), step)? {
                return Ok(constant);
            }
        }
        // Joins share their inputs, so the paths to one value can outnumber
        // the values exponentially: each path below a join is read once.
        let joined = matches!(
            self.values.node(value),
            Node::Select { .. } | Node::Cond { .. } | Node::ReadBack { .. } | Node::OverCeiling(_)
        )
        .then(|| (value, path.clone()));
        if let Some(below) = joined.as_ref().and_then(|key| self.below_joins.get(key)) {
            return Ok(*below);
        }
        let named = match (self.values.named(value), path.last()) {
            (Some(start), _) => Some(
                self.types
                    .walk(start, &path, |value| self.values.named(value))?,
            ),
            (None, Some(Step::Measure(_))) => {
                Some(Named::Value(CheckedType::Integer(IntegerType::U64)))
            }
            (None, _) => None,
        };
        let below = self.sub_of(value, path)?;
        if let Some(named) = named {
            self.values.note_named(below, named)?;
        }
        if let Some(key) = joined {
            self.below_joins.insert(key, below);
        }
        Ok(below)
    }

    /// The number of the variant `value` holds [REL-1].
    pub(crate) fn tag(&mut self, value: ValueId) -> Result<ValueId, StateFailure> {
        self.sub(value, vec![Step::Tag])
    }

    /// The variant number a value of its own form fixes: a constructed
    /// variant's, and a truth literal's.
    fn fixed_tag(&self, node: &Node) -> Option<u32> {
        match node {
            Node::Construct { variant, .. } => *variant,
            Node::Operation { row, operands } if operands.is_empty() => {
                match self.values.row_at(*row) {
                    Some(IrOperation::Constant(crate::IrConstant::Bool(truth))) => {
                        Some(super::truth_tag(*truth))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The constant the measure `step` is where the type of what it measures,
    /// `measured`, fixes it [MSR-1, TYPE-12], below a root or a value alike.
    pub(super) fn fixed_constant(
        &mut self,
        measured: Option<Named>,
        step: &Step,
    ) -> Result<Option<ValueId>, StateFailure> {
        let (Some(Named::Value(ty)), Step::Measure(measure)) = (measured, step) else {
            return Ok(None);
        };
        self.fixed_measure_value(ty, *measure)
    }

    /// How many times a part of a value, a reference's measure or the place a
    /// reference names were resolved so far.
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "the state's tests count the parts a chain of joins resolves"
        )
    )]
    pub(crate) const fn parts_resolved(&self) -> usize {
        self.parts
    }

    fn sub_of(&mut self, value: ValueId, path: Path) -> Result<ValueId, StateFailure> {
        self.parts += 1;
        if path.is_empty() {
            return Ok(value);
        }
        let node = self.values.node(value).clone();
        if path == [Step::Tag]
            && let Some(tag) = self.fixed_tag(&node)
        {
            return Ok(self.values.intern(Node::Constant(i128::from(tag))));
        }
        if let Some((held, rest)) = self.given_below(value, &path)? {
            return self.sub(held, rest);
        }
        let joined = |base: &Path| {
            let mut full = base.clone();
            full.extend_from_slice(&path);
            full
        };
        match node {
            Node::Entry { root, path: base } => {
                let path = self.element_path(&joined(&base))?;
                Ok(self.values.intern(Node::Entry { root, path }))
            }
            Node::Leaf {
                content,
                path: base,
            }
            | Node::Header {
                content,
                path: base,
            } => self.leaf(content, joined(&base)),
            Node::Fresh {
                content,
                path: base,
            } => self.fresh(content, &joined(&base)),
            Node::Sub { value, path: base } => {
                let path = self.element_path(&joined(&base))?;
                Ok(self.values.intern(Node::Sub { value, path }))
            }
            Node::Cond {
                conditions,
                then,
                otherwise,
            } => {
                let mut inputs = Inputs::default();
                let then = self.sub(then, path.clone())?;
                if self.gather(&mut inputs, then) {
                    return Ok(self
                        .values
                        .intern(Node::OverCeiling(Unread::Below { value, path })));
                }
                let otherwise = self.sub(otherwise, path.clone())?;
                if self.gather(&mut inputs, otherwise) {
                    return Ok(self
                        .values
                        .intern(Node::OverCeiling(Unread::Below { value, path })));
                }
                Ok(self.cond(conditions, then, otherwise))
            }
            Node::Select { join, arms } => {
                #[cfg(test)]
                {
                    self.joined_paths_formed += 1;
                }
                let mut inputs = Inputs::default();
                for arm in arms {
                    let below = self.sub(arm, path.clone())?;
                    if self.gather(&mut inputs, below) {
                        return Ok(self
                            .values
                            .intern(Node::OverCeiling(Unread::Below { value, path })));
                    }
                }
                self.select(join.index(), inputs.formed())
            }
            Node::ReadBack { read, .. } | Node::OverCeiling(Unread::Place(read)) => {
                self.read_below(read, &path)
            }
            Node::OverCeiling(Unread::Leaf {
                content,
                path: base,
            }) => self.leaf(content, joined(&base)),
            Node::OverCeiling(Unread::Below { value, path: base }) => {
                self.sub(value, joined(&base))
            }
            Node::OverCeiling(Unread::Joined { .. }) => self.below_joined(value, &path),
            Node::OverCeiling(Unread::Element {
                window,
                taken,
                below,
            }) => Ok(self.values.intern(Node::OverCeiling(Unread::Element {
                window,
                taken,
                below: joined(&below),
            }))),
            Node::Construct { .. } => match self.field(value, path[0]) {
                Some(field) => self.sub(field, path[1..].to_vec()),
                None => Ok(self.values.intern(Node::Sub { value, path })),
            },
            Node::Opaque(_)
            | Node::Operation { .. }
            | Node::Sum { .. }
            | Node::Product(_)
            | Node::Constant(_)
            | Node::ConstGeneric(_)
            | Node::Identity { .. }
            | Node::DerivedConst(_)
            | Node::NamedConst(_)
            | Node::Iteration(_)
            | Node::InIteration { .. }
            | Node::Binder(_)
            | Node::Target { .. }
            | Node::Unspecified
            | Node::UnspecifiedEnd { .. } => Ok(self.values.intern(Node::Sub { value, path })),
            #[cfg(test)]
            Node::WaitParameter(_) => Ok(self.values.intern(Node::Sub { value, path })),
        }
    }

    /// The value `step` selects of the constructed `value`, where it has it.
    pub(super) fn field(&self, value: ValueId, step: Step) -> Option<ValueId> {
        let Node::Construct {
            variant, fields, ..
        } = self.node(value)
        else {
            return None;
        };
        let field = match (variant, step) {
            (None, Step::Field(field)) => field,
            (
                Some(variant),
                Step::Payload {
                    variant: selected,
                    field,
                },
            ) if selected == *variant => field,
            _ => return None,
        };
        fields.get(field as usize).copied()
    }

    /// `then` where every condition holds, and `otherwise` elsewhere: where a
    /// condition never holds, `otherwise`.
    pub(super) fn cond(
        &mut self,
        conditions: Vec<Condition>,
        then: ValueId,
        otherwise: ValueId,
    ) -> ValueId {
        if conditions.is_empty() || (then == otherwise && self.merges()) {
            return then;
        }
        if conditions
            .iter()
            .any(|condition| never_holds(&self.values, condition))
        {
            return otherwise;
        }
        self.values.intern(Node::Cond {
            conditions,
            then,
            otherwise,
        })
    }

    /// The value of the arm the join at `block` was reached by: the one value
    /// where every arm the join does not leave out gives it [STATE-4].
    pub(super) fn select(
        &mut self,
        block: usize,
        mut arms: Vec<ValueId>,
    ) -> Result<ValueId, StateFailure> {
        self.set_aside(block, &mut arms)?;
        if let Some(first) = arms.first().copied()
            && self.merges()
            && arms.iter().all(|arm| *arm == first)
        {
            return Ok(first);
        }
        let join = crate::ir::IrBlockId(
            u32::try_from(block).map_err(|_| StateFailure("too many blocks".to_owned()))?,
        );
        self.selected.insert(block);
        Ok(self.values.intern(Node::Select { join, arms }))
    }

    /// Gives each arm the join at `block` leaves out what the first remaining
    /// one gives, so that nothing it holds decides what the join gives
    /// [STATE-4], how many values that names or how it is named (`unread`).
    pub(super) fn set_aside<T: Copy>(
        &self,
        block: usize,
        arms: &mut [T],
    ) -> Result<(), StateFailure> {
        if !self.merges() {
            return Ok(());
        }
        let join = crate::ir::IrBlockId(
            u32::try_from(block).map_err(|_| StateFailure("too many blocks".to_owned()))?,
        );
        let left_out = self.left_out(join);
        let Some(first) = (0..arms.len())
            .find(|arm| !left_out.contains(arm))
            .map(|arm| arms[arm])
        else {
            return Ok(());
        };
        for arm in left_out {
            if let Some(given) = arms.get_mut(*arm) {
                *given = first;
            }
        }
        Ok(())
    }

    /// The value a measure of a value of `ty` is, where the type's Measures
    /// cell fixes it [MSR-1]: the type's const argument [STATE-2].
    pub(crate) fn fixed_measure_value(
        &mut self,
        ty: CheckedType,
        measure: CheckedMeasure,
    ) -> Result<Option<ValueId>, StateFailure> {
        fixed_measure_const(ty, measure)
            .map(|constant| self.const_argument(constant, IntegerType::U64))
            .transpose()
    }

    /// The root `content` is a version of.
    pub(crate) fn content_root(&self, content: IrValueId) -> Option<IrRootId> {
        self.graph.content_roots.get(&content).copied()
    }

    /// The content `root` holds at `point`.
    pub(crate) fn content_at(&self, root: IrRootId, point: Point) -> Option<IrValueId> {
        self.graph
            .content_at(self.form, root, point.block.index(), point.index)
    }
}

/// Whether `condition` holds in no state, as the integer constants it names
/// decide alone: two that differ are equal, or a position lies in a range it
/// is before or past. The steps alone do not settle a position against a
/// window part, nor against the index at which a row inserts, removes or
/// splits [STATE-3], so the derivation opens those conditions.
pub(super) fn never_holds(values: &Values, condition: &Condition) -> bool {
    let ordered = |left: ValueId, right: ValueId| {
        Some(integer_constant(values, left)?.cmp(&integer_constant(values, right)?))
    };
    let below = |left, right| ordered(left, right).is_some_and(std::cmp::Ordering::is_lt);
    let at_most = |left, right| ordered(left, right).is_some_and(std::cmp::Ordering::is_le);
    match *condition {
        Condition::Equal(left, right) => {
            ordered(left, right).is_some_and(std::cmp::Ordering::is_ne)
        }
        Condition::Within { index, start, end } => below(index, start) || at_most(end, index),
        Condition::RangesMeet { left, right } => {
            at_most(left.1, right.0)
                || at_most(right.1, left.0)
                || at_most(left.1, left.0)
                || at_most(right.1, right.0)
        }
        Condition::Less(..)
        | Condition::AtOrPast { .. }
        | Condition::RangePast { .. }
        | Condition::Taken { .. } => false,
    }
}

/// The constant a measure of a value of `ty` is, where the type's Measures
/// cell fixes it [MSR-1, TYPE-12]: an exact constant, a fixed array's
/// length or a fixed window's capacity, a const generic included [MSR-6].
pub(crate) fn fixed_measure_const(
    ty: CheckedType,
    measure: CheckedMeasure,
) -> Option<CheckedConst> {
    let measured = ty.measured()?;
    match (measure.cell(measured), ty, measure) {
        (MeasureCell::ExactConstant(constant), _, _) => Some(CheckedConst::Value(constant)),
        (
            MeasureCell::ExactTypeConstant,
            CheckedType::Array { length, .. },
            CheckedMeasure::Length,
        ) => Some(length),
        (
            MeasureCell::ExactTypeConstant,
            CheckedType::Window {
                capacity: Some(capacity),
                ..
            },
            CheckedMeasure::Capacity,
        ) => Some(capacity),
        _ => None,
    }
}

/// The integer a measure of a value of `ty` is, where its cell fixes it as
/// a written constant [MSR-1].
pub(crate) fn fixed_measure(ty: CheckedType, measure: CheckedMeasure) -> Option<u64> {
    fixed_measure_const(ty, measure).and_then(CheckedConst::value)
}
