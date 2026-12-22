//! The table: the value a content holds at a path, from how the content was
//! defined, and the value class of every value of the function.
//!
//! A read is a lookup. A write gives its root a new content that holds the
//! written value at the written path, keeps every path [`compare`] finds
//! disjoint, holds a conditional value where the two paths meet only under a
//! condition, and a new value everywhere else; a path above the write is the
//! new content's own aggregate, whose parts are each looked up. A write
//! through a reference that names several places renews, at each, every
//! path that is not disjoint from it. A call writes its row's substituted
//! paths with new values, or does what its storage row's Result value cell
//! says. A rebinding changes only the reference variable; a hold renews its
//! root. A join keeps a value every arm gives and selects by arm otherwise,
//! and a loop header keeps the entry value of a path no write in the loop
//! may reach.

use std::collections::HashMap;

use super::accesses::{AccessKind, Accessed};
use super::compare::{Meet, Overlap, compare};
use super::graph::Def;
use super::rows::StorageRow;
use super::types::Named;
use super::values::{Condition, Node, Path, Step, ValueId};
use super::{Point, State, StateFailure};
use crate::IrOperation;
use crate::ir::{
    IrAnalysisCall, IrAnalysisInstruction, IrInstruction, IrParameterOf, IrPlaceId, IrRootId,
    IrRootKey, IrStep, IrType, IrValueId,
};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::model::{CheckedConst, CheckedMeasure, CheckedType, CheckedValue, IntegerType, MeasureCell};
use crate::semantic::places::WindowPart;

/// One step of a path before its subscripts are values of the state.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Raw {
    Ir(IrStep),
    Part(WindowPart),
}

pub(super) type RawPath = Vec<Raw>;

/// The places a path names: a root and the path below it, for each place it
/// may name; `None` where they are not known.
pub(super) type Targets = Option<Vec<(IrRootId, RawPath)>>;

/// The places each reference content names, as one lookup found them so far:
/// `None` for one under way, and one that reaches itself names no place
/// known, nor does any content that reaches it.
pub(super) type NamedPlaces = HashMap<IrValueId, Targets>;

/// How the subscripts of a path become values.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Subscripts {
    /// Each subscript's value class.
    Classes,
    /// One unknown value for every subscript: a loop header asks only
    /// whether a path is disjoint from what its loop writes, which no
    /// subscript's value decides, and so reads no value of the loop.
    Unspecified,
}

/// What one content's definition says of one path.
pub(super) enum Looked {
    /// The value.
    Value(ValueId),
    /// Whatever the previous content holds there.
    Through(IrValueId),
}

impl State<'_> {
    /// The value class of `value`.
    pub(crate) fn class(&mut self, value: IrValueId) -> Result<ValueId, StateFailure> {
        if let Some(class) = self.classes.get(&value) {
            return Ok(*class);
        }
        if !self.classing.insert(value) {
            return Err(StateFailure(format!("the class of value {} depends on itself", value.0)));
        }
        let class = self.class_of(value);
        self.classing.remove(&value);
        let class = class?;
        self.classes.insert(value, class);
        if let Some(ty) = self.value_type(value) {
            // A range parameter's content carries its element type in the
            // IR. The content itself names the entire run, even at a join.
            let named = if self.graph.content_roots.get(&value).is_some_and(|root| self.runs.contains(root)) {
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
            None => Err(StateFailure(format!("value {} has no definition", value.0))),
            Some(Def::Parameter { block, slot }) => {
                let role = form.blocks[block]
                    .parameter_roles
                    .get(slot)
                    .ok_or_else(|| StateFailure(format!("block {block} has a parameter with no role")))?;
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
                    IrInstruction::Analysis(instruction) => self.instruction_class(value, point, instruction),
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
        Ok(self.apply_row(operation, classes))
    }

    fn instruction_class(
        &mut self,
        value: IrValueId,
        point: Point,
        instruction: &IrAnalysisInstruction,
    ) -> Result<ValueId, StateFailure> {
        match instruction {
            IrAnalysisInstruction::ContextStart { .. }
            | IrAnalysisInstruction::ContextAwait { .. } => Ok(self.values.intern(Node::Opaque(value))),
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
            IrAnalysisInstruction::Read { place, .. } | IrAnalysisInstruction::Take { place, .. } => {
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
                    .ok_or_else(|| StateFailure(format!("value {} is no field it destructures", value.0)))?;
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
                match self.convert(start, &[Raw::Ir(*step)], Subscripts::Classes, None)? {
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
    fn call_result(&mut self, point: Point, call: &IrAnalysisCall, value: IrValueId) -> Result<ValueId, StateFailure> {
        let row = self.storage_row(call)?;
        let handed = match row {
            Some(StorageRow::TakeBack | StorageRow::RemoveAt | StorageRow::TakeFront) => {
                self.handed_over(point, call, row)?
            }
            _ => None,
        };
        Ok(match handed {
            Some(handed) => handed,
            None => self.values.intern(Node::Opaque(value)),
        })
    }

    /// The element a taking storage row hands over: the last filled one, the
    /// one at the index, or the first.
    fn handed_over(
        &mut self,
        point: Point,
        call: &IrAnalysisCall,
        row: Option<StorageRow>,
    ) -> Result<Option<ValueId>, StateFailure> {
        let Some((root, window)) = self.window(call, 0)? else {
            return Ok(None);
        };
        let Some(old) = self.content_at(root, point) else {
            return Ok(None);
        };
        let index = match row {
            Some(StorageRow::TakeBack) => {
                let length = self.length(old, &window)?;
                self.offset(length, -1)?
            }
            Some(StorageRow::RemoveAt) => {
                let Some(index) = call.arguments.get(1) else {
                    return Ok(None);
                };
                self.class(index.value)?
            }
            _ => self.zero(),
        };
        let mut path = window;
        path.push(Step::Index(index));
        Ok(Some(self.leaf(old, path)?))
    }

    /// The storage row a call's callee is, for a direct call.
    pub(crate) fn storage_row(&self, call: &IrAnalysisCall) -> Result<Option<StorageRow>, StateFailure> {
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
        if let Some((step @ Step::Measure(_), prefix)) = path.split_last() {
            let measured = self.place_named(content, prefix)?;
            if let Some(constant) = self.fixed_constant(measured, step)? {
                return Ok(constant);
            }
        }
        let mut passed = Vec::new();
        let mut current = content;
        let value = loop {
            let key = (current, path.clone());
            if let Some(value) = self.leaves.get(&key) {
                break *value;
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
            match self.look(current, &path) {
                Ok(Looked::Through(previous)) => current = previous,
                Ok(Looked::Value(value)) => break value,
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
            self.leaves.insert(key, value);
        }
        if let Some(named) = self.place_named(content, &path)? {
            self.values.note_named(value, named)?;
        }
        Ok(value)
    }

    /// The value or run `path` names below a storage root. A reference
    /// variable's content names neither.
    fn place_named(&self, content: IrValueId, path: &[Step]) -> Result<Option<Named>, StateFailure> {
        let root = self
            .graph
            .content_roots
            .get(&content)
            .ok_or_else(|| StateFailure(format!("value {} is no content", content.0)))?;
        match self.root_named(*root)? {
            Some(named) => Ok(Some(self.types.walk(named, path, |key| self.values.ty(key))?)),
            None => Ok(None),
        }
    }

    /// What a storage root names: a value of the root's type, or, for the
    /// storage a range-reference parameter names, a run of elements of that
    /// type. A reference variable's root holds a path, and names neither.
    pub(super) fn root_named(&self, root: IrRootId) -> Result<Option<Named>, StateFailure> {
        let entry = self
            .form
            .analysis
            .roots
            .get(root.index())
            .ok_or_else(|| StateFailure(format!("root {} is not in the function", root.index())))?;
        let ty = self
            .form
            .analysis
            .types
            .get(entry.ty.index())
            .copied()
            .ok_or_else(|| StateFailure(format!("root type {} is not in the function", entry.ty.index())))?;
        Ok(match entry.key {
            IrRootKey::Storage(_) if self.runs.contains(&root) => Some(Named::Run(ty)),
            IrRootKey::Storage(_) => Some(Named::Value(ty)),
            IrRootKey::Holder(_) => None,
        })
    }

    fn fresh(&mut self, content: IrValueId, path: &[Step]) -> ValueId {
        self.values.intern(Node::Fresh {
            content,
            path: path.to_vec(),
        })
    }

    fn aggregate(&mut self, content: IrValueId, path: &[Step]) -> ValueId {
        self.values.intern(Node::Leaf {
            content,
            path: path.to_vec(),
        })
    }

    /// What `content`'s definition says of `path`.
    fn look(&mut self, content: IrValueId, path: &[Step]) -> Result<Looked, StateFailure> {
        // A freed binder is one iteration's value, as a loop header's binder
        // is, and not the value the entry binds [PAR-2].
        if self.freed_binder == Some(content) {
            return Ok(Looked::Value(self.values.intern(Node::Header {
                content,
                path: path.to_vec(),
            })));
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
            None => Err(StateFailure(format!("content {} has no definition", content.0))),
            Some(Def::Parameter { block, slot }) => {
                if self.graph.is_header(block) {
                    self.header(content, block, slot, root, path)
                } else {
                    let mut arms = Vec::new();
                    for edge in self.graph.arms(block) {
                        let argument = *edge.arguments.get(slot).ok_or_else(|| {
                            StateFailure(format!("a jump to block {block} lacks an argument"))
                        })?;
                        arms.push(self.leaf(argument, path.to_vec())?);
                    }
                    Ok(Looked::Value(self.select(block, arms)?))
                }
            }
            Some(Def::Instruction { block, index }) => {
                let point = Point::at(block, index)?;
                let IrInstruction::Analysis(instruction) = &form.blocks[block].instructions[index] else {
                    return Err(StateFailure(format!("content {} is no analysis result", content.0)));
                };
                match instruction {
                    IrAnalysisInstruction::EntryContent { root, .. } => {
                        Ok(Looked::Value(self.values.intern(Node::Entry {
                            root: *root,
                            path: path.to_vec(),
                        })))
                    }
                    IrAnalysisInstruction::Write { place, value, .. } => {
                        self.written(content, root, previous, (point, *place), *value, path)
                    }
                    IrAnalysisInstruction::Call { call, .. } | IrAnalysisInstruction::ContextStart { call, .. } => {
                        self.called(content, root, previous, point, call, path)
                    }
                    IrAnalysisInstruction::Rebind { value, .. } => {
                        let value = self.class(*value)?;
                        Ok(Looked::Value(self.sub(value, path.to_vec())?))
                    }
                    IrAnalysisInstruction::Hold { .. } => Ok(Looked::Value(self.fresh(content, path))),
                    _ => Err(StateFailure(format!(
                        "content {} is defined by an instruction that writes no root",
                        content.0
                    ))),
                }
            }
        }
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
        let Some(targets) = self.resolve_place(place, point)? else {
            return Ok(Looked::Value(self.fresh(content, path)));
        };
        let several = targets.len() > 1;
        let mut writes = Vec::new();
        for (target, raw) in &targets {
            if *target != root {
                continue;
            }
            let start = self.root_named(*target)?;
            match self.convert(start, raw, Subscripts::Classes, previous)? {
                Some(written) => writes.push(written),
                None => return Ok(Looked::Value(self.fresh(content, path))),
            }
        }
        if writes.is_empty() {
            return Ok(Looked::Value(self.fresh(content, path)));
        }
        if several {
            return self.renew(content, previous, path, &writes);
        }
        let value = self.class(value)?;
        self.apply(
            content,
            previous,
            path,
            writes.into_iter().map(|written| (written, Some(value))).collect(),
        )
    }

    /// `previous`'s value at `path`, where there is a previous content.
    fn through(&mut self, content: IrValueId, previous: Option<IrValueId>, path: &[Step]) -> Looked {
        match previous {
            Some(previous) => Looked::Through(previous),
            None => Looked::Value(self.fresh(content, path)),
        }
    }

    /// Writes through a reference that names several places: every path not
    /// disjoint from one of them is new, with no conditional value.
    fn renew(
        &mut self,
        content: IrValueId,
        previous: Option<IrValueId>,
        path: &[Step],
        writes: &[Path],
    ) -> Result<Looked, StateFailure> {
        let mut aggregate = false;
        for written in writes {
            match compare(path, written) {
                Overlap::Disjoint => {}
                Overlap::Meet {
                    meet: Meet::Prefix, ..
                } => aggregate = true,
                Overlap::Possible | Overlap::Meet { .. } => {
                    return Ok(Looked::Value(self.fresh(content, path)));
                }
            }
        }
        Ok(if aggregate {
            Looked::Value(self.aggregate(content, path))
        } else {
            self.through(content, previous, path)
        })
    }

    /// Writes at exact paths, each of a value or, where `None`, of a new
    /// value, all reading the content before them.
    fn apply(
        &mut self,
        content: IrValueId,
        previous: Option<IrValueId>,
        path: &[Step],
        writes: Vec<(Path, Option<ValueId>)>,
    ) -> Result<Looked, StateFailure> {
        let outcomes = writes
            .iter()
            .map(|(written, _)| compare(path, written))
            .collect::<Vec<_>>();
        if outcomes.iter().all(|outcome| *outcome == Overlap::Disjoint) {
            return Ok(self.through(content, previous, path));
        }
        if outcomes.contains(&Overlap::Possible) {
            return Ok(Looked::Value(self.fresh(content, path)));
        }
        if outcomes.iter().any(|outcome| {
            matches!(
                outcome,
                Overlap::Meet {
                    meet: Meet::Prefix,
                    ..
                }
            )
        }) {
            return Ok(Looked::Value(self.aggregate(content, path)));
        }
        let mut value = match previous {
            Some(previous) => self.leaf(previous, path.to_vec())?,
            None => self.fresh(content, path),
        };
        for ((_, written), outcome) in writes.into_iter().zip(outcomes) {
            let Overlap::Meet { conditions, meet } = outcome else {
                continue;
            };
            let then = match (meet, written) {
                (Meet::Equal, Some(written)) => written,
                (Meet::Below(position), Some(written)) => self.sub(written, path[position..].to_vec())?,
                _ => self.fresh(content, path),
            };
            value = self.cond(conditions, then, value);
        }
        Ok(Looked::Value(value))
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
        match self.call_writes(call, root, Subscripts::Classes, previous)? {
            Some((writes, several)) => {
                if several {
                    self.renew(content, previous, path, &writes)
                } else {
                    self.apply(
                        content,
                        previous,
                        path,
                        writes.into_iter().map(|written| (written, None)).collect(),
                    )
                }
            }
            None => Ok(Looked::Value(self.fresh(content, path))),
        }
    }

    /// The paths a call's row writes at `root`, the actual paths
    /// substituted, and whether a written argument names several places;
    /// `None` where they are not known.
    pub(super) fn call_writes(
        &mut self,
        call: &IrAnalysisCall,
        root: IrRootId,
        subscripts: Subscripts,
        previous: Option<IrValueId>,
    ) -> Result<Option<(Vec<Path>, bool)>, StateFailure> {
        let callees = self.callees;
        let callee = callees
            .get(call.callee.0 as usize)
            .ok_or_else(|| StateFailure(format!("callee {} has no row", call.callee.0)))?;
        if call.formal_effects.is_some() || call.arguments.len() != callee.parameter_declarations.len() {
            return Ok(None);
        }
        let mut writes = Vec::new();
        let mut several = false;
        for (position, argument) in call.arguments.iter().enumerate() {
            let Some(reference) = &argument.reference else {
                continue;
            };
            if !reference.written || !reference.roots.contains(&root) {
                continue;
            }
            let entries = callee
                .parameter_writes
                .get(position)
                .map_or(&[][..], Vec::as_slice);
            let Some(rows) = self.argument_rows(call, position, entries, Some(root), subscripts, previous)? else {
                return Ok(None);
            };
            several |= rows.places > 1;
            if rows.rows.is_empty() {
                return Ok(None);
            }
            for (_, paths) in rows.rows {
                match paths {
                    Some(paths) => writes.extend(paths),
                    None => return Ok(None),
                }
            }
        }
        Ok((!writes.is_empty()).then_some((writes, several)))
    }

    /// The one place the reference argument at `position` names, as a root
    /// and a path below it.
    pub(crate) fn window(&mut self, call: &IrAnalysisCall, position: usize) -> Result<Option<(IrRootId, Path)>, StateFailure> {
        let Some(argument) = call.arguments.get(position) else {
            return Ok(None);
        };
        let Some(targets) = self.path_targets(argument.value, &mut NamedPlaces::new())? else {
            return Ok(None);
        };
        let [(root, raw)] = targets.as_slice() else {
            return Ok(None);
        };
        let root = *root;
        let start = self.root_named(root)?;
        Ok(self
            .convert(start, raw, Subscripts::Classes, None)?
            .map(|path| (root, path)))
    }

    /// The `len` a content holds for the window at `window`.
    fn length(&mut self, content: IrValueId, window: &[Step]) -> Result<ValueId, StateFailure> {
        let mut path = window.to_vec();
        path.push(Step::Measure(CheckedMeasure::Length));
        self.leaf(content, path)
    }

    fn zero(&mut self) -> ValueId {
        let zero = self.values.intern(Node::Constant(0));
        let _ = self
            .values
            .note_type(zero, CheckedType::Integer(IntegerType::U64));
        zero
    }

    fn offset(&mut self, value: ValueId, by: i64) -> Result<ValueId, StateFailure> {
        let (value, by) = match self.values.node(value) {
            Node::Offset { value: inner, by: first } => (*inner, first.saturating_add(by)),
            _ => (value, by),
        };
        if by == 0 {
            return Ok(value);
        }
        let offset = self.values.intern(Node::Offset { value, by });
        if let Some(ty) = self.values.ty(value) {
            self.values.note_type(offset, ty)?;
        }
        Ok(offset)
    }

    /// A storage row's new content at `path`, where its Result value cell
    /// says more than its declared row; `None` where the declared row says
    /// all the cell does, or the window is not one known place.
    fn stored(
        &mut self,
        row: StorageRow,
        (content, root, previous): (IrValueId, IrRootId, Option<IrValueId>),
        point: Point,
        call: &IrAnalysisCall,
        path: &[Step],
    ) -> Result<Option<Looked>, StateFailure> {
        match row {
            // Their rows renew exactly what the cell moves or clears.
            StorageRow::Append | StorageRow::SplitOff | StorageRow::Clear => Ok(None),
            StorageRow::Exchange => {
                let (Some((first_root, first)), Some((second_root, second))) =
                    (self.window(call, 0)?, self.window(call, 1)?)
                else {
                    return Ok(None);
                };
                let mut writes = Vec::new();
                if first_root == root {
                    let old = match self.content_at(second_root, point) {
                        Some(old) => Some(self.leaf(old, second.clone())?),
                        None => None,
                    };
                    writes.push((first.clone(), old));
                }
                if second_root == root {
                    let old = match self.content_at(first_root, point) {
                        Some(old) => Some(self.leaf(old, first)?),
                        None => None,
                    };
                    writes.push((second, old));
                }
                if writes.is_empty() {
                    return Ok(None);
                }
                self.apply(content, previous, path, writes).map(Some)
            }
            StorageRow::PlaceBack | StorageRow::TakeBack | StorageRow::Grow | StorageRow::GrowPaged => {
                let Some((window_root, window)) = self.window(call, 0)? else {
                    return Ok(None);
                };
                let Some(old) = previous.filter(|_| window_root == root) else {
                    return Ok(None);
                };
                let mut length_path = window.clone();
                length_path.push(Step::Measure(CheckedMeasure::Length));
                let writes = match row {
                    StorageRow::PlaceBack => {
                        let length = self.length(old, &window)?;
                        let Some(placed) = call.arguments.get(1) else {
                            return Ok(None);
                        };
                        let placed = self.class(placed.value)?;
                        let mut slot = window;
                        slot.push(Step::Index(length));
                        vec![(slot, Some(placed)), (length_path, None)]
                    }
                    StorageRow::TakeBack => {
                        let length = self.length(old, &window)?;
                        let last = self.offset(length, -1)?;
                        let mut slot = window;
                        slot.push(Step::Index(last));
                        vec![(slot, None), (length_path, None)]
                    }
                    _ => {
                        let mut capacity = window;
                        capacity.push(Step::Deref);
                        capacity.push(Step::Measure(CheckedMeasure::Capacity));
                        vec![(capacity, None)]
                    }
                };
                self.apply(content, previous, path, writes).map(Some)
            }
            StorageRow::InsertAt | StorageRow::RemoveAt | StorageRow::PlaceFront | StorageRow::TakeFront => {
                let Some((window_root, window)) = self.window(call, 0)? else {
                    return Ok(None);
                };
                let Some(old) = previous.filter(|_| window_root == root) else {
                    return Ok(None);
                };
                let looked = match compare(path, &window) {
                    Overlap::Disjoint => Looked::Through(old),
                    Overlap::Possible => Looked::Value(self.fresh(content, path)),
                    Overlap::Meet { conditions, meet } => {
                        let then = match meet {
                            Meet::Equal | Meet::Prefix => self.aggregate(content, path),
                            Meet::Stop => self.fresh(content, path),
                            Meet::Below(position) => {
                                self.shifted(row, (content, old), (&path[..position], &path[position..]), call)?
                            }
                        };
                        if conditions.is_empty() {
                            Looked::Value(then)
                        } else {
                            let otherwise = self.leaf(old, path.to_vec())?;
                            Looked::Value(self.cond(conditions, then, otherwise))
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
        (content, old): (IrValueId, IrValueId),
        (window, rest): (&[Step], &[Step]),
        call: &IrAnalysisCall,
    ) -> Result<ValueId, StateFailure> {
        let mut full = window.to_vec();
        full.extend_from_slice(rest);
        let front = matches!(row, StorageRow::PlaceFront | StorageRow::TakeFront);
        let index = match rest.first() {
            Some(Step::Measure(measure)) => {
                let renewed = measure.support_word() == CheckedMeasure::Length
                    || (front && *measure == CheckedMeasure::Head);
                return if renewed {
                    Ok(self.fresh(content, &full))
                } else {
                    self.leaf(old, full)
                };
            }
            Some(Step::Index(index)) => *index,
            _ => return Ok(self.fresh(content, &full)),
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
                let kept = self.leaf(old, at(index))?;
                let before = self.offset(index, -1)?;
                let moved = self.leaf(old, at(before))?;
                let above = self.cond(vec![Condition::Equal(index, position)], placed, moved);
                Ok(self.cond(vec![Condition::Less(index, position)], kept, above))
            }
            StorageRow::RemoveAt => {
                let position = argument(1)?;
                let position = self.class(position)?;
                let kept = self.leaf(old, at(index))?;
                let after = self.offset(index, 1)?;
                let moved = self.leaf(old, at(after))?;
                Ok(self.cond(vec![Condition::Less(index, position)], kept, moved))
            }
            StorageRow::PlaceFront => {
                let placed = argument(1)?;
                let placed = self.class(placed)?;
                let placed = self.sub(placed, below.clone())?;
                let zero = self.zero();
                let before = self.offset(index, -1)?;
                let moved = self.leaf(old, at(before))?;
                Ok(self.cond(vec![Condition::Equal(index, zero)], placed, moved))
            }
            _ => {
                let after = self.offset(index, 1)?;
                self.leaf(old, at(after))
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
        let untouched = match self.loop_writes(block, root)? {
            Some(writes) => writes
                .iter()
                .all(|written| compare(path, written) == Overlap::Disjoint),
            None => false,
        };
        if untouched {
            let mut entries = Vec::new();
            for edge in self.graph.arms(block) {
                let argument = *edge.arguments.get(slot).ok_or_else(|| {
                    StateFailure(format!("a jump to block {block} lacks an argument"))
                })?;
                entries.push(self.leaf(argument, path.to_vec())?);
            }
            if let Some(first) = entries.first().copied()
                && entries.iter().all(|entry| *entry == first)
            {
                return Ok(Looked::Value(first));
            }
        }
        Ok(Looked::Value(self.values.intern(Node::Header {
            content,
            path: path.to_vec(),
        })))
    }

    /// Every path of `root` an instruction of `header`'s loop writes, its
    /// subscripts unspecified; `None` where one is not known.
    fn loop_writes(&mut self, header: usize, root: IrRootId) -> Result<Option<Vec<Path>>, StateFailure> {
        if let Some(writes) = self.loop_written.get(&(header, root)) {
            return Ok(writes.clone());
        }
        let writes = self.find_loop_writes(header, root)?;
        self.loop_written.insert((header, root), writes.clone());
        Ok(writes)
    }

    /// The write accesses of `root` in `header`'s loop [STATE-5], from each
    /// instruction's accesses: `None` where one is not resolved, or where an
    /// instruction gives the root a new content with no write access there.
    fn find_loop_writes(&mut self, header: usize, root: IrRootId) -> Result<Option<Vec<Path>>, StateFailure> {
        let form = self.form;
        let mut writes = Vec::new();
        for block in self.graph.bodies[header].clone() {
            for (index, instruction) in form.blocks[block].instructions.iter().enumerate() {
                let IrInstruction::Analysis(instruction) = instruction else {
                    continue;
                };
                if !instruction.new_contents().iter().any(|write| write.root == root) {
                    continue;
                }
                let mut reached = false;
                for access in self.accesses_with(Point::at(block, index)?, Subscripts::Unspecified)? {
                    if access.kind != AccessKind::Write || !access.place.may_reach(root) {
                        continue;
                    }
                    match access.place {
                        Accessed::Path { path, .. } => {
                            writes.push(path);
                            reached = true;
                        }
                        Accessed::Unresolved { .. } => return Ok(None),
                    }
                }
                if !reached {
                    return Ok(None);
                }
            }
        }
        Ok(Some(writes))
    }

    /// The places a place may name at `point`.
    pub(super) fn resolve_place(&mut self, place: IrPlaceId, point: Point) -> Result<Targets, StateFailure> {
        self.resolve_place_within(place, point, &mut NamedPlaces::new())
    }

    /// `resolve_place` within a resolution of reference contents
    /// that found `named` so far: a reference a loop rebinds to a path
    /// through itself names places through its own header content, which
    /// names no place known.
    fn resolve_place_within(
        &mut self,
        place: IrPlaceId,
        point: Point,
        named: &mut NamedPlaces,
    ) -> Result<Targets, StateFailure> {
        let form = self.form;
        let ir_place = form
            .analysis
            .places
            .get(place.index())
            .ok_or_else(|| StateFailure(format!("place {} is outside the table", place.0)))?;
        let key = form
            .analysis
            .roots
            .get(ir_place.base.index())
            .ok_or_else(|| StateFailure(format!("root {} is outside the table", ir_place.base.0)))?
            .key;
        let steps = ir_place.steps.iter().map(|step| Raw::Ir(*step)).collect::<RawPath>();
        match key {
            IrRootKey::Storage(_) => {
                let mut roots = ir_place.possible_roots.clone();
                if !roots.contains(&ir_place.base) {
                    roots.insert(0, ir_place.base);
                }
                Ok(Some(roots.into_iter().map(|root| (root, steps.clone())).collect()))
            }
            IrRootKey::Holder(_) => match ir_place.steps.first() {
                None => Ok(Some(vec![(ir_place.base, Vec::new())])),
                Some(IrStep::Referent) => {
                    let Some(content) = self.content_at(ir_place.base, point) else {
                        return Ok(None);
                    };
                    let Some(targets) = self.holder_targets(content, named)? else {
                        return Ok(None);
                    };
                    Ok(Some(
                        targets
                            .into_iter()
                            .map(|(root, mut path)| {
                                path.extend_from_slice(&steps[1..]);
                                (root, path)
                            })
                            .collect(),
                    ))
                }
                Some(_) => Ok(None),
            },
        }
    }

    /// The places a reference variable's content names, each content
    /// resolved once in a lookup.
    pub(super) fn holder_targets(
        &mut self,
        content: IrValueId,
        named: &mut NamedPlaces,
    ) -> Result<Targets, StateFailure> {
        self.parts += 1;
        if let Some(targets) = named.get(&content) {
            return Ok(targets.clone());
        }
        named.insert(content, None);
        let targets = self.holder_targets_of(content, named)?;
        named.insert(content, targets.clone());
        Ok(targets)
    }

    fn holder_targets_of(&mut self, content: IrValueId, named: &mut NamedPlaces) -> Result<Targets, StateFailure> {
        let form = self.form;
        match self.graph.defs.get(content.index()).copied().flatten() {
            Some(Def::Instruction { block, index }) => match &form.blocks[block].instructions[index] {
                IrInstruction::Analysis(IrAnalysisInstruction::EntryContent { root, .. }) => {
                    // An incoming reference names the storage its parameter
                    // root stands for.
                    let IrRootKey::Holder(binding) = form.analysis.roots[root.index()].key else {
                        return Ok(None);
                    };
                    let storage = IrRootKey::Storage(CheckedPlaceRoot::Binding(binding));
                    Ok(form
                        .analysis
                        .roots
                        .iter()
                        .position(|candidate| candidate.key == storage)
                        .and_then(IrRootId::from_index)
                        .map(|root| vec![(root, Vec::new())]))
                }
                IrInstruction::Analysis(IrAnalysisInstruction::Rebind { value, .. }) => {
                    self.path_targets(*value, named)
                }
                _ => Ok(None),
            },
            Some(Def::Parameter { block, slot }) => {
                let arguments = self.graph.incoming[block]
                    .iter()
                    .map(|edge| edge.arguments.get(slot).copied())
                    .collect::<Option<Vec<_>>>();
                let Some(arguments) = arguments else {
                    return Ok(None);
                };
                self.united(arguments, named, true)
            }
            None => Ok(None),
        }
    }

    /// The union of the places each of `values` names.
    fn united(&mut self, values: Vec<IrValueId>, named: &mut NamedPlaces, contents: bool) -> Result<Targets, StateFailure> {
        let mut united: Vec<(IrRootId, RawPath)> = Vec::new();
        for value in values {
            let targets = if contents {
                self.holder_targets(value, named)?
            } else {
                self.path_targets(value, named)?
            };
            let Some(targets) = targets else {
                return Ok(None);
            };
            for target in targets {
                if !united.contains(&target) {
                    united.push(target);
                }
            }
        }
        Ok(Some(united))
    }

    /// The places a path value names.
    pub(super) fn path_targets(&mut self, value: IrValueId, named: &mut NamedPlaces) -> Result<Targets, StateFailure> {
        let form = self.form;
        match self.graph.defs.get(value.index()).copied().flatten() {
            Some(Def::Instruction { block, index }) => {
                let point = Point::at(block, index)?;
                match &form.blocks[block].instructions[index] {
                    IrInstruction::Analysis(IrAnalysisInstruction::Borrow { place, .. }) => {
                        self.resolve_place_within(*place, point, named)
                    }
                    IrInstruction::Analysis(
                        IrAnalysisInstruction::Read { place, .. } | IrAnalysisInstruction::Take { place, .. },
                    ) => {
                        let ir_place = &form.analysis.places[place.index()];
                        let holder = matches!(
                            form.analysis.roots[ir_place.base.index()].key,
                            IrRootKey::Holder(_)
                        );
                        if holder && ir_place.steps.is_empty() {
                            match self.content_at(ir_place.base, point) {
                                Some(content) => self.holder_targets(content, named),
                                None => Ok(None),
                            }
                        } else {
                            self.resolve_place_within(*place, point, named)
                        }
                    }
                    _ => Ok(None),
                }
            }
            Some(Def::Parameter { block, slot }) => {
                let role = form.blocks[block].parameter_roles.get(slot).map(|role| role.of);
                match role {
                    Some(IrParameterOf::Delivered) => {
                        let arguments = self.graph.incoming[block]
                            .iter()
                            .map(|edge| edge.arguments.get(slot).copied())
                            .collect::<Option<Vec<_>>>();
                        match arguments {
                            Some(arguments) => self.united(arguments, named, false),
                            None => Ok(None),
                        }
                    }
                    Some(IrParameterOf::Content(_)) => self.holder_targets(value, named),
                    None => Ok(None),
                }
            }
            None => Ok(None),
        }
    }

    /// A path whose subscripts are values: each subscript's class, or the
    /// one unspecified value; a row's window part against the length the
    /// window had in `previous`. `None` for a path through a reference
    /// variable no resolution removed.
    ///
    /// `start` is what the path's root names. The path is walked down it as
    /// it is converted, so that a subscript of a shared map becomes a
    /// [`Step::Key`] and every other subscript an integer [`Step::Index`].
    pub(super) fn convert(
        &mut self,
        start: Option<Named>,
        raw: &[Raw],
        subscripts: Subscripts,
        previous: Option<IrValueId>,
    ) -> Result<Option<Path>, StateFailure> {
        let Some(mut at) = start else {
            return Ok(None);
        };
        let mut path = Vec::with_capacity(raw.len());
        for step in raw {
            let mut key = None;
            let step = match *step {
                Raw::Ir(IrStep::Referent) => return Ok(None),
                Raw::Ir(IrStep::Field(field)) => Step::Field(field),
                Raw::Ir(IrStep::Payload { variant, field }) => Step::Payload { variant, field },
                Raw::Ir(IrStep::Deref) => Step::Deref,
                Raw::Ir(IrStep::Index { offset, .. }) => {
                    let value = self.subscript(offset, subscripts)?;
                    if self.types.is_map(at) {
                        key = self.value_type(offset);
                        Step::Key(value)
                    } else {
                        Step::Index(value)
                    }
                }
                Raw::Ir(IrStep::Page(offset)) => Step::Page(self.subscript(offset, subscripts)?),
                Raw::Ir(IrStep::Range { start, end }) => Step::Range {
                    start: self.subscript(start, subscripts)?,
                    end: self.subscript(end, subscripts)?,
                },
                Raw::Ir(IrStep::All) => Step::All,
                Raw::Ir(IrStep::Measure(measure)) => Step::Measure(measure),
                Raw::Part(part) => {
                    let length = match (subscripts, previous) {
                        (Subscripts::Classes, Some(previous)) => Some(self.length(previous, &path)?),
                        _ => None,
                    };
                    Step::Part { part, length }
                }
            };
            at = self.types.step(at, &step, |_| key)?;
            path.push(step);
        }
        Ok(Some(path))
    }

    fn subscript(&mut self, value: IrValueId, subscripts: Subscripts) -> Result<ValueId, StateFailure> {
        match subscripts {
            Subscripts::Classes => self.class(value),
            Subscripts::Unspecified => Ok(self.values.intern(Node::Unspecified)),
        }
    }

    /// The value at `path` below `value`: at a measure its type's cell
    /// fixes, that constant, as [`Self::leaf`] gives it below a root
    /// [MSR-1, TYPE-12].
    pub(crate) fn sub(&mut self, value: ValueId, path: Path) -> Result<ValueId, StateFailure> {
        self.sub_in(value, path, &mut HashMap::new())
    }

    /// [`Self::sub`], where `found` holds the parts one lookup found so far:
    /// a value several inputs of its joins share is resolved once.
    fn sub_in(
        &mut self,
        value: ValueId,
        path: Path,
        found: &mut HashMap<(ValueId, Path), ValueId>,
    ) -> Result<ValueId, StateFailure> {
        let key = (value, path);
        if let Some(below) = found.get(&key) {
            return Ok(*below);
        }
        let below = self.sub_named(value, key.1.clone(), found)?;
        found.insert(key, below);
        Ok(below)
    }

    fn sub_named(
        &mut self,
        value: ValueId,
        path: Path,
        found: &mut HashMap<(ValueId, Path), ValueId>,
    ) -> Result<ValueId, StateFailure> {
        if let (Some(start), Some((step @ Step::Measure(_), prefix))) = (self.values.named(value), path.split_last()) {
            let measured = self.types.walk(start, prefix, |key| self.values.ty(key))?;
            if let Some(constant) = self.fixed_constant(Some(measured), step)? {
                return Ok(constant);
            }
        }
        let named = match (self.values.named(value), path.last()) {
            (Some(start), _) => Some(self.types.walk(start, &path, |key| self.values.ty(key))?),
            (None, Some(Step::Measure(_))) => Some(Named::Value(CheckedType::Integer(IntegerType::U64))),
            (None, _) => None,
        };
        let below = self.sub_of(value, path, found)?;
        if let Some(named) = named {
            self.values.note_named(below, named)?;
        }
        Ok(below)
    }

    /// The constant the measure `step` is where the type of what it measures,
    /// `measured`, fixes it [MSR-1, TYPE-12], below a root or a value alike.
    fn fixed_constant(&mut self, measured: Option<Named>, step: &Step) -> Result<Option<ValueId>, StateFailure> {
        let (Some(Named::Value(ty)), Step::Measure(measure)) = (measured, step) else {
            return Ok(None);
        };
        self.fixed_measure_value(ty, *measure)
    }

    /// How many times a part of a value, a reference's measure or the places
    /// a reference variable names were resolved so far.
    #[cfg_attr(not(test), expect(dead_code, reason = "the state's tests count the parts a chain of joins resolves"))]
    pub(crate) const fn parts_resolved(&self) -> usize {
        self.parts
    }

    fn sub_of(
        &mut self,
        value: ValueId,
        path: Path,
        found: &mut HashMap<(ValueId, Path), ValueId>,
    ) -> Result<ValueId, StateFailure> {
        self.parts += 1;
        if path.is_empty() {
            return Ok(value);
        }
        let node = self.values.node(value).clone();
        let joined = |base: &Path| {
            let mut full = base.clone();
            full.extend_from_slice(&path);
            full
        };
        match node {
            Node::Entry { root, path: base } => Ok(self.values.intern(Node::Entry {
                root,
                path: joined(&base),
            })),
            Node::Leaf { content, path: base } | Node::Header { content, path: base } => {
                self.leaf(content, joined(&base))
            }
            Node::Fresh { content, path: base } => Ok(self.values.intern(Node::Fresh {
                content,
                path: joined(&base),
            })),
            Node::Sub { value, path: base } => Ok(self.values.intern(Node::Sub {
                value,
                path: joined(&base),
            })),
            Node::Cond {
                conditions,
                then,
                otherwise,
            } => {
                let then = self.sub_in(then, path.clone(), found)?;
                let otherwise = self.sub_in(otherwise, path, found)?;
                Ok(self.cond(conditions, then, otherwise))
            }
            Node::Select { join, arms } => {
                let mut below = Vec::with_capacity(arms.len());
                for arm in arms {
                    below.push(self.sub_in(arm, path.clone(), found)?);
                }
                self.select(join.index(), below)
            }
            Node::Construct {
                variant, fields, ..
            } => {
                let field = match (variant, path[0]) {
                    (None, Step::Field(field)) => Some(field),
                    (Some(variant), Step::Payload { variant: selected, field }) if selected == variant => {
                        Some(field)
                    }
                    _ => None,
                };
                match field.and_then(|field| fields.get(field as usize).copied()) {
                    Some(field) => self.sub_in(field, path[1..].to_vec(), found),
                    None => Ok(self.values.intern(Node::Sub { value, path })),
                }
            }
            Node::Opaque(_)
            | Node::Operation { .. }
            | Node::Offset { .. }
            | Node::Constant(_)
            | Node::ConstGeneric(_)
            | Node::DerivedConst(_)
            | Node::Iteration(_)
            | Node::Unspecified => Ok(self.values.intern(Node::Sub { value, path })),
            #[cfg(test)]
            Node::WaitParameter(_) => Ok(self.values.intern(Node::Sub { value, path })),
        }
    }

    /// `then` where every condition holds, and `otherwise` elsewhere: where a
    /// condition never holds, `otherwise`.
    pub(super) fn cond(&mut self, conditions: Vec<Condition>, then: ValueId, otherwise: ValueId) -> ValueId {
        if conditions.is_empty() || then == otherwise {
            return then;
        }
        if conditions.iter().any(|condition| self.never_holds(condition)) {
            return otherwise;
        }
        self.values.intern(Node::Cond {
            conditions,
            then,
            otherwise,
        })
    }

    /// Whether `condition` holds in no state: two integer constants that
    /// differ are equal.
    fn never_holds(&self, condition: &Condition) -> bool {
        let Condition::Equal(left, right) = condition else {
            return false;
        };
        let constant = |value: ValueId| match self.values.node(value) {
            Node::Operation { row, operands } if operands.is_empty() => match self.values.row_at(*row) {
                Some(IrOperation::Constant(crate::IrConstant::Integer { ty, bits })) => Some((Some(*ty), i128::from(*bits))),
                _ => None,
            },
            Node::Constant(value) => Some((None, *value)),
            _ => None,
        };
        match (constant(*left), constant(*right)) {
            (Some((left_type, left)), Some((right_type, right))) => left_type == right_type && left != right,
            _ => false,
        }
    }

    /// The value of the arm the join at `block` was reached by: the one value
    /// where every arm gives it.
    pub(super) fn select(&mut self, block: usize, arms: Vec<ValueId>) -> Result<ValueId, StateFailure> {
        if let Some(first) = arms.first().copied()
            && arms.iter().all(|arm| *arm == first)
        {
            return Ok(first);
        }
        let join = crate::ir::IrBlockId(
            u32::try_from(block).map_err(|_| StateFailure("too many blocks".to_owned()))?,
        );
        Ok(self.values.intern(Node::Select { join, arms }))
    }

    /// The value a measure of a value of `ty` is, where the type's Measures
    /// cell fixes it [MSR-1]: the type's const argument [STATE-2].
    pub(crate) fn fixed_measure_value(
        &mut self,
        ty: CheckedType,
        measure: CheckedMeasure,
    ) -> Result<Option<ValueId>, StateFailure> {
        fixed_measure_const(ty, measure)
            .map(|constant| self.const_argument(constant))
            .transpose()
    }

    /// The content `root` holds at `point`.
    pub(crate) fn content_at(&self, root: IrRootId, point: Point) -> Option<IrValueId> {
        self.graph
            .content_at(self.form, root, point.block.index(), point.index)
    }
}

/// The constant a measure of a value of `ty` is, where the type's Measures
/// cell fixes it [MSR-1, TYPE-12]: an exact constant, a fixed array's
/// length or a fixed window's capacity, a const generic included [MSR-6].
pub(crate) fn fixed_measure_const(ty: CheckedType, measure: CheckedMeasure) -> Option<CheckedConst> {
    let measured = ty.measured()?;
    match (measure.cell(measured), ty, measure) {
        (MeasureCell::ExactConstant(constant), _, _) => Some(CheckedConst::Value(constant)),
        (MeasureCell::ExactTypeConstant, CheckedType::Array { length, .. }, CheckedMeasure::Length) => Some(length),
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
