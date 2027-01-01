//! Values at a point: what a place, a root's path, or a relation's read holds
//! there.

use std::collections::HashMap;

use super::super::number::Num;
use super::super::relation::{Linear, Read, Root, Shared, Step as ReadStep, Version};
use super::super::sources::operations;
#[cfg(test)]
use super::super::tallies::{self, Tally};
use super::facts::{ClauseRoot, ClauseRoots};
use super::table::Subscripts;
use super::targets::{Naming, Sought};
use super::types::{Named, Types};
use super::values::{Node, Path, Step, ValueId};
use super::{Point, State, StateFailure};
use crate::ir::{
    IrAnalysisCall, IrAnalysisInstruction, IrConversionMode, IrInstruction, IrIntegerOperation,
    IrOperation, IrPlaceId, IrRootId, IrRootKey, IrValueId,
};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::model::{
    BindingId, CheckedConstantId, CheckedMeasure, CheckedNominalKind, CheckedType, IntegerType,
};
use crate::semantic::place_graph::PlaceId;

/// The value of each shared application and subscript offset one resolution
/// has evaluated, so that each is evaluated once however many places name it
/// [`Shared`].
pub(crate) type Evaluated = HashMap<(usize, Below), Option<ValueId>>;

/// How the reads below a shared value are resolved: at a range clause's bound
/// variables' values, at a point's state, or under a contract's binder.
#[derive(Clone, Copy, Eq, Hash, PartialEq)]
pub(crate) enum Below {
    Bound,
    State,
    Binder,
}

impl Below {
    /// How a clause's reads are resolved at the values `bound`.
    const fn of(bound: &[ValueId]) -> Self {
        if bound.is_empty() {
            Self::State
        } else {
            Self::Bound
        }
    }
}

/// What a relation's affine sum is the value of.
#[derive(Clone, Copy)]
pub(crate) enum SumOf {
    /// A subscript: the integer the sum is [REL-2].
    Subscript,
    /// An operation row's operand, or a named step's value, of this type or
    /// of no integer type: two applications of a row are one value where
    /// their operands are one [STATE-3], so it is a program's value.
    Operand(Option<IntegerType>),
}

/// Where a read's steps begin.
#[derive(Clone, Debug)]
pub(crate) enum ReadBase {
    /// A value: the steps select parts of it.
    Value(ValueId),
    /// A root's storage at a path, read at entry or at a point.
    Root {
        root: IrRootId,
        path: Path,
        entry: bool,
        at: Point,
    },
}

/// One member a path selects.
pub(crate) enum Member {
    /// A field, a `Box`'s `inner` or a measure, by its name.
    Named(String),
    /// The element at a value.
    Element(ValueId),
}

/// The members a path selects: as a path writes them, and as a relation's
/// read takes them with the value of each of its subscripts beside it, whose
/// own offset says nothing.
#[derive(Default)]
pub(crate) struct Members {
    pub(crate) written: Vec<Member>,
    pub(crate) steps: Vec<ReadStep>,
    pub(crate) subscripts: Vec<ValueId>,
}

impl State<'_> {
    #[cfg(test)]
    pub(crate) fn reference_path(
        &mut self,
        value: IrValueId,
    ) -> Result<Option<(IrRootId, Path)>, StateFailure> {
        match self.naming_of(value)? {
            Some(naming) => self.single_path(&naming),
            None => Ok(None),
        }
    }

    /// The value at a place at `point`; a place through a reference that
    /// names one of several holds what the one it names holds, and a place
    /// that is not known has none. A run reference's own `len`, `r^.len`, is
    /// a value of the reference [REF-4], whichever places it names.
    pub(crate) fn place_value(
        &mut self,
        point: Point,
        place: IrPlaceId,
    ) -> Result<Option<ValueId>, StateFailure> {
        if let Some(measure) = self.referent_measure_read(point, place)? {
            return Ok(Some(measure));
        }
        match self.place_naming(place, point, usize::MAX)? {
            Some(naming) => self.held(naming, point, &[]),
            None => Ok(None),
        }
    }

    /// The measure `measure` of the place's first `keep` steps, read as
    /// [`Self::place_value`] reads the place.
    pub(crate) fn place_measure(
        &mut self,
        point: Point,
        place: IrPlaceId,
        keep: usize,
        measure: CheckedMeasure,
    ) -> Result<Option<ValueId>, StateFailure> {
        if let Some(value) = self.sliced_measure(place, keep, measure)? {
            return Ok(Some(value));
        }
        match self.place_naming(place, point, keep)? {
            Some(naming) => self.held(naming, point, &[Step::Measure(measure)]),
            None => Ok(None),
        }
    }

    /// The checked type of the value at the place's first `keep` steps.
    pub(crate) fn place_type(
        &mut self,
        point: Point,
        place: IrPlaceId,
        keep: usize,
    ) -> Result<Option<CheckedType>, StateFailure> {
        match self.place_naming(place, point, keep)? {
            Some(naming) => self.naming_type(&naming),
            None => Ok(None),
        }
    }

    /// The checked type of the value an access of the state's graph names, or
    /// of an element of the run it names, the same at each of its places;
    /// `None` where the state does not type it.
    pub(crate) fn accessed_type(&self, node: PlaceId) -> Result<Option<CheckedType>, StateFailure> {
        let mut at = node;
        let mut path = Path::new();
        loop {
            let Some(arm) = self.places.arms(at).first().copied() else {
                return Ok(None);
            };
            let Some((parent, step)) = self.places.last(arm) else {
                at = arm;
                break;
            };
            path.push(step);
            at = parent;
        }
        path.reverse();
        let Some(root) = self.places.roots(at).first().copied() else {
            return Ok(None);
        };
        let Some(named) = self.root_named(root)? else {
            return Ok(None);
        };
        Ok(
            match self
                .types
                .walk(named, &path, |value| self.values.named(value))?
            {
                Named::Value(ty) | Named::Run(ty) => Some(ty),
                Named::Tag(_) => Some(CheckedType::Integer(IntegerType::U32)),
            },
        )
    }

    /// Whether the place names one place at `point`, whichever way the
    /// function reached it: the arms of a join that name one element by equal
    /// subscripts name one place.
    pub(crate) fn names_one_place(
        &mut self,
        point: Point,
        place: IrPlaceId,
    ) -> Result<bool, StateFailure> {
        Ok(self
            .resolve_place(place, point, Subscripts::Classes)?
            .is_some_and(|placed| {
                placed.unresolved.is_empty()
                    && placed
                        .node
                        .is_some_and(|(node, _)| self.places.single(node))
            }))
    }

    /// The one root a place names at `point` and the path below it of the
    /// place's first `keep` steps; `None` where [`Self::single_path`] gives
    /// none.
    #[cfg(test)]
    pub(crate) fn place_path(
        &mut self,
        point: Point,
        place: IrPlaceId,
        keep: usize,
    ) -> Result<Option<(IrRootId, Path)>, StateFailure> {
        match self.place_naming(place, point, keep)? {
            Some(naming) => self.single_path(&naming),
            None => Ok(None),
        }
    }

    /// The one place `naming` names, as a root and a path below it; `None`
    /// where it names several or none known, or where a loop changes which
    /// one it is.
    #[cfg(test)]
    pub(super) fn single_path(
        &mut self,
        naming: &Naming,
    ) -> Result<Option<(IrRootId, Path)>, StateFailure> {
        let Some(target) = self.single_target(naming)? else {
            return Ok(None);
        };
        let path = self.target_path(&target)?;
        let carried = |value: ValueId| matches!(self.values.node(value), Node::Target { .. });
        Ok(path
            .filter(|path| !path.iter().flat_map(Step::values).any(carried))
            .map(|path| (target.0, path)))
    }

    /// The checked type the value at `path` below `root` has.
    #[cfg(test)]
    pub(crate) fn path_type(
        &self,
        root: IrRootId,
        path: &[Step],
    ) -> Result<Option<CheckedType>, StateFailure> {
        let Some(named) = self.root_named(root)? else {
            return Ok(None);
        };
        Ok(self
            .types
            .walk(named, path, |value| self.values.named(value))?
            .ty())
    }

    /// The roots a place may name at `point`, through the references it
    /// reads there; `None` where they are not known.
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "the state's tests and recording read a place's roots"
        )
    )]
    pub(crate) fn place_roots(
        &mut self,
        point: Point,
        place: IrPlaceId,
    ) -> Result<Option<Vec<IrRootId>>, StateFailure> {
        Ok(self
            .resolve_place(place, point, Subscripts::Classes)?
            .map(|placed| {
                let mut roots = placed
                    .node
                    .map_or_else(Vec::new, |(node, _)| self.places.roots(node));
                roots.extend(placed.unresolved);
                roots
            }))
    }

    /// Every place a place may name at `point`, as a root and a path below it.
    #[cfg(test)]
    pub(crate) fn place_paths(
        &mut self,
        point: Point,
        place: IrPlaceId,
    ) -> Result<Option<Vec<(IrRootId, Path)>>, StateFailure> {
        let targets = match self.place_naming(place, point, usize::MAX)? {
            Some(naming) => self.targets(&naming)?,
            None => None,
        };
        let Some(targets) = targets else {
            return Ok(None);
        };
        let mut paths = Vec::with_capacity(targets.len());
        for target in targets {
            match self.target_path(&target)? {
                Some(path) => paths.push((target.0, path)),
                None => return Ok(None),
            }
        }
        Ok(Some(paths))
    }

    /// The value `root` holds at `path` at `point`, where it holds one.
    pub(crate) fn value_at(
        &mut self,
        point: Point,
        root: IrRootId,
        path: &[Step],
    ) -> Result<Option<ValueId>, StateFailure> {
        if let Some(constant) = self.constant_root(root) {
            let version = self.named_constant(constant)?;
            return self.sub(version, path.to_vec()).map(Some);
        }
        match self.content_at(root, point) {
            Some(content) => Ok(Some(self.leaf(content, path.to_vec())?)),
            None => Ok(None),
        }
    }

    /// The named constant whose storage `root` is.
    pub(super) fn constant_root(&self, root: IrRootId) -> Option<CheckedConstantId> {
        match self.form.analysis.roots.get(root.index())?.key {
            IrRootKey::Storage(CheckedPlaceRoot::Constant(constant)) => Some(constant),
            _ => None,
        }
    }

    /// The value `root` held at `path` where the body was entered.
    pub(crate) fn entry_value(
        &mut self,
        root: IrRootId,
        path: &[Step],
    ) -> Result<Option<ValueId>, StateFailure> {
        match self.entry_content(root) {
            Some(content) => Ok(Some(self.leaf(content, path.to_vec())?)),
            None => Ok(None),
        }
    }

    /// The value a relation's read [REL-1] names at `point`: a parameter's or
    /// a local binding's path, at entry or at the point, a const generic's
    /// symbolic constant, a named constant's path, or the application of a row to the values of its
    /// operands. Every other root names no
    /// storage of the state, and a pages or whole-selection step names no
    /// value here. A read keys a `Box`'s `inner` as field 0; the read's steps
    /// are walked down what the root names, and field 0 of a `Box` selects
    /// its content, as the table keys it.
    pub(crate) fn value_of(
        &mut self,
        point: Point,
        read: &Read,
    ) -> Result<Option<ValueId>, StateFailure> {
        self.value_in(point, read, &mut Evaluated::new())
    }

    /// [`Self::value_of`], within the resolution that has `evaluated`.
    pub(crate) fn value_in(
        &mut self,
        point: Point,
        read: &Read,
        evaluated: &mut Evaluated,
    ) -> Result<Option<ValueId>, StateFailure> {
        let mut subscripts = Vec::new();
        for step in &read.steps {
            if let ReadStep::Index(offset) = step {
                let Some(index) = self.offset_in(point, &Vec::new(), &[], offset, evaluated)?
                else {
                    return Ok(None);
                };
                subscripts.push(index);
            }
        }
        self.binding_in(point, read, &subscripts, evaluated)
    }

    /// The value of a subscript's offset, as [`Self::clause_linear`] reads it.
    fn offset_in(
        &mut self,
        at: Point,
        roots: &ClauseRoots,
        bound: &[ValueId],
        offset: &Shared<Linear<Read>>,
        evaluated: &mut Evaluated,
    ) -> Result<Option<ValueId>, StateFailure> {
        let below = Below::of(bound);
        if let Some(value) = evaluated.get(&(offset.address(), below)) {
            return Ok(*value);
        }
        let value = self.clause_linear(at, roots, bound, offset, SumOf::Subscript, evaluated)?;
        evaluated.insert((offset.address(), below), value);
        Ok(value)
    }

    /// Read with subscripts already resolved by the input's binder.
    pub(crate) fn read_binding(
        &mut self,
        point: Point,
        read: &Read,
        subscripts: &[ValueId],
    ) -> Result<Option<ValueId>, StateFailure> {
        self.binding_in(point, read, subscripts, &mut Evaluated::new())
    }

    /// [`Self::read_binding`], within the resolution that has `evaluated`.
    fn binding_in(
        &mut self,
        point: Point,
        read: &Read,
        subscripts: &[ValueId],
        evaluated: &mut Evaluated,
    ) -> Result<Option<ValueId>, StateFailure> {
        let (binding, parameter) = match &read.root {
            Root::Parameter(position) => (self.parameter_binding(*position), true),
            Root::Local(binding) => (Some(*binding), false),
            // A certificate's `i` and `j` are the names of the two
            // iterations of the loop it is written on [PAR-3].
            Root::Iteration(position) => {
                let Some(name) = self
                    .iteration_names
                    .and_then(|names| names.get(usize::from(*position)).copied())
                else {
                    return Ok(None);
                };
                return self.read_from(ReadBase::Value(name), &read.steps, subscripts);
            }
            Root::Apply(application) => {
                let key = (application.address(), Below::State);
                let applied = match evaluated.get(&key) {
                    Some(value) => *value,
                    None => {
                        let mut operands = Vec::with_capacity(application.operands.len());
                        for (position, operand) in application.operands.iter().enumerate() {
                            let of = operations::operand_of(&application.row, position);
                            let Some(value) = self.linear_in(point, operand, of, evaluated)? else {
                                return Ok(None);
                            };
                            operands.push(value);
                        }
                        let applied = operations::application(self, &application.row, operands)?;
                        evaluated.insert(key, applied);
                        applied
                    }
                };
                let Some(applied) = applied else {
                    return Ok(None);
                };
                return self.read_from(ReadBase::Value(applied), &read.steps, subscripts);
            }
            // [MSR-6] a const generic is one symbolic constant wherever it is
            // read, in a certificate's step and a subscript as in a relation.
            Root::ConstGeneric(declaration, ty) => {
                return self.const_generic(*declaration, *ty).map(Some);
            }
            Root::DerivedConst(id, ty) => return self.derived_const(*id, *ty).map(Some),
            Root::Float { ty, bits } => return self.float_constant(*ty, *bits),
            Root::Const(declaration) => {
                let version = self.declared_constant(*declaration)?;
                return self.read_from(ReadBase::Value(version), &read.steps, subscripts);
            }
            _ => (None, false),
        };
        let Some(binding) = binding else {
            return Ok(None);
        };
        if let Some(measure) = self.held_reference_measure(point, binding, parameter, read)? {
            return Ok(Some(measure));
        }
        let steps = match read.steps.first() {
            Some(ReadStep::Referent) => &read.steps[1..],
            _ => read.steps.as_slice(),
        };
        // A read through a reference variable that is not at entry begins at
        // the place its reference names: the reference a parameter held at
        // entry for a postcondition's read at the exit [MSR-3], and the one
        // the variable holds at `point` for any other read. Every other read
        // begins at the binding's own storage.
        let entry = read.version == Version::Entry;
        if let (Some(holder), Some(ReadStep::Referent), false) = (
            self.root_of(IrRootKey::Holder(binding)),
            read.steps.first(),
            entry,
        ) {
            let content = if parameter && read.version == Version::Exit {
                self.entry_content(holder)
            } else {
                self.content_at(holder, point)
            };
            let Some(content) = content else {
                return Ok(None);
            };
            let naming = self.naming_by(content)?;
            return self.read_through(naming, point, steps, subscripts);
        }
        match self.root_of(IrRootKey::Storage(CheckedPlaceRoot::Binding(binding))) {
            Some(root) => self.read_from(
                ReadBase::Root {
                    root,
                    path: Vec::new(),
                    entry,
                    at: point,
                },
                steps,
                subscripts,
            ),
            None => Ok(None),
        }
    }

    /// The value a read's `steps` select below the place `naming` names, its
    /// root as it stands at `at`.
    fn read_through(
        &mut self,
        naming: Naming,
        at: Point,
        steps: &[ReadStep],
        subscripts: &[ValueId],
    ) -> Result<Option<ValueId>, StateFailure> {
        match self.sought(&naming)? {
            None => Ok(None),
            Some(Sought::Place(target)) => {
                let Some(path) = self.target_path(&target)? else {
                    return Ok(None);
                };
                let base = ReadBase::Root {
                    root: target.0,
                    path,
                    entry: false,
                    at,
                };
                self.read_from(base, steps, subscripts)
            }
            Some(Sought::Several(asked)) => {
                match self.steps_below(asked.named, steps, subscripts)? {
                    Some(below) => self.held(naming, at, &below),
                    None => Ok(None),
                }
            }
        }
    }

    /// The value a read's `steps` select below the referent of the reference
    /// argument at `position`, its root as it stands at `at`.
    pub(crate) fn read_argument(
        &mut self,
        (call, position): (&IrAnalysisCall, usize),
        at: Point,
        steps: &[ReadStep],
        subscripts: &[ValueId],
    ) -> Result<Option<ValueId>, StateFailure> {
        match self.argument_naming(call, position)? {
            Some(naming) => self.read_through(naming, at, steps, subscripts),
            None => Ok(None),
        }
    }

    /// A read `r^.len` of the run reference a reference variable holds: the
    /// reference's own measure [REF-4], of the reference a parameter held
    /// at entry for a postcondition's read at the exit [MSR-3] and of the
    /// one it holds at `point` for any other read. An entry-version read
    /// reads the parameter's storage at entry, which is that measure too.
    fn held_reference_measure(
        &mut self,
        point: Point,
        binding: BindingId,
        parameter: bool,
        read: &Read,
    ) -> Result<Option<ValueId>, StateFailure> {
        let [ReadStep::Referent, ReadStep::Measure(measure)] = read.steps.as_slice() else {
            return Ok(None);
        };
        if read.version == Version::Entry {
            return Ok(None);
        }
        let Some(holder) = self.root_of(IrRootKey::Holder(binding)) else {
            return Ok(None);
        };
        let content = if parameter && read.version == Version::Exit {
            self.entry_content(holder)
        } else {
            self.content_at(holder, point)
        };
        match content {
            Some(content) => self.reference_measure(content, *measure),
            None => Ok(None),
        }
    }

    /// The value a read's `steps` select below `base`, `subscripts` holding
    /// the value of each of its subscripts in order; `None` where a step
    /// names no value here. A step that names no part of what it is applied
    /// to is a defect of the read or of the table.
    pub(crate) fn read_from(
        &mut self,
        base: ReadBase,
        steps: &[ReadStep],
        subscripts: &[ValueId],
    ) -> Result<Option<ValueId>, StateFailure> {
        let (at, mut path) = match &base {
            ReadBase::Value(value) => match self.values.named(*value) {
                Some(named) => (named, Vec::new()),
                None if matches!(steps, [] | [ReadStep::WholeSelection]) => {
                    return Ok(Some(*value));
                }
                None => return Ok(None),
            },
            ReadBase::Root { root, path, .. } => {
                let Some(named) = self.root_named(*root)? else {
                    return Ok(None);
                };
                (
                    self.types
                        .walk(named, path, |value| self.values.named(value))?,
                    path.clone(),
                )
            }
        };
        let Some(below) = self.steps_below(at, steps, subscripts)? else {
            return Ok(None);
        };
        match base {
            ReadBase::Value(value) => Ok(Some(self.sub(value, below)?)),
            ReadBase::Root {
                root,
                entry,
                at: point,
                ..
            } => {
                path.extend(below);
                if entry {
                    self.entry_value(root, &path)
                } else {
                    self.value_at(point, root, &path)
                }
            }
        }
    }

    /// The members `path` selects below the storage `root`; `None` where a
    /// step is no field, `Box` content, element or measure.
    pub(crate) fn members_of_root(
        &self,
        root: IrRootId,
        path: &[Step],
    ) -> Result<Option<Members>, StateFailure> {
        match self.root_named(root)? {
            Some(named) => self.members(named, path),
            None => Ok(None),
        }
    }

    /// [`Self::members_of_root`], below a value. A run borrow carries its
    /// element type in the IR. Its captured length is a value of the
    /// reference [REF-4], with no member path below that element.
    pub(crate) fn members_of_value(
        &mut self,
        value: ValueId,
        path: &[Step],
    ) -> Result<Option<Members>, StateFailure> {
        if let [Step::Measure(CheckedMeasure::Length)] = path
            && let Node::Opaque(reference) = *self.values.node(value)
            && matches!(
                self.reference_named(reference, &mut HashMap::new())?,
                Some(Named::Run(_))
            )
        {
            return Ok(None);
        }
        match self.values.named(value) {
            Some(named) => self.members(named, path),
            None => Ok(None),
        }
    }

    fn members(&self, mut at: Named, path: &[Step]) -> Result<Option<Members>, StateFailure> {
        let mut members = Members::default();
        for step in path {
            let (name, read) = match (step, at.ty().and_then(|ty| self.types.nominal(ty))) {
                (Step::Field(field), Some(CheckedNominalKind::Struct { fields })) => {
                    match fields.get(*field as usize) {
                        Some(declared) => (declared.name.as_str(), ReadStep::Field(*field)),
                        None => return Ok(None),
                    }
                }
                (Step::Deref, _) => ("inner", ReadStep::Field(0)),
                (Step::Measure(measure), _) => (measure.spelling(), ReadStep::Measure(*measure)),
                (Step::Index(index), _) => {
                    members.written.push(Member::Element(*index));
                    members
                        .steps
                        .push(ReadStep::Index(Shared::new(Linear::constant(0))));
                    members.subscripts.push(*index);
                    at = self
                        .types
                        .step(at, step, |value| self.values.named(value))?;
                    continue;
                }
                _ => return Ok(None),
            };
            members.written.push(Member::Named(name.to_owned()));
            members.steps.push(read);
            at = self
                .types
                .step(at, step, |value| self.values.named(value))?;
        }
        Ok(Some(members))
    }

    /// The steps a read's `steps` take below what `at` names, `subscripts`
    /// holding the value of each of its subscripts in order; `None` where one
    /// names no value here.
    fn steps_below(
        &self,
        mut at: Named,
        steps: &[ReadStep],
        subscripts: &[ValueId],
    ) -> Result<Option<Path>, StateFailure> {
        let mut subscripts = subscripts.iter().copied();
        let mut path = Vec::with_capacity(steps.len());
        let mut written = steps.iter();
        while let Some(step) = written.next() {
            let step = match step {
                // [MSR-1] a page selector and what follows it are one step:
                // the page a subscript selects, or the count of the pages.
                ReadStep::Pages => match written.next() {
                    Some(ReadStep::Index(_)) => {
                        let Some(page) = subscripts.next() else {
                            return Ok(None);
                        };
                        Step::Page(page)
                    }
                    Some(ReadStep::Measure(_)) => Step::Measure(CheckedMeasure::Pages),
                    _ => return Ok(None),
                },
                ReadStep::Field(0) if at.ty().is_some_and(|ty| self.types.is_box(ty)) => {
                    Step::Deref
                }
                ReadStep::Field(field) => Step::Field(*field),
                ReadStep::Payload { variant, field } => Step::Payload {
                    variant: *variant,
                    field: *field,
                },
                ReadStep::Measure(measure) => Step::Measure(*measure),
                ReadStep::Tag => Step::Tag,
                ReadStep::Index(_) => {
                    let Some(index) = subscripts.next() else {
                        return Ok(None);
                    };
                    if self.types.is_map(at) {
                        Types::map_step(index, self.values.named(index))
                    } else {
                        Step::Index(index)
                    }
                }
                // The whole selection is the value it selects [MSR-3],
                // whatever its type.
                ReadStep::WholeSelection => continue,
                ReadStep::Referent => return Ok(None),
            };
            at = self
                .types
                .step(at, &step, |value| self.values.named(value))?;
            path.push(step);
        }
        Ok(Some(path))
    }

    /// A subscript of unknown value: the value a range clause's subscripts
    /// are read at to find the version and path its read selects below
    /// (`derive::problem`), no condition on it deciding where a write
    /// meets it.
    pub(crate) fn unspecified(&mut self) -> ValueId {
        self.values.intern(Node::Unspecified)
    }

    /// The value `steps` select below what `root` stands for.
    pub(crate) fn read_root(
        &mut self,
        root: ClauseRoot,
        steps: &[ReadStep],
        subscripts: &[ValueId],
    ) -> Result<Option<ValueId>, StateFailure> {
        let below = match steps.first() {
            Some(ReadStep::Referent) => &steps[1..],
            _ => steps,
        };
        let (call, position, at) = match root {
            ClauseRoot::Value(value) => {
                return self.read_from(ReadBase::Value(value), below, subscripts);
            }
            ClauseRoot::Argument { call, position, at } => (call, position, at),
        };
        let form = self.form;
        let Some(IrInstruction::Analysis(
            IrAnalysisInstruction::Call { call, .. }
            | IrAnalysisInstruction::ContextStart { call, .. },
        )) = form.blocks[call.block.index()].instructions.get(call.index)
        else {
            return Err(StateFailure(format!(
                "a range clause's argument is of no call at {call:?}"
            )));
        };
        // A run reference's `len` is the argument's own [REF-4].
        if let ([ReadStep::Referent, ReadStep::Measure(measure)], Some(argument)) =
            (steps, call.arguments.get(position))
            && let Some(measure) = self.reference_measure(argument.value, *measure)?
        {
            return Ok(Some(measure));
        }
        self.read_argument((call, position), at, below, subscripts)
    }

    /// The value a range clause's `read` names, read at `at`, `subscripts`
    /// holding the value of each of its subscripts in order: a root in
    /// `roots` at the read's version stands for what
    /// [`super::facts::ClauseRoot`] says, a leading `^` selecting a reference
    /// parameter's referent; a row's application at its operands' values; and every
    /// other root as [`Self::read_binding`] reads it at `at`. A bound
    /// variable names no value here, in an operand neither.
    pub(crate) fn clause_read(
        &mut self,
        at: Point,
        roots: &ClauseRoots,
        read: &Read,
        subscripts: &[ValueId],
    ) -> Result<Option<ValueId>, StateFailure> {
        self.clause_read_in(at, roots, &[], read, subscripts, &mut Evaluated::new())
    }

    /// [`Self::clause_read`], within the resolution that has `evaluated`, a
    /// bound variable in an operand being its value in `bound`.
    fn clause_read_in(
        &mut self,
        at: Point,
        roots: &ClauseRoots,
        bound: &[ValueId],
        read: &Read,
        subscripts: &[ValueId],
        evaluated: &mut Evaluated,
    ) -> Result<Option<ValueId>, StateFailure> {
        if let Some((_, _, root)) = roots
            .iter()
            .find(|(root, version, _)| *root == read.root && *version == read.version)
        {
            return self.read_root(*root, &read.steps, subscripts);
        }
        match &read.root {
            Root::Bound(_) => Ok(None),
            Root::Apply(application) => {
                let key = (application.address(), Below::of(bound));
                let applied = match evaluated.get(&key) {
                    Some(value) => *value,
                    None => {
                        let mut operands = Vec::with_capacity(application.operands.len());
                        for (position, operand) in application.operands.iter().enumerate() {
                            let of = operations::operand_of(&application.row, position);
                            let Some(value) =
                                self.clause_linear(at, roots, bound, operand, of, evaluated)?
                            else {
                                return Ok(None);
                            };
                            operands.push(value);
                        }
                        let applied = operations::application(self, &application.row, operands)?;
                        evaluated.insert(key, applied);
                        applied
                    }
                };
                let Some(applied) = applied else {
                    return Ok(None);
                };
                self.read_from(ReadBase::Value(applied), &read.steps, subscripts)
            }
            _ => self.binding_in(at, read, subscripts, evaluated),
        }
    }

    /// The value of each subscript of `part`, in order, where `value` is
    /// that part of a root: those of the last steps of the path `value` is
    /// read along. They are a candidate alone; whether `part` at them is
    /// `value` is [`Self::clause_read`]'s to say. None where `value` is read
    /// along no path that long.
    pub(crate) fn subscripts_to(&self, value: ValueId, part: &Read) -> Option<Vec<ValueId>> {
        let steps = match part.steps.first() {
            Some(ReadStep::Referent) => &part.steps[1..],
            _ => part.steps.as_slice(),
        };
        if !steps.iter().any(|step| matches!(step, ReadStep::Index(_))) {
            return Some(Vec::new());
        }
        let (Node::Entry { path, .. }
        | Node::Leaf { path, .. }
        | Node::Header { path, .. }
        | Node::Fresh { path, .. }
        | Node::Sub { path, .. }) = self.values.node(value)
        else {
            return None;
        };
        let below = &path[path.len().checked_sub(steps.len())?..];
        steps
            .iter()
            .zip(below)
            .filter(|(step, _)| matches!(step, ReadStep::Index(_)))
            .map(|(_, step)| match step {
                Step::Index(index) => Some(*index),
                _ => None,
            })
            .collect()
    }

    /// The value a range clause's `read` names at the values `bound` of its
    /// bound variables, each subscript read as [`Self::clause_linear`] reads
    /// it, as [`Self::clause_read`] reads the rest.
    pub(crate) fn clause_value(
        &mut self,
        at: Point,
        roots: &ClauseRoots,
        bound: &[ValueId],
        read: &Read,
    ) -> Result<Option<ValueId>, StateFailure> {
        self.clause_value_in(at, roots, bound, read, &mut Evaluated::new())
    }

    /// [`Self::clause_value`], within the resolution that has `evaluated`.
    pub(crate) fn clause_value_in(
        &mut self,
        at: Point,
        roots: &ClauseRoots,
        bound: &[ValueId],
        read: &Read,
        evaluated: &mut Evaluated,
    ) -> Result<Option<ValueId>, StateFailure> {
        if let Root::Bound(position) = read.root {
            return Ok(if read.steps.is_empty() {
                bound.get(position as usize).copied()
            } else {
                None
            });
        }
        let mut subscripts = Vec::new();
        for step in &read.steps {
            if let ReadStep::Index(offset) = step {
                let Some(index) = self.offset_in(at, roots, bound, offset, evaluated)? else {
                    return Ok(None);
                };
                subscripts.push(index);
            }
        }
        self.clause_read_in(at, roots, bound, read, &subscripts, evaluated)
    }

    /// What an affine sum of a range clause's reads is at the values `bound`
    /// of its bound variables, as [`Self::sum_of`] gives one. Each shared
    /// value below it is evaluated once within `evaluated`.
    pub(crate) fn clause_linear(
        &mut self,
        at: Point,
        roots: &ClauseRoots,
        bound: &[ValueId],
        linear: &Linear<Read>,
        of: SumOf,
        evaluated: &mut Evaluated,
    ) -> Result<Option<ValueId>, StateFailure> {
        let mut terms = Vec::with_capacity(linear.terms.len());
        for (read, coefficient) in &linear.terms {
            #[cfg(test)]
            tallies::add(Tally::Term);
            let Some(value) = self.clause_value_in(at, roots, bound, read, evaluated)? else {
                return Ok(None);
            };
            terms.push((value, coefficient.clone()));
        }
        self.sum_of(&terms, &linear.constant, of)
    }

    /// The value of an affine sum of reads at `point`, where the sum is of
    /// type `ty`.
    pub(crate) fn linear_value(
        &mut self,
        point: Point,
        linear: &Linear<Read>,
        ty: Option<IntegerType>,
    ) -> Result<Option<ValueId>, StateFailure> {
        self.linear_in(point, linear, SumOf::Operand(ty), &mut Evaluated::new())
    }

    /// The value of an affine sum of reads at `point`, as [`Self::sum_of`]
    /// gives one, within the resolution that has `evaluated`.
    fn linear_in(
        &mut self,
        point: Point,
        linear: &Linear<Read>,
        of: SumOf,
        evaluated: &mut Evaluated,
    ) -> Result<Option<ValueId>, StateFailure> {
        let mut terms = Vec::with_capacity(linear.terms.len());
        for (read, coefficient) in &linear.terms {
            #[cfg(test)]
            tallies::add(Tally::Term);
            let Some(value) = self.value_in(point, read, evaluated)? else {
                return Ok(None);
            };
            terms.push((value, coefficient.clone()));
        }
        self.sum_of(&terms, &linear.constant, of)
    }

    /// The value of `terms + constant` as what `of` says it is. A subscript
    /// is the integer itself, whatever the types of its terms and however the
    /// program computes it. An operand is the result of the rows of its type,
    /// each term of another type converted to it first: the program's own
    /// value where it converts and computes so. A sum with no term is the
    /// program's constant.
    pub(crate) fn sum_of(
        &mut self,
        terms: &[(ValueId, Num)],
        constant: &Num,
        of: SumOf,
    ) -> Result<Option<ValueId>, StateFailure> {
        let ty = match of {
            SumOf::Subscript if !terms.is_empty() => return self.sum(terms, constant).map(Some),
            SumOf::Subscript => Some(IntegerType::U64),
            SumOf::Operand(ty) => ty,
        };
        let Some(ty) = ty else {
            return if terms.is_empty() {
                Ok(None)
            } else {
                self.affine(terms, constant)
            };
        };
        if terms.is_empty() {
            return match constant.small() {
                Some(constant) => self.constant(ty, constant),
                None => Ok(None),
            };
        }
        let mut converted = Vec::with_capacity(terms.len());
        for (value, coefficient) in terms {
            converted.push((self.at_type(*value, ty)?, coefficient.clone()));
        }
        self.affine_at(&converted, constant, ty)
    }

    /// `value` at the type `ty`: the result of the conversion row to it where
    /// `value` is of another integer type, one that keeps every value
    /// [REL-2].
    fn at_type(&mut self, value: ValueId, ty: IntegerType) -> Result<ValueId, StateFailure> {
        let to = CheckedType::Integer(ty);
        let from = match self.values.ty(value) {
            Some(from @ CheckedType::Integer(_)) if from != to => from,
            _ => return Ok(value),
        };
        let (Some(source_type), Some(destination_type)) = (self.ir_type(from), self.ir_type(to))
        else {
            return Ok(value);
        };
        let row = IrOperation::NumericConversion {
            mode: IrConversionMode::Exact,
            source_type,
            destination_type,
            value: IrValueId(0),
        };
        let value = self.apply_row(&row, vec![value])?;
        self.values.note_type(value, to)?;
        Ok(value)
    }

    /// The value of `terms + constant` at its terms' integer type, as
    /// [`Self::affine_at`] gives one; a term that is the whole sum is that
    /// term, whatever its type.
    pub(crate) fn affine(
        &mut self,
        terms: &[(ValueId, Num)],
        constant: &Num,
    ) -> Result<Option<ValueId>, StateFailure> {
        if let [(value, coefficient)] = terms
            && *coefficient == Num::ONE
            && constant.is_zero()
        {
            return Ok(Some(*value));
        }
        match terms.first().and_then(|(value, _)| self.values.ty(*value)) {
            Some(CheckedType::Integer(ty)) => self.affine_at(terms, constant, ty),
            _ => Ok(None),
        }
    }

    /// The value of `terms + constant` through the exact `+`, `-` and `*`
    /// rows of the type `ty`, one value for one sum, as the program's own
    /// application of those rows to those operands is [OP-17]. The sum starts
    /// from a term whose coefficient is 1, else from one it adds, else from
    /// the constant, and a term of any other coefficient enters as its
    /// product. `None` for a sum the phase names no such rows or constants
    /// for.
    fn affine_at(
        &mut self,
        terms: &[(ValueId, Num)],
        constant: &Num,
        ty: IntegerType,
    ) -> Result<Option<ValueId>, StateFailure> {
        let start = terms
            .iter()
            .position(|(_, coefficient)| *coefficient == Num::ONE)
            .or_else(|| {
                terms
                    .iter()
                    .position(|(_, coefficient)| coefficient.is_positive())
            });
        let mut sum = None;
        if let Some(start) = start {
            let (value, coefficient) = &terms[start];
            let Some(value) = self.multiple(ty, *value, coefficient)? else {
                return Ok(None);
            };
            sum = Some(value);
        }
        // With no term to add, the constant is what the terms are taken from.
        let (from, constant) = match sum {
            Some(value) => (Some(value), constant.clone()),
            None => (
                match constant.small() {
                    Some(constant) => self.constant(ty, constant)?,
                    None => None,
                },
                Num::ZERO,
            ),
        };
        let Some(mut value) = from else {
            return Ok(None);
        };
        for (position, (term, coefficient)) in terms.iter().enumerate() {
            if Some(position) == start {
                continue;
            }
            let Some(term) = self.multiple(ty, *term, &coefficient.abs())? else {
                return Ok(None);
            };
            let Some(next) = self.added(ty, value, term, coefficient.is_positive())? else {
                return Ok(None);
            };
            value = next;
        }
        if constant.is_zero() {
            return Ok(Some(value));
        }
        let Some(magnitude) = constant.abs().small() else {
            return Ok(None);
        };
        let Some(magnitude) = self.constant(ty, magnitude)? else {
            return Ok(None);
        };
        self.added(ty, value, magnitude, constant.is_positive())
    }

    /// `value` taken `coefficient` times, `coefficient` being positive.
    fn multiple(
        &mut self,
        ty: IntegerType,
        value: ValueId,
        coefficient: &Num,
    ) -> Result<Option<ValueId>, StateFailure> {
        if *coefficient == Num::ONE {
            return Ok(Some(value));
        }
        let Some(coefficient) = coefficient.small() else {
            return Ok(None);
        };
        let Some(coefficient) = self.constant(ty, coefficient)? else {
            return Ok(None);
        };
        self.exact(
            ty,
            IrIntegerOperation::MultiplyExact,
            vec![value, coefficient],
        )
    }

    /// `left + right` where `adds`, else `left - right`.
    fn added(
        &mut self,
        ty: IntegerType,
        left: ValueId,
        right: ValueId,
        adds: bool,
    ) -> Result<Option<ValueId>, StateFailure> {
        let operation = if adds {
            IrIntegerOperation::AddExact
        } else {
            IrIntegerOperation::SubtractExact
        };
        self.exact(ty, operation, vec![left, right])
    }

    /// The exact row `operation` of type `ty` applied to `operands`; `None`
    /// where the phase names no such type.
    fn exact(
        &mut self,
        ty: IntegerType,
        operation: IrIntegerOperation,
        operands: Vec<ValueId>,
    ) -> Result<Option<ValueId>, StateFailure> {
        let Some(operand_type) = self.ir_type(CheckedType::Integer(ty)) else {
            return Ok(None);
        };
        let row = IrOperation::Integer {
            operation,
            operand_type,
            arguments: vec![IrValueId(0); operands.len()],
        };
        let value = self.apply_row(&row, operands)?;
        self.values.note_type(value, CheckedType::Integer(ty))?;
        Ok(Some(value))
    }

    pub(super) fn root_of(&self, key: IrRootKey) -> Option<IrRootId> {
        self.form
            .analysis
            .roots
            .iter()
            .position(|root| root.key == key)
            .and_then(IrRootId::from_index)
    }

    /// The binding of the function's parameter at `position`: the entry
    /// block gives each parameter's storage root its entry content in
    /// parameter order.
    pub(super) fn parameter_binding(&self, position: u32) -> Option<BindingId> {
        self.entry_roots()
            .filter_map(
                |root| match self.form.analysis.roots.get(root.index())?.key {
                    IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)) => Some(binding),
                    _ => None,
                },
            )
            .nth(position as usize)
    }

    /// The roots the entry block gives an entry content, in order.
    pub(super) fn entry_roots(&self) -> impl Iterator<Item = IrRootId> + '_ {
        self.form
            .blocks
            .first()
            .into_iter()
            .flat_map(|block| &block.instructions)
            .filter_map(|instruction| match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::EntryContent { root, .. }) => {
                    Some(*root)
                }
                _ => None,
            })
    }

    /// Whether the reference parameter `binding` holds at `point` the
    /// reference it held at entry.
    pub(crate) fn names_entry_path(&self, point: Point, binding: BindingId) -> bool {
        self.root_of(IrRootKey::Holder(binding))
            .is_none_or(|holder| self.content_at(holder, point) == self.entry_content(holder))
    }

    /// The content a root holds where the body is entered.
    pub(super) fn entry_content(&self, root: IrRootId) -> Option<crate::ir::IrValueId> {
        self.form.blocks.first().and_then(|block| {
            block
                .instructions
                .iter()
                .find_map(|instruction| match instruction {
                    IrInstruction::Analysis(IrAnalysisInstruction::EntryContent {
                        result,
                        root: entered,
                    }) if *entered == root => Some(*result),
                    _ => None,
                })
        })
    }
}
