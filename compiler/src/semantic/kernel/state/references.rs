//! A run reference's own measure [REF-4, MSR-1]: the `len` of a range, a
//! page, a segment or an entries view is fixed where the reference is formed
//! or passed in, so it is a value of the reference and no place. A write of
//! the run's storage never reaches it; only a rebinding of the holder gives
//! the holder a new reference, and with it a new length.
//!
//! A page's or a segment's `len` is the length that extent had at the
//! formation, read there.
//!
//! Whether a reference names a run is read from where the reference was
//! formed, not from the places it names at a point, so it is known of a cursor
//! a loop rebinds through itself before the loop's places are.

use std::collections::{HashMap, HashSet};

use super::super::number::Num;
use super::graph::Def;
use super::types::{Named, Types};
use super::values::{Node, Step, ValueId};
use super::{Point, State, StateFailure};
use crate::ir::{IrAnalysisInstruction, IrInstruction, IrPlaceId, IrRootKey, IrStep, IrValueId};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::model::{CheckedMeasure, CheckedType, IntegerType};

impl State<'_> {
    /// The measure `measure` of the run the reference `reference` names, a
    /// value of the reference; `None` where `reference` is no run reference
    /// or the measure is not the run's `len`, which the place it names gives.
    pub(crate) fn reference_measure(
        &mut self,
        reference: IrValueId,
        measure: CheckedMeasure,
    ) -> Result<Option<ValueId>, StateFailure> {
        if measure != CheckedMeasure::Length {
            return Ok(None);
        }
        if !matches!(self.reference_named(reference, &mut HashMap::new())?, Some(Named::Run(_))) {
            return Ok(None);
        }
        let class = self.reference_class(reference)?;
        self.measure_of_reference(class, measure, &mut HashMap::new()).map(Some)
    }

    /// The `len` of a page or a segment the formation `formed` selects: the
    /// length that extent had where the reference was formed [REF-4]. `None`
    /// where `formed` is no formation, selects otherwise, or its place is not
    /// known.
    fn extent_length(&mut self, formed: IrValueId) -> Result<Option<ValueId>, StateFailure> {
        let form = self.form;
        let Some(Def::Instruction { block, index }) = self.graph.defs.get(formed.index()).copied().flatten() else {
            return Ok(None);
        };
        let IrInstruction::Analysis(IrAnalysisInstruction::Borrow { place, .. }) = &form.blocks[block].instructions[index]
        else {
            return Ok(None);
        };
        let place = *place;
        let point = Point::at(block, index)?;
        let Some(naming) = self.place_naming(place, point, usize::MAX)? else {
            return Ok(None);
        };
        self.extent(naming, point)
    }

    /// The one constant length of the ranges the value `reference` may name
    /// after a join, each formed at constant ends [REF-4]; `None` where the
    /// value comes from no join, a range has another length or another end,
    /// or a reference is formed otherwise.
    pub(crate) fn joined_range_length(&mut self, reference: IrValueId) -> Result<Option<Num>, StateFailure> {
        let form = self.form;
        let joined = self.reference_class(reference)?;
        eprintln!("DBG joined {:?}", self.values.node(joined));
        let Node::Select { arms, .. } = self.values.node(joined) else {
            return Ok(None);
        };
        let (mut open, mut seen) = (arms.clone(), HashSet::new());
        let mut length = None;
        while let Some(class) = open.pop() {
            if !seen.insert(class) {
                continue;
            }
            eprintln!("DBG class {:?}", self.values.node(class));
            let copied = match self.values.node(class) {
                Node::Select { arms, .. } => {
                    open.extend(arms);
                    continue;
                }
                Node::Opaque(copied) => *copied,
                _ => return Ok(None),
            };
            let Some(Def::Instruction { block, index }) = self.graph.defs.get(copied.index()).copied().flatten() else {
                return Ok(None);
            };
            let IrInstruction::Analysis(IrAnalysisInstruction::Borrow { place, .. }) = &form.blocks[block].instructions[index]
            else {
                let named = self.reference_class(copied)?;
                if named == class {
                    return Ok(None);
                }
                open.push(named);
                continue;
            };
            let Some(IrStep::Range { start, end }) = form.analysis.places[place.index()].steps.last() else {
                return Ok(None);
            };
            let (start, end) = (self.class(*start)?, self.class(*end)?);
            let (Some(start), Some(end)) = (self.integer(start), self.integer(end)) else {
                return Ok(None);
            };
            let found = end.minus(&start);
            if length.as_ref().is_some_and(|length| *length != found) {
                return Ok(None);
            }
            length = Some(found);
        }
        Ok(length)
    }

    /// [`Self::reference_measure`] of the reference a place's first `keep`
    /// steps name, where those steps are the referent of a reference
    /// variable, read at `point`.
    pub(crate) fn referent_measure(
        &mut self,
        point: Point,
        place: IrPlaceId,
        keep: usize,
        measure: CheckedMeasure,
    ) -> Result<Option<ValueId>, StateFailure> {
        let form = self.form;
        let Some(ir_place) = form.analysis.places.get(place.index()) else {
            return Ok(None);
        };
        let holder = matches!(
            form.analysis.roots.get(ir_place.base.index()).map(|root| root.key),
            Some(IrRootKey::Holder(_))
        );
        if !holder || keep != 1 || ir_place.steps.first() != Some(&IrStep::Referent) {
            return Ok(None);
        }
        let Some(content) = self.content_at(ir_place.base, point) else {
            return Ok(None);
        };
        self.reference_measure(content, measure)
    }

    /// The value a read of a place gives where the place is a run reference's
    /// own measure, `r^.len`.
    pub(super) fn referent_measure_read(&mut self, point: Point, place: IrPlaceId) -> Result<Option<ValueId>, StateFailure> {
        let Some(ir_place) = self.form.analysis.places.get(place.index()) else {
            return Ok(None);
        };
        let [IrStep::Referent, IrStep::Measure(measure)] = ir_place.steps.as_slice() else {
            return Ok(None);
        };
        let measure = *measure;
        self.referent_measure(point, place, 1, measure)
    }

    /// The one value class a reference has, whichever value carries it: a
    /// read of a reference variable is the variable's content there.
    fn reference_class(&mut self, value: IrValueId) -> Result<ValueId, StateFailure> {
        if let Some(content) = self.read_holder(value)? {
            return self.reference_class(content);
        }
        if let Some(source) = self.rebound_from(value) {
            return self.reference_class(source);
        }
        self.class(value)
    }

    /// The reference a rebinding gave its holder, where `value` is the
    /// content the rebinding left: `let q = r;` gives `q` the reference `r`
    /// holds.
    fn rebound_from(&self, value: IrValueId) -> Option<IrValueId> {
        let Some(Def::Instruction { block, index }) = self.graph.defs.get(value.index()).copied().flatten() else {
            return None;
        };
        match &self.form.blocks[block].instructions[index] {
            IrInstruction::Analysis(IrAnalysisInstruction::Rebind {
                value: source,
                new_content,
                ..
            }) if *new_content == value => Some(*source),
            _ => None,
        }
    }

    /// The content a read of a whole reference variable reads, where
    /// `value` is one.
    fn read_holder(&self, value: IrValueId) -> Result<Option<IrValueId>, StateFailure> {
        let form = self.form;
        let Some(Def::Instruction { block, index }) = self.graph.defs.get(value.index()).copied().flatten() else {
            return Ok(None);
        };
        let IrInstruction::Analysis(IrAnalysisInstruction::Read { place, .. }) = &form.blocks[block].instructions[index]
        else {
            return Ok(None);
        };
        let ir_place = &form.analysis.places[place.index()];
        let holder = matches!(form.analysis.roots[ir_place.base.index()].key, IrRootKey::Holder(_));
        if !holder || !ir_place.steps.is_empty() {
            return Ok(None);
        }
        Ok(self.content_at(ir_place.base, Point::at(block, index)?))
    }

    /// The measure of the reference whose class is `class`: a parameter's
    /// incoming reference has the one its storage held at entry, as an
    /// entry-version read of it gives; a selected or conditional reference
    /// the one of the reference selected; a copy of a reference variable the
    /// one of the reference it copied; a page or segment formation its
    /// extent's length there; one iteration's reference at a loop
    /// header one iteration's measure; and any other reference a value below
    /// it. `found` holds the measures one lookup found so far, so a reference
    /// several joins select is resolved once.
    fn measure_of_reference(
        &mut self,
        class: ValueId,
        measure: CheckedMeasure,
        found: &mut HashMap<ValueId, ValueId>,
    ) -> Result<ValueId, StateFailure> {
        if let Some(value) = found.get(&class) {
            return Ok(*value);
        }
        let value = self.measure_of_reference_in(class, measure, found)?;
        found.insert(class, value);
        Ok(value)
    }

    fn measure_of_reference_in(
        &mut self,
        class: ValueId,
        measure: CheckedMeasure,
        found: &mut HashMap<ValueId, ValueId>,
    ) -> Result<ValueId, StateFailure> {
        self.parts += 1;
        let step = Step::Measure(measure);
        let value = match self.values.node(class).clone() {
            Node::Entry { root, path } if path.is_empty() => {
                let storage = match self.form.analysis.roots.get(root.index()).map(|root| root.key) {
                    Some(IrRootKey::Holder(binding)) => {
                        self.root_of(IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)))
                    }
                    _ => None,
                };
                match storage {
                    Some(storage) => match self.entry_value(storage, &[step])? {
                        Some(value) => return Ok(value),
                        None => self.values.intern(Node::Sub {
                            value: class,
                            path: vec![step],
                        }),
                    },
                    None => self.values.intern(Node::Sub {
                        value: class,
                        path: vec![step],
                    }),
                }
            }
            Node::Select { join, arms } => {
                let mut measures = Vec::with_capacity(arms.len());
                for arm in arms {
                    measures.push(self.measure_of_reference(arm, measure, found)?);
                }
                return self.select(join.index(), measures);
            }
            Node::Cond {
                conditions,
                then,
                otherwise,
            } => {
                let then = self.measure_of_reference(then, measure, found)?;
                let otherwise = self.measure_of_reference(otherwise, measure, found)?;
                return Ok(self.cond(conditions, then, otherwise));
            }
            Node::Header { content, mut path } => {
                path.push(step);
                self.values.intern(Node::Header { content, path })
            }
            Node::Opaque(copied) => {
                if let Some(length) = self.extent_length(copied)? {
                    return Ok(length);
                }
                let named = self.reference_class(copied)?;
                if named != class {
                    return self.measure_of_reference(named, measure, found);
                }
                self.values.intern(Node::Sub {
                    value: class,
                    path: vec![step],
                })
            }
            _ => self.values.intern(Node::Sub {
                value: class,
                path: vec![step],
            }),
        };
        self.values
            .note_named(value, Named::Value(CheckedType::Integer(IntegerType::U64)))?;
        Ok(value)
    }

    /// What the reference `value` names, from where it was formed: a
    /// parameter's storage, the place a formation names, and through a
    /// rebinding, a read of a reference variable or a join the reference
    /// any entering arm gives. `found` holds what one lookup found so far, a
    /// value under way naming nothing.
    pub(super) fn reference_named(&mut self, value: IrValueId, found: &mut HashMap<IrValueId, Option<Named>>) -> Result<Option<Named>, StateFailure> {
        if let Some(named) = found.get(&value) {
            return Ok(*named);
        }
        found.insert(value, None);
        let named = self.reference_named_of(value, found)?;
        found.insert(value, named);
        Ok(named)
    }

    fn reference_named_of(&mut self, value: IrValueId, found: &mut HashMap<IrValueId, Option<Named>>) -> Result<Option<Named>, StateFailure> {
        let form = self.form;
        match self.graph.defs.get(value.index()).copied().flatten() {
            Some(Def::Instruction { block, index }) => {
                let point = Point::at(block, index)?;
                let IrInstruction::Analysis(instruction) = &form.blocks[block].instructions[index] else {
                    return Ok(None);
                };
                match instruction {
                    IrAnalysisInstruction::EntryContent { root, .. } => match form.analysis.roots[root.index()].key {
                        IrRootKey::Holder(binding) => {
                            match self.root_of(IrRootKey::Storage(CheckedPlaceRoot::Binding(binding))) {
                                Some(storage) => self.root_named(storage),
                                None => Ok(None),
                            }
                        }
                        IrRootKey::Storage(_) => Ok(None),
                    },
                    IrAnalysisInstruction::Rebind { value, .. } => self.reference_named(*value, found),
                    IrAnalysisInstruction::Borrow { place, .. } => self.formed_named(*place, point, found),
                    IrAnalysisInstruction::Read { .. } => match self.read_holder(value)? {
                        Some(content) => self.reference_named(content, found),
                        None => Ok(None),
                    },
                    _ => Ok(None),
                }
            }
            Some(Def::Parameter { block, slot }) => {
                for edge in self.graph.arms(block) {
                    let Some(argument) = edge.arguments.get(slot).copied() else {
                        continue;
                    };
                    if let Some(named) = self.reference_named(argument, found)? {
                        return Ok(Some(named));
                    }
                }
                Ok(None)
            }
            None => Ok(None),
        }
    }

    /// What the place a formation at `point` borrows names.
    fn formed_named(&mut self, place: IrPlaceId, point: Point, found: &mut HashMap<IrValueId, Option<Named>>) -> Result<Option<Named>, StateFailure> {
        let form = self.form;
        let ir_place = &form.analysis.places[place.index()];
        let (start, steps) = match form.analysis.roots[ir_place.base.index()].key {
            IrRootKey::Storage(_) => (self.root_named(ir_place.base)?, ir_place.steps.as_slice()),
            IrRootKey::Holder(_) => {
                if ir_place.steps.first() != Some(&IrStep::Referent) {
                    return Ok(None);
                }
                let Some(content) = self.content_at(ir_place.base, point) else {
                    return Ok(None);
                };
                (self.reference_named(content, found)?, &ir_place.steps[1..])
            }
        };
        let Some(mut at) = start else {
            return Ok(None);
        };
        let unknown = self.values.intern(Node::Unspecified);
        for step in steps {
            let step = match *step {
                IrStep::Referent => return Ok(None),
                IrStep::Field(field) => Step::Field(field),
                IrStep::Payload { variant, field } => Step::Payload { variant, field },
                IrStep::Deref => Step::Deref,
                IrStep::Index { offset, .. } => {
                    if self.types.is_map(at) {
                        Types::map_step(unknown, self.value_type(offset).map(Named::Value))
                    } else {
                        Step::Index(unknown)
                    }
                }
                IrStep::Page(_) => Step::Page(unknown),
                IrStep::Range { .. } => Step::Range {
                    start: unknown,
                    end: unknown,
                },
                IrStep::All => Step::All,
                IrStep::Measure(measure) => Step::Measure(measure),
            };
            at = self.types.step(at, &step, |_| None)?;
        }
        Ok(Some(at))
    }

    /// The length at `point` of the key set the subscript `keys` of a map
    /// selects by, as a read of `ks^.len` there gives it: that of the storage
    /// the subscript names, where that is known, and otherwise the length
    /// below the subscript's value.
    pub(crate) fn key_set_length(&mut self, point: Point, keys: IrValueId) -> Result<Option<ValueId>, StateFailure> {
        let length = Step::Measure(CheckedMeasure::Length);
        if let Some(naming) = self.naming_of(keys)?
            && let Some(held) = self.held(naming, point, &[length])?
        {
            return Ok(Some(held));
        }
        let value = self.class(keys)?;
        self.sub(value, vec![length]).map(Some)
    }

    /// The measure `value` reads at a path, with the measure of the same value
    /// that is at least it in every state [TYPE-12], read at the same version
    /// and path: the capacity beside a window's length or head, the length
    /// beside a page count. `None` where `value` is no read of such a measure.
    pub(crate) fn bound_beside(&mut self, value: ValueId) -> Result<Option<(CheckedMeasure, ValueId)>, StateFailure> {
        let node = self.values.node(value).clone();
        let path = match &node {
            Node::Leaf { path, .. }
            | Node::Header { path, .. }
            | Node::Fresh { path, .. }
            | Node::Entry { path, .. }
            | Node::Sub { path, .. } => path.clone(),
            _ => return Ok(None),
        };
        let Some((Step::Measure(measure), prefix)) = path.split_last() else {
            return Ok(None);
        };
        let named = match &node {
            Node::Leaf { content, .. } | Node::Header { content, .. } | Node::Fresh { content, .. } => {
                match self.graph.content_roots.get(content).copied() {
                    Some(root) => match self.root_named(root)? {
                        Some(named) => Some(self.types.walk(named, prefix, |value| self.values.named(value))?),
                        None => None,
                    },
                    None => None,
                }
            }
            Node::Entry { root, .. } => match self.root_named(*root)? {
                Some(named) => Some(self.types.walk(named, prefix, |value| self.values.named(value))?),
                None => None,
            },
            Node::Sub { value, .. } => match self.values.named(*value) {
                Some(named) => Some(self.types.walk(named, prefix, |value| self.values.named(value))?),
                None => None,
            },
            _ => None,
        };
        let Some(Named::Value(ty @ CheckedType::Window { .. })) = named else {
            return Ok(None);
        };
        let Some(measured) = ty.measured() else {
            return Ok(None);
        };
        let Some(greater) = measure.bounded_by(measured) else {
            return Ok(None);
        };
        let mut beside = prefix.to_vec();
        beside.push(Step::Measure(greater));
        let read = match node {
            Node::Leaf { content, .. } | Node::Header { content, .. } | Node::Fresh { content, .. } => {
                Some(self.leaf(content, beside)?)
            }
            Node::Entry { root, .. } => self.entry_value(root, &beside)?,
            Node::Sub { value, .. } => Some(self.sub(value, beside)?),
            _ => None,
        };
        Ok(read.map(|read| (*measure, read)))
    }
}
