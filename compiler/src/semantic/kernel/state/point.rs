//! Values at a point: what a place, a root's path, or a relation's read holds
//! there.

use super::super::relation::{Read, Root, Step as ReadStep, Version};
use super::table::Subscripts;
use super::values::{Step, ValueId};
use super::{Point, State, StateFailure};
use crate::ir::{IrAnalysisInstruction, IrInstruction, IrPlaceId, IrRootId, IrRootKey};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::model::BindingId;

impl State<'_> {
    /// The value at a place at `point`, where it names one place; a place
    /// through a reference that names several, or none known, has none.
    pub(crate) fn place_value(&mut self, point: Point, place: IrPlaceId) -> Result<Option<ValueId>, StateFailure> {
        let Some(targets) = self.resolve_place(place, point)? else {
            return Ok(None);
        };
        let [(root, raw)] = targets.as_slice() else {
            return Ok(None);
        };
        let root = *root;
        let start = self.root_named(root)?;
        let Some(path) = self.convert(start, raw, Subscripts::Classes, None)? else {
            return Ok(None);
        };
        self.value_at(point, root, &path)
    }

    /// The roots a place may name at `point`, through the references it
    /// reads there; `None` where they are not known.
    pub(crate) fn place_roots(&mut self, point: Point, place: IrPlaceId) -> Result<Option<Vec<IrRootId>>, StateFailure> {
        Ok(self
            .resolve_place(place, point)?
            .map(|targets| targets.into_iter().map(|(root, _)| root).collect()))
    }

    /// The value `root` holds at `path` at `point`, where it holds one.
    pub(crate) fn value_at(&mut self, point: Point, root: IrRootId, path: &[Step]) -> Result<Option<ValueId>, StateFailure> {
        match self.content_at(root, point) {
            Some(content) => Ok(Some(self.leaf(content, path.to_vec())?)),
            None => Ok(None),
        }
    }

    /// The value a relation's read [REL-1] names at `point`: a parameter's or
    /// a local binding's path, at entry or at the point. Every other root
    /// names no storage of the state, and a pages, tag or whole-selection
    /// step names no value here. A read keys a `Box`'s `inner` as field 0;
    /// the read's steps are walked down what the root names, and field 0 of
    /// a `Box` selects its content, as the table keys it.
    pub(crate) fn value_of(&mut self, point: Point, read: &Read) -> Result<Option<ValueId>, StateFailure> {
        let binding = match &read.root {
            Root::Parameter(position) => self.parameter_binding(*position),
            Root::Local(binding) => Some(*binding),
            _ => None,
        };
        let Some(binding) = binding else {
            return Ok(None);
        };
        let holder = self.root_of(IrRootKey::Holder(binding));
        let storage = self.root_of(IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)));
        let mut steps = read.steps.as_slice();
        let entry = read.version == Version::Entry;
        let (root, mut path) = match (holder, steps.first()) {
            (Some(holder), Some(ReadStep::Referent)) if !entry => {
                steps = &steps[1..];
                let Some(content) = self.content_at(holder, point) else {
                    return Ok(None);
                };
                let Some(targets) = self.holder_targets(content, &mut Vec::new())? else {
                    return Ok(None);
                };
                let [(root, raw)] = targets.as_slice() else {
                    return Ok(None);
                };
                let root = *root;
                let start = self.root_named(root)?;
                let Some(path) = self.convert(start, raw, Subscripts::Classes, None)? else {
                    return Ok(None);
                };
                (root, path)
            }
            _ => {
                if matches!(steps.first(), Some(ReadStep::Referent)) {
                    steps = &steps[1..];
                }
                let Some(storage) = storage else {
                    return Ok(None);
                };
                (storage, Vec::new())
            }
        };
        let Some(named) = self.root_named(root)? else {
            return Ok(None);
        };
        let mut at = self.types.walk(named, &path, |key| self.values.ty(key))?;
        for step in steps {
            let step = match step {
                ReadStep::Field(0) if at.ty().is_some_and(|ty| self.types.is_box(ty)) => Step::Deref,
                ReadStep::Field(field) => Step::Field(*field),
                ReadStep::Payload { variant, field } => Step::Payload {
                    variant: *variant,
                    field: *field,
                },
                ReadStep::Measure(measure) => Step::Measure(*measure),
                ReadStep::Index(offset) => {
                    let [(key, 1)] = offset.terms.as_slice() else {
                        return Ok(None);
                    };
                    if offset.constant != 0 {
                        return Ok(None);
                    }
                    let Some(index) = self.value_of(point, key)? else {
                        return Ok(None);
                    };
                    if self.types.is_map(at) {
                        Step::Key(index)
                    } else {
                        Step::Index(index)
                    }
                }
                ReadStep::Referent | ReadStep::Pages | ReadStep::Tag | ReadStep::WholeSelection => {
                    return Ok(None);
                }
            };
            at = self.types.step(at, &step, |key| self.values.ty(key))?;
            path.push(step);
        }
        if entry {
            let Some(content) = self.entry_content(root) else {
                return Ok(None);
            };
            return Ok(Some(self.leaf(content, path)?));
        }
        self.value_at(point, root, &path)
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
            .filter_map(|root| match self.form.analysis.roots.get(root.index())?.key {
                IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)) => Some(binding),
                _ => None,
            })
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
                IrInstruction::Analysis(IrAnalysisInstruction::EntryContent { root, .. }) => Some(*root),
                _ => None,
            })
    }

    /// The content a root holds where the body is entered.
    pub(super) fn entry_content(&self, root: IrRootId) -> Option<crate::ir::IrValueId> {
        self.form.blocks.first().and_then(|block| {
            block.instructions.iter().find_map(|instruction| match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::EntryContent { result, root: entered })
                    if *entered == root =>
                {
                    Some(*result)
                }
                _ => None,
            })
        })
    }
}
