//! Indexed families in the run phase [PAR-2]: what each family of a range
//! split hands its leaves where the split stands, and its cells in the
//! chunk, addressed in the leaf's range and private storage and marked
//! there, as today's lowering addresses them.

use super::{Capture, CaptureSource, Deferred, Representation, RewriteFailure, State, U64};
use crate::ir::IrIndexedProjection;
use crate::semantic::{CheckedPlaceRoot, CheckedResolvedPlace, CheckedResolvedStep, CheckedTargetDomainObligation};
use crate::{
    IrAddressed, IrConstant, IrInstruction, IrOperation, IrPlace, IrPlaceId, IrRootKey, IrStep, IrType, IrValueId,
};

/// One indexed family as a chunk reaches it [PAR-2]: an element of the run
/// that resolves to `resolved` [OWN-7], then its fields, is a cell of the
/// range the capture at `range` gives, which the flag at `private` says is
/// private, as today's lowering addresses it.
#[derive(Clone, Debug)]
pub(crate) struct ChunkFamily {
    pub(crate) resolved: CheckedResolvedPlace,
    pub(crate) fields: Vec<u32>,
    pub(crate) range: usize,
    pub(crate) private: usize,
    pub(crate) projection: IrIndexedProjection,
    pub(crate) private_type: IrType,
    /// The constant a mark family writes.
    pub(crate) mark: Option<IrConstant>,
}

/// The instructions that define a capture an indexed family gives, where
/// its split stands, and the value they define.
pub(crate) type Built = (Vec<IrInstruction>, IrValueId);

/// Where the captures of one indexed family stand in a split's captures:
/// its range, its private flag, and its run's length, which families of one
/// run share.
#[derive(Clone, Copy, Debug)]
pub(crate) struct FamilyCaptures {
    pub(crate) range: usize,
    pub(crate) private: usize,
    pub(crate) count: usize,
}

/// One indexed family a chunk reaches [PAR-2]: the storage its run resolves
/// to, the fields from an element to a cell, and the parameters that give
/// the leaf's range of the run and say whether the range is a private one.
pub(super) struct Family {
    pub(super) resolved: CheckedResolvedPlace,
    pub(super) fields: Vec<u32>,
    pub(super) slice: IrValueId,
    pub(super) private: IrValueId,
    pub(super) projection: IrIndexedProjection,
    pub(super) private_type: IrType,
    pub(super) mark: Option<IrConstant>,
}

impl Representation<'_, '_> {
    /// The indexed family a cell of which `place` names in a chunk, and the
    /// cell's element offset and the target domain the element owes: an
    /// element of a run that resolves to the family's [OWN-7], then the
    /// family's fields, the last such family first, as today's lowering
    /// finds it [PAR-2].
    fn family_cell(&self, place: &IrPlace) -> Option<(usize, IrValueId, CheckedTargetDomainObligation)> {
        let places = self.places.as_ref()?;
        let (binding, steps) = match self.function.analysis.roots.get(place.base.index())?.key {
            IrRootKey::Holder(binding) => (binding, place.steps.strip_prefix(&[IrStep::Referent])?),
            IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)) => (binding, place.steps.as_slice()),
            IrRootKey::Storage(CheckedPlaceRoot::Constant(_)) => return None,
        };
        let at = steps.iter().position(|step| matches!(step, IrStep::Index { .. }))?;
        let run = steps[..at]
            .iter()
            .map(|step| match step {
                IrStep::Field(field) => Some(CheckedResolvedStep::Field(*field)),
                IrStep::Deref => Some(CheckedResolvedStep::Deref),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        let resolved = places.resolve(CheckedPlaceRoot::Binding(binding), &run);
        let [resolved] = resolved.as_slice() else {
            return None;
        };
        let [
            IrStep::Index {
                offset,
                target_domain: Some(domain),
            },
            fields @ ..,
        ] = &steps[at..]
        else {
            return None;
        };
        self.families.iter().enumerate().rev().find_map(|(index, family)| {
            (family.resolved.path.len() == resolved.path.len()
                && family.resolved.contains(resolved)
                && fields.len() == family.fields.len()
                && fields
                    .iter()
                    .zip(&family.fields)
                    .all(|(step, field)| *step == IrStep::Field(*field)))
            .then_some((index, *offset, *domain))
        })
    }

    /// The address of the indexed family's cell `place` names in a chunk,
    /// in the leaf's range and its private storage, as today's lowering
    /// addresses it, its offset put back first; or none for another place.
    pub(super) fn indexed_access(
        &mut self,
        out: &mut Vec<IrInstruction>,
        place: &IrPlace,
        deferred: &mut Deferred,
    ) -> Result<Option<(IrValueId, IrAddressed)>, RewriteFailure> {
        let Some((index, offset, domain)) = self.family_cell(place) else {
            return Ok(None);
        };
        let family = &self.families[index];
        let referent = IrAddressed::of(family.projection.value_type).ok_or(RewriteFailure::malformed())?;
        let operation = IrOperation::IndexedAddress {
            slice: family.slice,
            offset,
            private: family.private,
            projection: family.projection.clone(),
            private_type: family.private_type,
            target_domain: domain.into(),
        };
        Self::put_offset(out, deferred, offset);
        let address = self.define(out, IrType::Address(referent), operation)?;
        Ok(Some((address, referent)))
    }

    /// The private flag and the constant of the mark family a cell of which
    /// `place` names in a chunk.
    pub(super) fn family_mark(&self, place: &IrPlace) -> Option<(IrValueId, IrConstant)> {
        let (index, ..) = self.family_cell(place)?;
        let family = &self.families[index];
        Some((family.private, family.mark?))
    }

    /// The captures each indexed family of a split adds after the bindings'
    /// [PAR-2]: its run's range, a flag that the range is not a private one,
    /// and, once for each run, the run's length; each defined where the split
    /// stands, the run's address projected anew for each, as today's lowering
    /// defines them.
    pub(super) fn indexed_captures(
        &mut self,
        runs: &[IrPlaceId],
        state: &State,
        captures: &mut Vec<Capture>,
    ) -> Result<(Vec<Built>, Vec<FamilyCaptures>), RewriteFailure> {
        let mut built = Vec::new();
        let mut families = Vec::new();
        let mut counts: Vec<(IrPlace, usize)> = Vec::new();
        for run in runs {
            let place = self.place(*run)?.clone();
            let push = |captures: &mut Vec<Capture>,
                        built: &mut Vec<Built>,
                        defined: Built,
                        ty: IrType| {
                built.push(defined);
                captures.push(Capture {
                    root: place.base,
                    source: CaptureSource::Built(built.len() - 1),
                    ty,
                    readonly: false,
                });
                captures.len() - 1
            };
            let mut out = Vec::new();
            let (range, ty) = self.run_range(&mut out, &place, state)?;
            let range_at = push(captures, &mut built, (out, range), ty);
            let mut out = Vec::new();
            let flag = self.define(&mut out, IrType::Bool, IrOperation::Constant(IrConstant::Bool(false)))?;
            let private_at = push(captures, &mut built, (out, flag), IrType::Bool);
            let count_at = match counts.iter().find(|(seen, _)| seen.base == place.base && seen.steps == place.steps) {
                Some((_, at)) => *at,
                None => {
                    let mut out = Vec::new();
                    let (slice, _) = self.run_range(&mut out, &place, state)?;
                    let count = self.define(&mut out, U64, IrOperation::SliceMeasure { slice })?;
                    let at = push(captures, &mut built, (out, count), U64);
                    counts.push((place.clone(), at));
                    at
                }
            };
            families.push(FamilyCaptures {
                range: range_at,
                private: private_at,
                count: count_at,
            });
        }
        Ok((built, families))
    }

    /// The range of the whole run at `place`, from its address, and its
    /// type.
    fn run_range(
        &mut self,
        out: &mut Vec<IrInstruction>,
        place: &IrPlace,
        state: &State,
    ) -> Result<(IrValueId, IrType), RewriteFailure> {
        let (address, referent) = self.place_access(out, place, state, true)?;
        let (element, operation) = match referent {
            IrAddressed::Buffer { element } => (element, IrOperation::SliceFromBuffer { buffer: address }),
            IrAddressed::Array { element, .. } | IrAddressed::Window { element, .. } => {
                (element, IrOperation::SliceFromRun { run: address })
            }
            _ => return Err(RewriteFailure::Unsupported("an indexed family's run")),
        };
        let ty = IrType::Range { element };
        Ok((self.define(out, ty, operation)?, ty))
    }
}
