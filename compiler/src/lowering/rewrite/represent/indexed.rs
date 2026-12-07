//! Indexed families in the run phase [PAR-2]: what each family of a range
//! split hands its leaves where the split stands, and its cells in the
//! chunk, addressed in the leaf's range and private storage and marked
//! there, as today's lowering addresses them.

use super::{Capture, CaptureSource, Deferred, Representation, RewriteFailure, State, U64};
use crate::ir::IrIndexedProjection;
use crate::semantic::CheckedTargetDomainObligation;
use crate::{IrAddressed, IrConstant, IrInstruction, IrOperation, IrPlace, IrPlaceId, IrStep, IrType, IrValueId};

/// One indexed family as a chunk reaches it [PAR-2]: an element of its run,
/// then its fields, is a cell of the range the capture at `range` gives,
/// which the flag at `private` says is private, as today's lowering
/// addresses it.
#[derive(Clone, Debug)]
pub(crate) struct ChunkFamily {
    pub(crate) run: IrPlaceId,
    pub(crate) fields: Vec<u32>,
    pub(crate) range: usize,
    pub(crate) private: usize,
    pub(crate) projection: IrIndexedProjection,
    pub(crate) private_type: IrType,
    /// The constant a mark family writes.
    pub(crate) mark: Option<IrConstant>,
}

/// Where the captures of one indexed family stand in a split's captures:
/// its range, its private flag, and its run's length, which families of one
/// run share.
#[derive(Clone, Copy, Debug)]
pub(crate) struct FamilyCaptures {
    pub(crate) range: usize,
    pub(crate) private: usize,
    pub(crate) count: usize,
}

/// One indexed family a chunk reaches [PAR-2]: its run, the fields from an
/// element to a cell, and the parameters that give the leaf's range of the
/// run and say whether the range is a private one.
pub(super) struct Family {
    pub(super) run: IrPlace,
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
    /// element of the family's run, then the family's fields [PAR-2].
    fn family_cell(&self, place: &IrPlace) -> Option<(usize, IrValueId, CheckedTargetDomainObligation)> {
        self.families.iter().enumerate().rev().find_map(|(index, family)| {
            if place.base != family.run.base {
                return None;
            }
            let rest = place.steps.strip_prefix(family.run.steps.as_slice())?;
            let [
                IrStep::Index {
                    offset,
                    target_domain: Some(domain),
                },
                fields @ ..,
            ] = rest
            else {
                return None;
            };
            (fields.len() == family.fields.len()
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
    ) -> Result<(Vec<(Vec<IrInstruction>, IrValueId)>, Vec<FamilyCaptures>), RewriteFailure> {
        let mut built = Vec::new();
        let mut families = Vec::new();
        let mut counts: Vec<(IrPlace, usize)> = Vec::new();
        for run in runs {
            let place = self.place(*run)?.clone();
            let push = |captures: &mut Vec<Capture>,
                        built: &mut Vec<(Vec<IrInstruction>, IrValueId)>,
                        defined: (Vec<IrInstruction>, IrValueId),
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
