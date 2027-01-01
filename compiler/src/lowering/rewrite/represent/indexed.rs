//! Indexed families in the run phase [PAR-2]: what each family of a range
//! split hands its leaves where the split stands, and its cells in the
//! chunk, addressed in the leaf's range and private storage and marked
//! there.

use std::borrow::Cow;
use std::collections::HashMap;

use super::{
    Capture, CaptureSource, ChunkSignature, Deferred, Output, Representation, RewriteFailure,
    State, Storage, U64,
};
use crate::ir::{IrIndexedProjection, IrIndexedRootReference, IrKept, IrRunLength};
use crate::lowering::rewrite::expand::OutlinedFamily;
use crate::semantic::{
    CheckedPlaceRoot, CheckedPlaceStep, CheckedResolvedPlace, CheckedResolvedStep,
    CheckedTargetDomainObligation, IndexedCall, KeptPath,
};
use crate::{
    IrAddressed, IrConstant, IrInstruction, IrNominalKind, IrOperation, IrPlace, IrPlaceId,
    IrPlaceStep, IrRootKey, IrStep, IrType, IrValueId, NodePath,
};

/// One indexed family as a chunk reaches it [PAR-2]: an element of the run
/// that resolves to `resolved` [OWN-7], then its fields, is a cell of the
/// range the capture at `range` gives, which the flag at `private` says is
/// private.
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
    /// The block the family's run lies in, where calls update the families
    /// of the run's owner, which each leaf is given a copy of.
    pub(crate) block: Option<ChunkBlock>,
    /// The calls that update the family, with what each argument passes.
    pub(crate) calls: Vec<IndexedCall>,
}

/// A block a chunk's leaves are each given a copy of [PAR-2]: the capture
/// that gives the copies, what the block holds, the storage it resolves to,
/// and the steps from it to a family's run.
#[derive(Clone, Debug)]
pub(crate) struct ChunkBlock {
    pub(crate) capture: usize,
    pub(crate) referent: IrAddressed,
    pub(crate) resolved: CheckedResolvedPlace,
    pub(crate) steps: Vec<IrStep>,
}

/// The instructions that define a capture an indexed family gives, where
/// its split stands, and the value they define.
pub(crate) type Built = (Vec<IrInstruction>, IrValueId);

/// Where the captures of one indexed family stand in a split's captures:
/// its range, its private flag, and, where the split reduces it, its run's
/// length, which families of one run share.
#[derive(Clone, Copy, Debug)]
pub(crate) struct FamilyCaptures {
    pub(crate) range: usize,
    pub(crate) private: usize,
    pub(crate) count: Option<usize>,
    /// What the block that owns the run holds, where `range` gives the
    /// leaves' copies of it.
    pub(crate) block: Option<IrAddressed>,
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

/// The leaf's copy of a block in a chunk [PAR-2]: the capture that gives
/// it and its value, the storage the block resolves to, the copy's address
/// and what it holds.
pub(super) struct Block {
    capture: usize,
    copies: IrValueId,
    resolved: CheckedResolvedPlace,
    address: IrValueId,
    referent: IrAddressed,
}

/// Where a chunk reaches the storage below a place: the leaf's copy of the
/// block it lies in, what the copy holds, and the steps below the block.
type BlockBase<'p> = (IrValueId, IrAddressed, Cow<'p, [IrStep]>);

/// An argument of a call that updates a family a leaf's block owns
/// [PAR-2]: the call, the argument, the block, the storage the argument
/// passes, and the path from the callee's parameter to its family.
#[derive(Clone)]
pub(super) struct BlockCall {
    call: NodePath,
    argument: usize,
    block: usize,
    actual: CheckedResolvedPlace,
    callee: Vec<CheckedPlaceStep>,
    /// What the callee's row names below the argument.
    kept: Vec<KeptPath>,
}

impl Representation<'_, '_> {
    /// The indexed family a cell of which `place` names in a chunk, and the
    /// cell's element offset and the target domain the element owes: an
    /// element of a run that resolves to the family's [OWN-7], then the
    /// family's fields, the last such family first [PAR-2].
    fn family_cell(
        &self,
        place: &IrPlace,
    ) -> Option<(usize, IrValueId, CheckedTargetDomainObligation)> {
        let places = self.places.as_ref()?;
        let (binding, steps) = match self.function.analysis.roots.get(place.base.index())?.key {
            IrRootKey::Holder(binding) => (binding, place.steps.strip_prefix(&[IrStep::Referent])?),
            IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)) => {
                (binding, place.steps.as_slice())
            }
            IrRootKey::Storage(CheckedPlaceRoot::Constant(_)) => return None,
        };
        let at = steps
            .iter()
            .position(|step| matches!(step, IrStep::Index { .. }))?;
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
        self.families
            .iter()
            .enumerate()
            .rev()
            .find_map(|(index, family)| {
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
    /// in the leaf's range and its private storage, its offset put back
    /// first; or none for another place.
    pub(super) fn indexed_access(
        &mut self,
        out: &mut Output,
        place: &IrPlace,
        deferred: &mut Deferred,
    ) -> Result<Option<(IrValueId, IrAddressed)>, RewriteFailure> {
        let Some((index, offset, domain)) = self.family_cell(place) else {
            return Ok(None);
        };
        let family = &self.families[index];
        let referent =
            IrAddressed::of(family.projection.value_type).ok_or(RewriteFailure::malformed())?;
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
    /// [PAR-2]: its run's range, or the leaf's copies of the block that owns
    /// the run, once for each block; a flag that the range or the copy is
    /// not a private one; and, once for each run the split reduces, the
    /// run's length. Each is defined where the split stands, the address
    /// projected anew for each; in a chunk, what the chunk's leaf is given
    /// for a family or a block is passed on.
    pub(super) fn indexed_captures(
        &mut self,
        outlined: &[OutlinedFamily],
        state: &State,
        captures: &mut Vec<Capture>,
    ) -> Result<(Vec<Built>, Vec<FamilyCaptures>), RewriteFailure> {
        let mut built = Vec::new();
        let mut families = Vec::new();
        let mut counts: Vec<(IrPlaceId, usize)> = Vec::new();
        let mut blocks: Vec<(IrPlaceId, usize, usize, IrAddressed)> = Vec::new();
        for family in outlined {
            let place = self.place(family.run)?.clone();
            let root = place.base;
            let push = |captures: &mut Vec<Capture>,
                        built: &mut Vec<Built>,
                        defined: Built,
                        ty: IrType| {
                built.push(defined);
                captures.push(Capture {
                    root,
                    source: CaptureSource::Built(built.len() - 1),
                    ty,
                    readonly: false,
                });
                captures.len() - 1
            };
            let (range_at, private_at, block) = match &family.owner {
                Some(owner) => match blocks.iter().find(|(seen, ..)| *seen == owner.place) {
                    Some((_, range, private, referent)) => (*range, *private, Some(*referent)),
                    None => {
                        let element = Self::run_element(self.place_referent(&place, state)?)?;
                        let ty = IrType::Range { element };
                        let given = self.blocks.iter().rev().find(|block| {
                            block.resolved.path.len() == owner.resolved.path.len()
                                && block.resolved.contains(&owner.resolved)
                        });
                        let (copies, referent) = match given {
                            Some(block) => ((Vec::new(), block.copies), block.referent),
                            None => {
                                let owner_place = self.place(owner.place)?.clone();
                                let mut out = Output::default();
                                let (address, referent) =
                                    self.owner_address(&mut out, &owner_place, state)?;
                                let copies = self.define(
                                    &mut out,
                                    ty,
                                    IrOperation::IndexedBlocks { address },
                                )?;
                                ((out.instructions, copies), referent)
                            }
                        };
                        let range_at = push(captures, &mut built, copies, ty);
                        let storage = outlined
                            .get(owner.storage)
                            .ok_or(RewriteFailure::malformed())?;
                        let flag = self.private_flag(storage)?;
                        let private_at = push(captures, &mut built, flag, IrType::Bool);
                        blocks.push((owner.place, range_at, private_at, referent));
                        (range_at, private_at, Some(referent))
                    }
                },
                None => {
                    let range = match self.given_family(family) {
                        Some(given) => {
                            let element = Self::run_element(self.place_referent(&place, state)?)?;
                            ((Vec::new(), given.0), IrType::Range { element })
                        }
                        None => {
                            let mut out = Output::default();
                            let (range, ty) = self.run_range(&mut out, &place, state)?;
                            ((out.instructions, range), ty)
                        }
                    };
                    let range_at = push(captures, &mut built, range.0, range.1);
                    let flag = self.private_flag(family)?;
                    let private_at = push(captures, &mut built, flag, IrType::Bool);
                    (range_at, private_at, None)
                }
            };
            let count_at = match counts.iter().find(|(seen, _)| *seen == family.run) {
                _ if !family.counted => None,
                Some((_, at)) => Some(*at),
                None => {
                    let mut out = Output::default();
                    let slice = match self.given_family(family) {
                        Some((slice, _)) => slice,
                        None => self.run_range(&mut out, &place, state)?.0,
                    };
                    let count = self.define(&mut out, U64, IrOperation::SliceMeasure { slice })?;
                    let at = push(captures, &mut built, (out.instructions, count), U64);
                    counts.push((family.run, at));
                    Some(at)
                }
            };
            families.push(FamilyCaptures {
                range: range_at,
                private: private_at,
                count: count_at,
                block,
            });
        }
        Ok((built, families))
    }

    /// The range and the flag a chunk's leaf is given for `family`, where it
    /// is given the family's: the family whose run resolves alike [OWN-7],
    /// with the same fields, the last such family first.
    fn given_family(&self, family: &OutlinedFamily) -> Option<(IrValueId, IrValueId)> {
        self.families
            .iter()
            .rev()
            .find(|given| {
                given.resolved.path.len() == family.resolved.path.len()
                    && given.resolved.contains(&family.resolved)
                    && given.fields == family.family.fields
            })
            .map(|given| (given.slice, given.private))
    }

    /// The flag that the range or the copy a split gives for `family` is
    /// not a private one: the flag a chunk's leaf is given for the family,
    /// or a new one.
    fn private_flag(&mut self, family: &OutlinedFamily) -> Result<Built, RewriteFailure> {
        if let Some((_, private)) = self.given_family(family) {
            return Ok((Vec::new(), private));
        }
        let mut out = Output::default();
        let flag = self.define(
            &mut out,
            IrType::Bool,
            IrOperation::Constant(IrConstant::Bool(false)),
        )?;
        Ok((out.instructions, flag))
    }

    /// The element of a run that holds `referent`.
    fn run_element(referent: IrAddressed) -> Result<crate::IrElement, RewriteFailure> {
        match referent {
            IrAddressed::Buffer { element }
            | IrAddressed::Array { element, .. }
            | IrAddressed::Window { element, .. } => Ok(element),
            _ => Err(RewriteFailure::unsupported("an indexed family's run")),
        }
    }

    /// The address of the block an indexed family's owner place names, which
    /// its leaves copy, and what it holds: from the binding's slot, the
    /// address its reference holds, or the address of the value it holds,
    /// then the steps to the block [PAR-2].
    fn owner_address(
        &mut self,
        out: &mut Output,
        place: &IrPlace,
        state: &State,
    ) -> Result<(IrValueId, IrAddressed), RewriteFailure> {
        if place.steps.first() != Some(&IrStep::Referent)
            && self.storage(place.base)? == Storage::Value
        {
            let value = state
                .get(place.base.index())
                .copied()
                .flatten()
                .ok_or(RewriteFailure::malformed())?;
            let referent =
                IrAddressed::of(self.value_type(value)?).ok_or(RewriteFailure::malformed())?;
            let address = self.define(
                out,
                IrType::Address(referent),
                IrOperation::AddressOf { value, referent },
            )?;
            let mut deferred = Vec::new();
            return self.project_access(out, address, referent, &place.steps, &mut deferred, true);
        }
        self.place_access(out, place, state, true)
    }

    /// The leaf's copies of the blocks a chunk's families lie in [PAR-2],
    /// each taken from the capture that gives them, then each such family's
    /// range in its copy and a flag that the range is not a private one: the
    /// instructions that define them, which go at the chunk's entry, after
    /// the captures are rebuilt.
    pub(super) fn enter_blocks(
        &mut self,
        chunk: &ChunkSignature,
        parameters: &[IrValueId],
    ) -> Result<Vec<IrInstruction>, RewriteFailure> {
        let mut out = Output::default();
        let mut copies = chunk
            .families
            .iter()
            .filter_map(|family| family.block.as_ref())
            .collect::<Vec<_>>();
        copies.sort_by_key(|block| block.capture);
        copies.dedup_by_key(|block| block.capture);
        for block in copies {
            let blocks = *parameters
                .get(block.capture)
                .ok_or(RewriteFailure::malformed())?;
            let address = self.define(
                &mut out,
                IrType::Address(block.referent),
                IrOperation::IndexedBlock { blocks },
            )?;
            self.blocks.push(Block {
                capture: block.capture,
                copies: blocks,
                resolved: block.resolved.clone(),
                address,
                referent: block.referent,
            });
        }
        for family in &chunk.families {
            let Some(block) = &family.block else {
                continue;
            };
            let index = self
                .blocks
                .iter()
                .position(|seen| seen.capture == block.capture)
                .ok_or(RewriteFailure::malformed())?;
            let (address, referent) = (self.blocks[index].address, self.blocks[index].referent);
            let mut deferred = Vec::new();
            let (run, held) = self.project_access(
                &mut out,
                address,
                referent,
                &block.steps,
                &mut deferred,
                true,
            )?;
            let (element, operation) = match held {
                IrAddressed::Buffer { element } => {
                    (element, IrOperation::SliceFromBuffer { buffer: run })
                }
                IrAddressed::Array { element, .. } | IrAddressed::Window { element, .. } => (
                    element,
                    IrOperation::SliceFromRun {
                        run,
                        length: IrRunLength::ReadForSplit,
                    },
                ),
                _ => return Err(RewriteFailure::unsupported("an indexed family's run")),
            };
            let slice = self.define(&mut out, IrType::Range { element }, operation)?;
            let private = self.define(
                &mut out,
                IrType::Bool,
                IrOperation::Constant(IrConstant::Bool(false)),
            )?;
            self.families.push(Family {
                resolved: family.resolved.clone(),
                fields: family.fields.clone(),
                slice,
                private,
                projection: family.projection.clone(),
                private_type: family.private_type,
                mark: family.mark,
            });
            for call in &family.calls {
                self.block_calls.push(BlockCall {
                    call: call.call.clone(),
                    argument: call.argument,
                    block: index,
                    actual: call.actual.clone(),
                    callee: call.callee_root.path.clone(),
                    kept: call.kept.clone(),
                });
            }
        }
        Ok(out.instructions)
    }

    /// The leaf's copy of the block `place` lies in, in a chunk, and the
    /// steps below it [PAR-2]: the storage a block owns is reached in the
    /// leaf's copy.
    pub(super) fn block_base<'p>(
        &self,
        place: &'p IrPlace,
    ) -> Result<Option<BlockBase<'p>>, RewriteFailure> {
        let Some(places) = self.places.as_ref().filter(|_| !self.blocks.is_empty()) else {
            return Ok(None);
        };
        let (binding, steps) = match self.function.analysis.roots[place.base.index()].key {
            IrRootKey::Holder(binding) => match place.steps.strip_prefix(&[IrStep::Referent]) {
                Some(steps) => (binding, steps),
                None => return Ok(None),
            },
            IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)) => {
                (binding, place.steps.as_slice())
            }
            IrRootKey::Storage(CheckedPlaceRoot::Constant(_)) => return Ok(None),
        };
        let prefix = steps
            .iter()
            .map_while(|step| match step {
                IrStep::Field(field) => Some(CheckedResolvedStep::Field(*field)),
                IrStep::Deref => Some(CheckedResolvedStep::Deref),
                _ => None,
            })
            .collect::<Vec<_>>();
        let root = CheckedPlaceRoot::Binding(binding);
        let (base, resolved) = (places.resolve(root, &[]), places.resolve(root, &prefix));
        let ([base], [resolved]) = (base.as_slice(), resolved.as_slice()) else {
            return Ok(None);
        };
        let Some(block) = self
            .blocks
            .iter()
            .rev()
            .find(|block| block.resolved.contains(resolved))
        else {
            return Ok(None);
        };
        // A block above the storage a reference names is reached by the
        // fields between them and then the place's own steps, projected as
        // one path.
        let Some(skip) = block.resolved.path.len().checked_sub(base.path.len()) else {
            let mut path = base.path[block.resolved.path.len()..]
                .iter()
                .map(|step| match *step {
                    CheckedResolvedStep::Field(field) => Ok(IrStep::Field(field)),
                    CheckedResolvedStep::Payload { variant, field } => {
                        Ok(IrStep::Payload { variant, field })
                    }
                    _ => Err(RewriteFailure::malformed()),
                })
                .collect::<Result<Vec<_>, _>>()?;
            path.extend_from_slice(steps);
            return Ok(Some((block.address, block.referent, Cow::Owned(path))));
        };
        Ok(Some((
            block.address,
            block.referent,
            Cow::Borrowed(&steps[skip..]),
        )))
    }

    /// The arguments of the call at `site` that pass storage a leaf's block
    /// copy holds or owns [PAR-2]: the address in the copy, or the argument
    /// with the copies put around it, each defined in `rewritten` after the
    /// argument it stands for is evaluated; `spans` gives where each value's
    /// evaluation stands in the block.
    pub(super) fn block_arguments(
        &mut self,
        rewritten: &mut Output,
        spans: &HashMap<IrValueId, (usize, usize)>,
        site: &NodePath,
        given: Vec<IrValueId>,
    ) -> Result<Vec<IrValueId>, RewriteFailure> {
        if self.block_calls.is_empty() {
            return Ok(given);
        }
        let start = self.statement_start;
        let span = |value: &IrValueId| spans.get(value).copied().filter(|(from, _)| *from >= start);
        let mut arguments = given.clone();
        let mut inserts = Vec::new();
        for (argument, original) in given.iter().enumerate() {
            let calls = self
                .block_calls
                .iter()
                .filter(|call| call.call == *site && call.argument == argument)
                .cloned()
                .collect::<Vec<_>>();
            if calls.is_empty() {
                continue;
            }
            let mut out = Output::default();
            let mut roots = Vec::new();
            let mut replaced = None;
            // Every call here is this one, so each has its row's list.
            let kept = calls.first().map(|call| call.kept.clone());
            for call in calls {
                let block = &self.blocks[call.block];
                let (copy, holds, owner) = (block.address, block.referent, block.resolved.clone());
                if owner.contains(&call.actual) {
                    let steps = call.actual.path[owner.path.len()..]
                        .iter()
                        .map(|step| match step {
                            CheckedResolvedStep::Field(field) => Ok(IrStep::Field(*field)),
                            CheckedResolvedStep::Deref => Ok(IrStep::Deref),
                            _ => Err(RewriteFailure::unsupported(
                                "an argument below a payload of a leaf's block",
                            )),
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    let mut deferred = Vec::new();
                    replaced = Some(
                        self.project_access(&mut out, copy, holds, &steps, &mut deferred, false)?
                            .0,
                    );
                    break;
                }
                if !call.actual.contains(&owner) {
                    return Err(RewriteFailure::malformed());
                }
                let depth = owner.path.len() - call.actual.path.len();
                let IrType::Address(referent) = self.value_type(*original)? else {
                    return Err(RewriteFailure::malformed());
                };
                let mut ty = referent.ty();
                let mut path = Vec::new();
                for step in call
                    .callee
                    .get(..depth)
                    .ok_or(RewriteFailure::malformed())?
                {
                    let (projection, next) = self.block_step(ty, step)?;
                    path.push(projection);
                    ty = next;
                }
                if ty != holds.ty() {
                    return Err(RewriteFailure::malformed());
                }
                let reference = IrIndexedRootReference { block: copy, path };
                if !roots.contains(&reference) {
                    roots.push(reference);
                }
            }
            let value = match replaced {
                Some(address) => address,
                None if roots.is_empty() => continue,
                None => {
                    let ty = self.value_type(*original)?;
                    self.define(
                        &mut out,
                        ty,
                        IrOperation::IndexedReference {
                            original: *original,
                            roots,
                            kept: IrKept(kept.unwrap_or_default()),
                        },
                    )?
                }
            };
            arguments[argument] = value;
            let position = given[..=argument]
                .iter()
                .filter_map(span)
                .map(|(_, end)| end)
                .max()
                .or_else(|| {
                    given[argument + 1..]
                        .iter()
                        .filter_map(span)
                        .map(|(from, _)| from)
                        .min()
                })
                .unwrap_or(rewritten.instructions.len());
            inserts.push((position, argument, out.instructions));
        }
        inserts.sort_by_key(|(position, argument, _)| std::cmp::Reverse((*position, *argument)));
        for (position, _, out) in inserts {
            rewritten.insert(position, out);
        }
        Ok(arguments)
    }

    /// The step `step` makes from storage of type `ty`, and the type it
    /// reaches, on the path from the storage a call's argument passes to the
    /// leaf's block it owns [PAR-2].
    fn block_step(
        &self,
        ty: IrType,
        step: &CheckedPlaceStep,
    ) -> Result<(IrPlaceStep, IrType), RewriteFailure> {
        let IrType::Nominal(nominal) = ty else {
            return Err(RewriteFailure::malformed());
        };
        let erased = |checked| {
            crate::lowering::erased_nominal(self.context.erasure, checked)
                .map_err(RewriteFailure::Lowering)
        };
        let kind = &self
            .context
            .nominals
            .get(nominal.index())
            .ok_or(RewriteFailure::malformed())?
            .kind;
        match (step, kind) {
            (CheckedPlaceStep::Field(field), IrNominalKind::Struct { fields }) => Ok((
                IrPlaceStep::Field {
                    nominal,
                    field: *field,
                },
                fields
                    .get(*field as usize)
                    .ok_or(RewriteFailure::malformed())?
                    .ty,
            )),
            (
                CheckedPlaceStep::Payload {
                    nominal: checked,
                    variant,
                    field,
                },
                IrNominalKind::Enum { variants },
            ) if erased(*checked)? == nominal => Ok((
                IrPlaceStep::EnumVariant {
                    nominal,
                    variant: *variant,
                    field: *field,
                },
                variants
                    .get(*variant as usize)
                    .and_then(|variant| variant.fields.get(*field as usize))
                    .ok_or(RewriteFailure::malformed())?
                    .ty,
            )),
            (CheckedPlaceStep::BoxReferent(checked), IrNominalKind::Box { referent, .. })
                if erased(*checked)? == nominal =>
            {
                Ok((IrPlaceStep::BoxReferent { nominal }, *referent))
            }
            _ => Err(RewriteFailure::malformed()),
        }
    }

    /// The range of the whole run at `place`, from its address, and its
    /// type.
    fn run_range(
        &mut self,
        out: &mut Output,
        place: &IrPlace,
        state: &State,
    ) -> Result<(IrValueId, IrType), RewriteFailure> {
        let (address, referent) = self.place_access(out, place, state, true)?;
        let (element, operation) = match referent {
            IrAddressed::Buffer { element } => {
                (element, IrOperation::SliceFromBuffer { buffer: address })
            }
            IrAddressed::Array { element, .. } | IrAddressed::Window { element, .. } => (
                element,
                IrOperation::SliceFromRun {
                    run: address,
                    length: IrRunLength::ReadForSplit,
                },
            ),
            _ => return Err(RewriteFailure::unsupported("an indexed family's run")),
        };
        let ty = IrType::Range { element };
        Ok((self.define(out, ty, operation)?, ty))
    }
}
