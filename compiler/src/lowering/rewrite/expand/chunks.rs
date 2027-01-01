//! Range splits [PAR-2]. A counted loop the checker permits is outlined
//! into a synthesized chunk, which a synthesized splitter calls over halves
//! of the index range, and the splitter is called where the loop stood.
//! This step outlines each such loop's blocks, in the order the
//! layout gives them, into a chunk in the expanded phase, and leaves a
//! placeholder where the loop stood. Whether the chunk's frame fits, and so
//! whether the loop is split at all, is decided once types have their target
//! form.

use std::collections::{HashMap, HashSet};

use super::{CountedLoop, Decline, Layout, Regions, RewriteFailure, intern, whole_place};
use crate::lowering::builder::{
    accumulator_decline_detail, early_load_decline_detail, early_read_decline_detail,
    entered_map_decline_detail, payload_family_decline_detail, sequential_call_detail,
    undescribed_split_decline_detail,
};
use crate::semantic::model::IntegerType;
use crate::semantic::{
    AddedRead, AddedRefusal, BindingId, CheckedFunction, CheckedPlaceMap, CheckedPlaceRoot,
    CheckedPlaceStep, CheckedPlaces, CheckedResolvedPlace, CheckedResolvedStep, CheckedStatement,
    CheckedType, FunctionOverlap, IndexedReduction, LoopActualization, LoopOverlap, Split,
};
use crate::{
    IrAnalysisInstruction, IrBlock, IrBlockId, IrFunction, IrIndexedRun, IrInstruction,
    IrNewContent, IrOrigin, IrParameterOf, IrPlace, IrPlaceId, IrRegionId, IrRegionKind, IrRootId,
    IrRootKey, IrStep, IrSynthesis, IrTerminator, IrType, IrValueId, NodePath, OverlapLowering,
};

/// One counted loop outlined into its chunk.
#[derive(Clone, Debug)]
pub(crate) struct Outlined {
    /// The chunk, in the expanded phase. Its parameters are the seed, the
    /// lower and the upper endpoint; each capture's content comes in by an
    /// entry content.
    pub(crate) function: IrFunction,
    /// The chunk's blocks are in layout order already, its entry and then
    /// the loop's in the function's order; its counted loops.
    pub(crate) layout: Layout,
    pub(crate) actualization: LoopActualization,
    /// The loop statement, which the actualization ledger names.
    pub(crate) statement: NodePath,
    /// Where the loop's blocks stood in the function's layout, which a
    /// refused split puts them back at.
    pub(crate) position: usize,
    /// Where the loop's counted ranges stood among the function's, which a
    /// refused split puts them back at.
    pub(crate) counted_at: usize,
    /// The indexed families whose cells each leaf keeps private, in the
    /// order the loop's permission lists them.
    pub(crate) indexed: Vec<OutlinedFamily>,
    /// The calls of the chunk that enter their callee's sequential clone,
    /// since a split in the callee would first read what another iteration
    /// of this loop, or of one around it, may write.
    pub(crate) sequential: Vec<NodePath>,
    /// The ones this loop marks, each with what the ledger says of it. Each
    /// is in this chunk or in one nested in it.
    pub(crate) marked: Vec<(NodePath, String)>,
}

/// One indexed family of an outlined loop [PAR-2]: the place of its run in
/// the function and in the chunk, which the families of one run share, and
/// the storage the run resolves to [OWN-7].
#[derive(Clone, Debug)]
pub(crate) struct OutlinedFamily {
    pub(crate) run: IrPlaceId,
    pub(crate) family: IndexedReduction,
    pub(crate) resolved: CheckedResolvedPlace,
    /// The block each leaf is given a copy of, where calls update this
    /// family or another family of the run's owner.
    pub(crate) owner: Option<FamilyOwner>,
    /// Whether the split reduces the family; a family of the leaf of an
    /// enclosing split the loop is in is only reached in the chunk.
    pub(crate) counted: bool,
}

/// The block that owns an indexed family's run where calls update the
/// owner's families [PAR-2]: the content of the last `Box` on the family's
/// path, or the binding with no `Box` on the path.
#[derive(Clone, Debug)]
pub(crate) struct FamilyOwner {
    /// The owner's place, which the families of one owner share.
    pub(crate) place: IrPlaceId,
    /// The storage the owner resolves to [OWN-7].
    pub(crate) resolved: CheckedResolvedPlace,
    /// The fields from the owner to the family's run.
    pub(crate) fields: Vec<u32>,
    /// The first family the block owns by its own path, whose flag that the
    /// copy is not a private one the leaves are given.
    pub(crate) storage: usize,
}

/// One counted loop a range split outlines: its region, how the split
/// combines its leaves, its indexed families, the places its iterations may
/// write, and the candidate it is nested in, whose chunk it is outlined
/// from.
#[derive(Clone)]
pub(super) struct Candidate<'p> {
    pub(super) region: IrRegionId,
    actualization: LoopActualization,
    indexed: &'p [IndexedReduction],
    /// As [`LoopOverlap::entered`] has them.
    entered: &'p [NodePath],
    written: CheckedPlaces,
    /// As [`LoopOverlap::added`] has them.
    added: &'p [AddedRefusal],
    enclosing: Option<usize>,
}

/// The places the iterations of each of `loops` may write, by what the
/// function's instructions record: the loops nested in one are part of it,
/// and what computes its bounds is not. A call that updates an indexed family
/// records all its row writes, more than the family's cells; a loop that
/// names the storage in between at all has no permission [PAR-2], so no
/// borrow is asked about there.
fn written_places(function: &IrFunction, loops: &[IrRegionId]) -> Vec<CheckedPlaces> {
    let regions = &function.analysis.regions;
    let within = |mut region: IrRegionId, ancestor: IrRegionId| loop {
        if region == ancestor {
            return true;
        }
        match regions[region.index()].parent {
            Some(parent) => region = parent,
            None => return false,
        }
    };
    let mut written = vec![Vec::new(); loops.len()];
    for (block, number) in function.blocks.iter().zip(0_u32..) {
        // A loop's own blocks start past the one its bounds are computed in,
        // and its exit block may go on with the statements after it.
        let around = loops
            .iter()
            .zip(&mut written)
            .filter(|(region, _)| regions[region.index()].blocks.contains(&number));
        for (region, written) in around {
            for (instruction, origin) in block.instructions.iter().zip(&block.origins) {
                if let IrInstruction::Analysis(instruction) = instruction
                    && within(origin.statement, *region)
                {
                    written.extend(instruction.written_places().cloned());
                }
            }
        }
    }
    written.into_iter().map(CheckedPlaces::join).collect()
}

/// The bindings in scope at the statement `target` within `statements` that
/// hold a value there, the enclosing scopes' included; whether `target` is
/// there. A bound spawn's binding holds its value from the statement before
/// which the plan `awaits` its context [WAIT-3], since it is bound only at
/// that await.
fn scope_at(
    statements: &[CheckedStatement],
    target: &NodePath,
    awaits: &HashMap<&NodePath, Option<u32>>,
    scope: &mut Vec<BindingId>,
) -> bool {
    // This block's bound spawns not yet awaited: the position of the
    // statement each is awaited before, and its binding.
    let mut pending: Vec<(usize, BindingId)> = Vec::new();
    for (index, statement) in statements.iter().enumerate() {
        pending.retain(|&(due, binding)| {
            if due > index {
                return true;
            }
            scope.push(binding);
            false
        });
        if statement.ledger_path() == Some(target) {
            return true;
        }
        let mark = scope.len();
        let found = match statement {
            CheckedStatement::Match { arms, .. } | CheckedStatement::ValueMatchLet { arms, .. } => {
                arms.iter().any(|arm| {
                    scope.truncate(mark);
                    scope.extend(arm.binders.iter().map(|binder| binder.binding));
                    scope_at(&arm.body, target, awaits, scope)
                })
            }
            CheckedStatement::Loop { body, .. } => scope_at(body, target, awaits, scope),
            CheckedStatement::CountedRange { binder, body, .. } => {
                scope.push(*binder);
                scope_at(body, target, awaits, scope)
            }
            CheckedStatement::Atomic { targets, body, .. } => {
                scope.extend(targets.iter().map(|target| target.binding));
                scope_at(body, target, awaits, scope)
            }
            _ => false,
        };
        if found {
            return true;
        }
        scope.truncate(mark);
        match statement {
            // A bound spawn awaited at its block's end holds no value
            // anywhere in the block.
            CheckedStatement::Let {
                binding, node_path, ..
            } if awaits.contains_key(node_path) => {
                if let Some(Some(before)) = awaits.get(node_path) {
                    pending.push((index + *before as usize, *binding));
                }
            }
            CheckedStatement::Let { binding, .. }
            | CheckedStatement::PropagateLet { binding, .. }
            | CheckedStatement::ValueMatchLet { binding, .. } => scope.push(*binding),
            CheckedStatement::DestructuringLet { bindings, .. } => {
                scope.extend(bindings.iter().map(|(binding, _, _)| *binding));
            }
            _ => {}
        }
    }
    false
}

/// The bindings in scope at the loop `path` of `checked` that hold a value
/// there.
fn scope_of(checked: &CheckedFunction, path: &NodePath) -> Result<Vec<BindingId>, RewriteFailure> {
    let awaits = checked
        .waiting
        .context_awaits
        .iter()
        .map(|planned| (&planned.statement, planned.before))
        .collect::<HashMap<_, _>>();
    let mut scope = checked
        .parameters
        .iter()
        .map(|parameter| parameter.binding)
        .collect::<Vec<_>>();
    if !scope_at(
        checked.body.as_deref().unwrap_or_default(),
        path,
        &awaits,
        &mut scope,
    ) {
        return Err(RewriteFailure::malformed());
    }
    Ok(scope)
}

/// The root that stands for `binding` at a capture: the path a reference
/// variable holds, or the binding's own storage.
fn capture_root(function: &IrFunction, binding: BindingId) -> Result<IrRootId, RewriteFailure> {
    let roots = &function.analysis.roots;
    let index = roots
        .iter()
        .position(|root| root.key == IrRootKey::Holder(binding))
        .or_else(|| {
            roots
                .iter()
                .position(|root| root.key == IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)))
        })
        .ok_or(RewriteFailure::malformed())?;
    IrRootId::from_index(index).ok_or(RewriteFailure::malformed())
}

/// The steps from an indexed family's root to the block that owns its run:
/// to the last `Box` content on the way, or none [PAR-2].
fn owner_path(family: &IndexedReduction) -> &[CheckedPlaceStep] {
    let prefix = family
        .root
        .path
        .iter()
        .rposition(|step| matches!(step, CheckedPlaceStep::BoxReferent(_)))
        .map_or(0, |index| index + 1);
    &family.root.path[..prefix]
}

/// The storage `path` from `root` resolves to through `places` [OWN-7].
fn resolved_place(
    root: CheckedPlaceRoot,
    path: &[CheckedPlaceStep],
    places: &CheckedPlaceMap,
) -> Result<CheckedResolvedPlace, RewriteFailure> {
    let steps = path
        .iter()
        .map(CheckedPlaceStep::place_step)
        .collect::<Vec<_>>();
    match places.resolve(root, &steps).as_slice() {
        [place] => Ok(place.clone()),
        _ => Err(RewriteFailure::unsupported(
            "an indexed family's run that resolves to several places",
        )),
    }
}

/// Whether `outer` and `inner` resolve to the same storage.
fn same_place(outer: &CheckedResolvedPlace, inner: &CheckedResolvedPlace) -> bool {
    outer.path.len() == inner.path.len() && outer.contains(inner)
}

/// The place of the storage `path` names from an indexed family's root, as
/// the analysis form roots it: a reference's referent or a binding's
/// storage, then the fields and `Box` contents [PAR-2].
fn family_place(
    function: &mut IrFunction,
    family: &IndexedReduction,
    path: &[CheckedPlaceStep],
) -> Result<IrPlaceId, RewriteFailure> {
    let CheckedPlaceRoot::Binding(binding) = family.root.root else {
        return Err(RewriteFailure::malformed());
    };
    let holder = function
        .analysis
        .roots
        .iter()
        .position(|root| root.key == IrRootKey::Holder(binding));
    let (base, mut steps, possible_roots) = match holder {
        Some(index) => {
            let base = IrRootId::from_index(index).ok_or(RewriteFailure::malformed())?;
            let possible = function
                .analysis
                .places
                .iter()
                .find(|place| place.base == base && place.steps.first() == Some(&IrStep::Referent))
                .map_or_else(|| vec![base], |place| place.possible_roots.clone());
            (base, vec![IrStep::Referent], possible)
        }
        None => {
            let base = storage_root(function, binding)?;
            (base, Vec::new(), vec![base])
        }
    };
    for step in path {
        steps.push(match step {
            CheckedPlaceStep::Field(field) => IrStep::Field(*field),
            CheckedPlaceStep::BoxReferent(_) => IrStep::Deref,
            _ => {
                return Err(RewriteFailure::unsupported(
                    "an indexed family's run below an element or a payload",
                ));
            }
        });
    }
    let place =
        IrPlaceId::from_index(function.analysis.places.len()).ok_or(RewriteFailure::malformed())?;
    function.analysis.places.push(IrPlace {
        base,
        steps,
        possible_roots,
    });
    Ok(place)
}

fn storage_root(function: &IrFunction, binding: BindingId) -> Result<IrRootId, RewriteFailure> {
    function
        .analysis
        .roots
        .iter()
        .position(|root| root.key == IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)))
        .and_then(IrRootId::from_index)
        .ok_or(RewriteFailure::malformed())
}

fn fresh(function: &mut IrFunction, ty: IrType) -> Result<IrValueId, RewriteFailure> {
    let value = IrValueId::from_index(function.values.len()).ok_or(RewriteFailure::malformed())?;
    function.values.push(ty);
    Ok(value)
}

fn root_type(function: &IrFunction, root: IrRootId) -> IrType {
    IrType::Checked(function.analysis.roots[root.index()].ty)
}

/// A new value of `root`'s type.
fn fresh_content(function: &mut IrFunction, root: IrRootId) -> Result<IrValueId, RewriteFailure> {
    let ty = root_type(function, root);
    fresh(function, ty)
}

/// The values an instruction defines.
fn results(instruction: &IrInstruction) -> Vec<IrValueId> {
    match instruction {
        IrInstruction::Define { result, .. } => vec![*result],
        IrInstruction::Analysis(analysis) => analysis.results(),
        IrInstruction::IndexedMark { .. }
        | IrInstruction::StoreSlice { .. }
        | IrInstruction::Store { .. }
        | IrInstruction::Drops(_) => Vec::new(),
    }
}

/// Each counted loop of `function` to split under `overlap`, as
/// `permissions` permit, with its actualization, in statement order; and
/// each permitted loop declined a split, with what its ledger says of it,
/// in statement order. `slots` are the bindings kept in a slot
/// of the frame.
pub(super) fn candidates<'p>(
    function: &IrFunction,
    checked: &CheckedFunction,
    overlap: OverlapLowering,
    permissions: Option<&'p FunctionOverlap>,
    slots: &HashSet<BindingId>,
) -> Result<(Vec<Candidate<'p>>, Vec<Decline>), RewriteFailure> {
    let mut candidates = Vec::new();
    let mut declined = Vec::new();
    if overlap != OverlapLowering::On {
        return Ok((candidates, declined));
    }
    let Some(permissions) = permissions else {
        return Ok((candidates, declined));
    };
    for (index, region) in function.analysis.regions.iter().enumerate() {
        let IrRegionKind::CountedLoop(_) = region.kind else {
            continue;
        };
        let node = region.node.ok_or(RewriteFailure::malformed())?;
        let path = function
            .analysis
            .nodes
            .get(node.index())
            .ok_or(RewriteFailure::malformed())?;
        let Some(permission) = permissions
            .loops
            .iter()
            .find(|judged: &&LoopOverlap| judged.statement == *path)
        else {
            continue;
        };
        let (actualization, indexed) = match &permission.split {
            Split::Nothing => continue,
            Split::Undescribed => {
                declined.push((path.clone(), undescribed_split_decline_detail()));
                continue;
            }
            Split::Described {
                actualization,
                indexed,
            } => (*actualization, indexed.as_slice()),
        };
        // A loop whose indexed family's root path steps below an enum
        // payload, and a reduction whose accumulator is kept in a slot, are
        // declined a split and lowered in place.
        if indexed.iter().any(|family| {
            family
                .root
                .path
                .iter()
                .any(|step| matches!(step, CheckedPlaceStep::Payload { .. }))
        }) {
            declined.push((path.clone(), payload_family_decline_detail()));
            continue;
        }
        if let LoopActualization::Reduction { accumulator, .. } = actualization
            && slots.contains(&accumulator)
        {
            declined.push((path.clone(), accumulator_decline_detail()));
            continue;
        }
        candidates.push(Candidate {
            region: IrRegionId::from_index(index).ok_or(RewriteFailure::malformed())?,
            actualization,
            indexed,
            entered: &permission.entered,
            written: CheckedPlaces::default(),
            added: &permission.added,
            enclosing: None,
        });
    }
    let loops = candidates
        .iter()
        .map(|candidate| candidate.region)
        .collect::<Vec<_>>();
    for (candidate, written) in candidates.iter_mut().zip(written_places(function, &loops)) {
        candidate.written = written;
    }
    let mut kept = Vec::with_capacity(candidates.len());
    for candidate in candidates {
        let path = node_of(function, candidate.region)?;
        if enters_a_shared_map(function, checked, &path, &candidate)? {
            declined.push((path, entered_map_decline_detail()));
        } else {
            kept.push(candidate);
        }
    }
    let mut candidates = without_conflicts(function, kept, &mut declined)?;
    declined.sort_by(|(left, _), (right, _)| left.components.cmp(&right.components));
    // A candidate inside another is outlined from its chunk: the nearest
    // enclosing candidate's.
    for index in 0..candidates.len() {
        let mut parent = function.analysis.regions[candidates[index].region.index()].parent;
        while let Some(region) = parent {
            if let Some(enclosing) = candidates
                .iter()
                .position(|candidate| candidate.region == region)
            {
                candidates[index].enclosing = Some(enclosing);
                break;
            }
            parent = function.analysis.regions[region.index()].parent;
        }
    }
    Ok((candidates, declined))
}

/// The candidates left where each overlapped loop keeps apart what its
/// iterations read and write. A loop whose iterations load a pointer early
/// that another may replace is declined. Of two nested loops of which the
/// inner one's split would first read what an iteration of the outer one may
/// write, the inner one is declined: the outer one overlaps more. Such a
/// split in a callee is given up at the call ([`Outlined::sequential`]).
fn without_conflicts<'p>(
    function: &IrFunction,
    candidates: Vec<Candidate<'p>>,
    declined: &mut Vec<Decline>,
) -> Result<Vec<Candidate<'p>>, RewriteFailure> {
    let mut left = Vec::with_capacity(candidates.len());
    for candidate in candidates {
        let path = node_of(function, candidate.region)?;
        let early = candidate
            .added
            .iter()
            .find(|refusal| matches!(refusal.conflict.read, AddedRead::Formation(_)));
        match early {
            Some(refusal) => declined.push((path, early_load_decline_detail(&refusal.ledger))),
            None => left.push((path, candidate)),
        }
    }
    // Each after the loops around it, so that only a loop still to be split
    // declines one inside it.
    left.sort_by(|(one, _), (other, _)| one.components.cmp(&other.components));
    let mut kept: Vec<(NodePath, Candidate<'p>)> = Vec::with_capacity(left.len());
    for (path, candidate) in left {
        let conflict = kept
            .iter()
            .flat_map(|(_, outer)| outer.added)
            .find(|refusal| {
                matches!(&refusal.conflict.read, AddedRead::Loop { inner, .. } if *inner == path)
            });
        match conflict {
            Some(refusal) => declined.push((path, early_read_decline_detail(&refusal.ledger))),
            None => kept.push((path, candidate)),
        }
    }
    kept.sort_by_key(|(_, candidate)| candidate.region.index());
    Ok(kept.into_iter().map(|(_, candidate)| candidate).collect())
}

/// The statement of `region`.
fn node_of(function: &IrFunction, region: IrRegionId) -> Result<NodePath, RewriteFailure> {
    let node = function.analysis.regions[region.index()]
        .node
        .ok_or(RewriteFailure::malformed())?;
    function
        .analysis
        .nodes
        .get(node.index())
        .cloned()
        .ok_or(RewriteFailure::malformed())
}

/// Whether a chunk of `candidate`, the loop at `path`, would select entries to
/// write in a map its other iterations use: it forms one of the references
/// `entered` holds, and [`narrow_borrows`] leaves it written through.
fn enters_a_shared_map(
    function: &IrFunction,
    checked: &CheckedFunction,
    path: &NodePath,
    candidate: &Candidate<'_>,
) -> Result<bool, RewriteFailure> {
    if candidate.entered.is_empty() {
        return Ok(false);
    }
    let scope = scope_of(checked, path)?;
    let instructions = function
        .blocks
        .iter()
        .flat_map(|block| block.instructions.iter().zip(&block.origins));
    Ok(instructions.into_iter().any(|(instruction, origin)| {
        matches!(instruction, IrInstruction::Analysis(IrAnalysisInstruction::Borrow {
            writable: Some(true),
            write_places,
            ..
        }) if stays_writable(write_places, &scope, &candidate.written))
            && function
                .analysis
                .nodes
                .get(origin.node.index())
                .is_some_and(|node| candidate.entered.contains(node))
    }))
}

/// Outlines each of `candidates` ([`candidates`]) into a chunk in `layout`,
/// leaving a placeholder where it stood. Gives the blocks the chunks took,
/// which [`remove_blocks`] then removes.
pub(super) fn outline(
    function: &mut IrFunction,
    checked: &CheckedFunction,
    regions: &Regions,
    statements: &HashMap<&NodePath, &CheckedStatement>,
    layout: &mut Layout,
    candidates: Vec<Candidate<'_>>,
) -> Result<HashSet<IrBlockId>, RewriteFailure> {
    let mut removed = HashSet::new();
    let outlining = Outlining {
        checked,
        regions,
        statements,
        candidates: &candidates,
    };
    let mut outlined = Vec::new();
    for index in (0..candidates.len()).filter(|index| candidates[*index].enclosing.is_none()) {
        let chunk = u32::try_from(outlined.len()).map_err(|_| RewriteFailure::malformed())?;
        outlined.push(outline_tree(
            function,
            &outlining,
            layout,
            index,
            chunk,
            (&[], &[], &[]),
            &mut removed,
        )?);
    }
    layout.chunks = outlined;
    Ok(removed)
}

/// What outlining reads besides the function and its layout.
struct Outlining<'o, 'p> {
    checked: &'o CheckedFunction,
    regions: &'o Regions,
    statements: &'o HashMap<&'o NodePath, &'o CheckedStatement>,
    candidates: &'o [Candidate<'p>],
}

/// Outlines candidate `index` into chunk number `chunk` of the function or
/// chunk it is nested in, whose leaf reaches the indexed families
/// `inherited` and around which the enclosing candidates may replace the
/// bindings `replaced` and enter the sequential clones of the calls `around`,
/// the candidates nested in it first: their chunks are the outer chunk's own,
/// numbered within it.
#[allow(clippy::too_many_arguments)]
fn outline_tree(
    function: &mut IrFunction,
    outlining: &Outlining<'_, '_>,
    layout: &mut Layout,
    index: usize,
    chunk: u32,
    (inherited, replaced, around): (&[OutlinedFamily], &[BindingId], &[NodePath]),
    removed: &mut HashSet<IrBlockId>,
) -> Result<Outlined, RewriteFailure> {
    let candidate = &outlining.candidates[index];
    // What this loop or one around it may replace while a leaf runs: another
    // iteration of the outer loop may do so before the inner loop is reached.
    let path = node_of(function, candidate.region)?;
    let mut held = replaced.to_vec();
    held.extend(
        scope_of(outlining.checked, &path)?
            .into_iter()
            .filter(|binding| {
                candidate
                    .written
                    .whole(CheckedPlaceRoot::Binding(*binding))
                    .is_some()
            }),
    );
    let mut sequential = around.to_vec();
    let mut marked = Vec::new();
    for refusal in candidate.added {
        if let AddedRead::Call { call, .. } | AddedRead::Copy { call, .. } = &refusal.conflict.read
            && !sequential.contains(call)
        {
            sequential.push(call.clone());
            marked.push((call.clone(), sequential_call_detail(&refusal.ledger)));
        }
    }
    // Each indexed family's run, by a place the function and the chunk
    // share.
    let indexed = outline_families(function, outlining.checked, candidate.indexed, inherited)?;
    let mut nested = Vec::new();
    for inner in (0..outlining.candidates.len())
        .filter(|inner| outlining.candidates[*inner].enclosing == Some(index))
    {
        let number = u32::try_from(nested.len()).map_err(|_| RewriteFailure::malformed())?;
        nested.push(outline_tree(
            function,
            outlining,
            layout,
            inner,
            number,
            (&indexed, &held, &sequential),
            removed,
        )?);
    }
    let mut outlined = outline_one(
        function,
        outlining.checked,
        outlining.regions,
        outlining.statements,
        layout,
        candidate,
        chunk,
        (nested, indexed, &held),
        removed,
    )?;
    outlined.sequential = sequential;
    outlined.marked = marked;
    Ok(outlined)
}

/// One indexed family a split loop's chunk reaches, as [`outline_families`]
/// lists it: the family, the storage its run and its own block resolve to,
/// whether the split reduces it, and the run's place where an enclosing
/// split's leaf gives it.
struct Listed {
    family: IndexedReduction,
    resolved: CheckedResolvedPlace,
    own: CheckedResolvedPlace,
    counted: bool,
    run: Option<IrPlaceId>,
}

/// The indexed families of a split loop, in order [PAR-2]: the loop's own,
/// then each family of the enclosing split's leaf,
/// `inherited`, the loop does not reduce itself, first those the leaf is
/// given ranges of and then those in the blocks it is given copies of; each
/// with its run, which the families of one run share, and the block it is
/// given where the run lies in one: the smallest of the leaf's blocks and
/// the blocks that own a family calls update, reached from it by fields.
fn outline_families(
    function: &mut IrFunction,
    checked: &CheckedFunction,
    indexed: &[IndexedReduction],
    inherited: &[OutlinedFamily],
) -> Result<Vec<OutlinedFamily>, RewriteFailure> {
    if indexed.is_empty() && inherited.is_empty() {
        return Ok(Vec::new());
    }
    let places = CheckedPlaceMap::for_function(checked);
    let mut listed = Vec::with_capacity(indexed.len() + inherited.len());
    for family in indexed {
        listed.push(Listed {
            family: family.clone(),
            resolved: resolved_place(family.root.root, &family.root.path, &places)?,
            own: resolved_place(family.root.root, owner_path(family), &places)?,
            counted: true,
            run: None,
        });
    }
    let given = inherited.iter().filter(|family| family.owner.is_none());
    for enclosing in given.chain(inherited.iter().filter(|family| family.owner.is_some())) {
        let own = resolved_place(
            enclosing.family.root.root,
            owner_path(&enclosing.family),
            &places,
        )?;
        let same = listed.iter_mut().find(|listed| {
            same_place(&listed.resolved, &enclosing.resolved)
                && listed.family.fields == enclosing.family.fields
        });
        let Some(listed) = same else {
            listed.push(Listed {
                family: enclosing.family.clone(),
                resolved: enclosing.resolved.clone(),
                own,
                counted: false,
                run: Some(enclosing.run),
            });
            continue;
        };
        // An alias may start below the leaf's block: the family keeps the
        // block the leaf is given.
        if own.path.len() < listed.own.path.len() && own.contains(&listed.own) {
            listed.family.root.clone_from(&enclosing.family.root);
            listed.own = own;
        }
        for call in &enclosing.family.calls {
            if !listed.family.calls.contains(call) {
                listed.family.calls.push(call.clone());
            }
        }
    }
    let mut owners: Vec<CheckedResolvedPlace> = Vec::new();
    let enclosing = inherited
        .iter()
        .filter_map(|family| family.owner.as_ref().map(|owner| &owner.resolved));
    let updated = listed
        .iter()
        .filter(|listed| !listed.family.calls.is_empty())
        .map(|listed| &listed.own);
    for owner in enclosing.chain(updated) {
        if !owners.iter().any(|seen| same_place(seen, owner)) {
            owners.push(owner.clone());
        }
    }
    let mut indexed: Vec<OutlinedFamily> = Vec::with_capacity(listed.len());
    for Listed {
        family,
        resolved,
        counted,
        run,
        ..
    } in &listed
    {
        // The families whose runs resolve to the same storage share one
        // run, and so its length.
        let run = match (
            run,
            indexed
                .iter()
                .find(|seen| same_place(&seen.resolved, resolved)),
        ) {
            (Some(run), _) => *run,
            (None, Some(seen)) => seen.run,
            (None, None) => family_place(function, family, &family.root.path)?,
        };
        let block = owners
            .iter()
            .filter(|owner| {
                owner.contains(resolved)
                    && resolved.path[owner.path.len()..].iter().all(|step| {
                        matches!(
                            step,
                            CheckedResolvedStep::Field(_) | CheckedResolvedStep::Payload { .. }
                        )
                    })
            })
            .min_by_key(|owner| owner.path.len());
        let owner = match block {
            None => None,
            Some(block) => {
                let fields = resolved.path[block.path.len()..]
                    .iter()
                    .map(|step| match step {
                        CheckedResolvedStep::Field(field) => Ok(*field),
                        _ => Err(RewriteFailure::unsupported(
                            "an indexed family below a payload of its block",
                        )),
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                // The owner's place, rooted as the first family it owns by
                // its own path is.
                let storage = listed
                    .iter()
                    .position(|listed| same_place(&listed.own, block))
                    .ok_or(RewriteFailure::malformed())?;
                let place = match indexed.iter().find_map(|seen| {
                    seen.owner
                        .as_ref()
                        .filter(|seen| same_place(&seen.resolved, block))
                }) {
                    Some(seen) => seen.place,
                    None => {
                        let first = &listed[storage].family;
                        family_place(function, first, owner_path(first))?
                    }
                };
                Some(FamilyOwner {
                    place,
                    resolved: block.clone(),
                    fields,
                    storage,
                })
            }
        };
        indexed.push(OutlinedFamily {
            run,
            family: family.clone(),
            resolved: resolved.clone(),
            owner,
            counted: *counted,
        });
    }
    Ok(indexed)
}

/// Whether a chunk of the loop with `scope` in scope, which writes `written`,
/// writes through a borrow of `places` ([`narrow_borrows`]).
fn stays_writable(places: &CheckedPlaces, scope: &[BindingId], written: &CheckedPlaces) -> bool {
    places.each_overlaps(
        written,
        &|root| matches!(root, CheckedPlaceRoot::Binding(binding) if scope.contains(&binding)),
    )
}

/// [PAR-2] a chunk writes through a borrow of a place in scope at its loop,
/// `scope`, only where every such place the borrow may name overlaps one the
/// loop writes, `written` [OWN-7]; the chunks of the loops in it included,
/// which lie inside the chunk.
fn narrow_borrows(
    outlined: &mut IrFunction,
    nested: &mut [Outlined],
    scope: &[BindingId],
    written: &CheckedPlaces,
) {
    for instruction in outlined
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.instructions)
    {
        if let IrInstruction::Analysis(IrAnalysisInstruction::Borrow {
            writable: writable @ Some(true),
            write_places,
            ..
        }) = instruction
            && !stays_writable(write_places, scope, written)
        {
            *writable = Some(false);
        }
    }
    for inner in nested {
        narrow_borrows(
            &mut inner.function,
            &mut inner.layout.chunks,
            scope,
            written,
        );
    }
}

/// Outlines the counted loop region `region` into chunk number `chunk`,
/// with the chunks of the loops nested in it, `nested`, outlined already,
/// where it or a loop around it may replace the bindings `held`, noting the
/// blocks it takes from `function` in `removed`.
#[allow(clippy::too_many_arguments)]
fn outline_one(
    function: &mut IrFunction,
    checked: &CheckedFunction,
    regions: &Regions,
    statements: &HashMap<&NodePath, &CheckedStatement>,
    layout: &mut Layout,
    &Candidate {
        region,
        actualization,
        ref written,
        ..
    }: &Candidate<'_>,
    chunk: u32,
    (mut nested, indexed, held): (Vec<Outlined>, Vec<OutlinedFamily>, &[BindingId]),
    removed: &mut HashSet<IrBlockId>,
) -> Result<Outlined, RewriteFailure> {
    let node = function.analysis.regions[region.index()]
        .node
        .ok_or(RewriteFailure::malformed())?;
    let path = function
        .analysis
        .nodes
        .get(node.index())
        .ok_or(RewriteFailure::malformed())?
        .clone();
    let Some(CheckedStatement::CountedRange { binder, .. }) = statements.get(&path).copied() else {
        return Err(RewriteFailure::malformed());
    };
    let origin = IrOrigin {
        node,
        statement: region,
    };
    let exit = *regions.own[region.index()]
        .last()
        .ok_or(RewriteFailure::malformed())?;
    let counted_index = layout
        .counted
        .iter()
        .position(|counted| counted.continuation == exit)
        .ok_or(RewriteFailure::malformed())?;
    let CountedLoop {
        blocks: range,
        lower,
        upper,
        ..
    } = layout.counted[counted_index].clone();
    let taken = layout.order[range.clone()].to_vec();
    // A loop nested in this one stood among its blocks and counted loops,
    // which the chunk's layout numbers from its entry.
    for inner in &mut nested {
        if inner.position < range.start
            || inner.position > range.end
            || inner.counted_at > layout.counted.len()
        {
            return Err(RewriteFailure::malformed());
        }
        inner.position = inner.position - range.start + 1;
        inner.counted_at = layout.counted[..inner.counted_at]
            .iter()
            .filter(|counted| {
                counted.blocks.start >= range.start && counted.blocks.end <= range.end
            })
            .count();
    }
    let header = *taken.first().ok_or(RewriteFailure::malformed())?;
    let entry = function.analysis.regions[region.index()].entry;

    // The captures: every binding in scope at the loop that holds a value
    // there, by binding id, but the accumulator, which the seed stands for.
    let mut scope = scope_of(checked, &path)?;
    let accumulator = match actualization {
        LoopActualization::IndependentMap => None,
        LoopActualization::Reduction { accumulator, .. } => Some(accumulator),
    };
    scope.retain(|binding| Some(*binding) != accumulator);
    scope.sort_by_key(|binding| binding.0);
    scope.dedup();
    let captures = scope
        .iter()
        .map(|binding| capture_root(function, *binding))
        .collect::<Result<Vec<_>, _>>()?;
    let rewritten = scope
        .iter()
        .zip(&captures)
        .filter(|(binding, _)| held.contains(binding))
        .map(|(_, root)| *root)
        .collect::<Vec<_>>();
    let binder = storage_root(function, *binder)?;
    let accumulator = accumulator
        .map(|binding| storage_root(function, binding))
        .transpose()?;

    // Every edge of the loop's blocks stays among them but the exit's.
    let position = taken
        .iter()
        .enumerate()
        .map(|(position, block)| (*block, position + 1))
        .collect::<HashMap<_, _>>();
    let header_block = &function.blocks[header.index()];
    let header_parameters = header_block.parameters.clone();
    let header_roles = header_block.parameter_roles.clone();
    if !function.blocks[exit.index()].parameters.is_empty() {
        return Err(RewriteFailure::unsupported("a split loop whose exit joins"));
    }

    // The chunk: a copy of the function's tables and values, with the
    // loop's blocks after an entry that takes the captures' contents.
    let mut outlined = function.clone();
    outlined.synthesis = Some(IrSynthesis::Chunk);
    outlined.source_calls = Vec::new();
    outlined.counted_ranges = Vec::new();
    outlined.overlaps = Vec::new();
    outlined.sequential_calls = Vec::new();
    let u64_type = IrType::Checked(intern(
        &mut outlined,
        CheckedType::Integer(IntegerType::U64),
    )?);
    let seed_type = match accumulator {
        Some(root) => root_type(&outlined, root),
        None => IrType::Checked(intern(&mut outlined, CheckedType::Unit)?),
    };
    let seed = fresh(&mut outlined, seed_type)?;
    let lower_parameter = fresh(&mut outlined, u64_type)?;
    let upper_parameter = fresh(&mut outlined, u64_type)?;
    outlined.parameters = vec![
        (seed, seed_type),
        (lower_parameter, u64_type),
        (upper_parameter, u64_type),
    ];
    let mut entry_instructions = Vec::new();
    let mut contents = HashMap::new();
    let carried = header_roles
        .iter()
        .filter_map(|role| match role.of {
            IrParameterOf::Content(root) if root != binder && Some(root) != accumulator => {
                Some(root)
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    for root in captures.iter().chain(&carried) {
        if contents.contains_key(root) {
            continue;
        }
        let result = fresh_content(&mut outlined, *root)?;
        entry_instructions.push(IrInstruction::Analysis(
            IrAnalysisInstruction::EntryContent {
                result,
                root: *root,
            },
        ));
        contents.insert(*root, result);
    }
    let binder_place = whole_place(&mut outlined, binder)?;
    let binder_content = fresh_content(&mut outlined, binder)?;
    entry_instructions.push(IrInstruction::Analysis(IrAnalysisInstruction::Write {
        place: binder_place,
        value: lower_parameter,
        in_place: false,
        new_contents: vec![IrNewContent {
            root: binder,
            content: binder_content,
        }],
        declares: true,
        displaces_live_value: false,
        releases_displaced_storage: false,
        atomic_read_out: false,
        written_places: CheckedPlaces::default(),
    }));
    let arguments = header_roles
        .iter()
        .map(|role| match role.of {
            IrParameterOf::Content(root) if root == binder => Ok(binder_content),
            IrParameterOf::Content(root) if Some(root) == accumulator => Ok(seed),
            IrParameterOf::Content(root) => contents
                .get(&root)
                .copied()
                .ok_or(RewriteFailure::malformed()),
            IrParameterOf::Delivered => Err(RewriteFailure::malformed()),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let entry_count = entry_instructions.len();
    let mut blocks = vec![IrBlock {
        sources: Vec::new(),
        parameters: Vec::new(),
        instructions: entry_instructions,
        terminator: IrTerminator::Jump {
            target: IrBlockId(1),
            arguments,
            drops: Vec::new(),
        },
        origins: vec![origin; entry_count],
        parameter_roles: Vec::new(),
    }];
    let renumber = |block: IrBlockId| {
        position
            .get(&block)
            .and_then(|position| IrBlockId::from_index(*position))
            .ok_or(RewriteFailure::unsupported("an edge out of a split loop"))
    };
    let mut defined = HashSet::from([seed, lower_parameter, upper_parameter]);
    for block in &taken {
        let mut copy = function.blocks[block.index()].clone();
        if *block == exit {
            // The chunk's exit gives back the map's token or the reduction's
            // value; what follows the loop stays with the function.
            copy.instructions.clear();
            copy.origins.clear();
            copy.terminator = match accumulator {
                None => IrTerminator::Return {
                    value: seed,
                    drops: Vec::new(),
                },
                Some(root) => {
                    let place = whole_place(&mut outlined, root)?;
                    let value = fresh_content(&mut outlined, root)?;
                    copy.instructions
                        .push(IrInstruction::Analysis(IrAnalysisInstruction::Read {
                            result: value,
                            place,
                            in_place: false,
                        }));
                    copy.origins.push(origin);
                    IrTerminator::Return {
                        value,
                        drops: Vec::new(),
                    }
                }
            };
        } else {
            retarget(&mut copy.terminator, renumber)?;
        }
        for (value, _) in &copy.parameters {
            defined.insert(*value);
        }
        for instruction in &copy.instructions {
            defined.extend(results(instruction));
        }
        blocks.push(copy);
    }
    // The upper endpoint is the one value from before the loop the loop
    // reads; the chunk takes it as a parameter.
    for block in &mut blocks[1..] {
        let mut outside = false;
        let mut remap = |value: IrValueId| {
            if value == upper {
                upper_parameter
            } else {
                if !defined.contains(&value) && !contents.values().any(|content| *content == value)
                {
                    outside = true;
                }
                value
            }
        };
        for instruction in &mut block.instructions {
            instruction.remap_operands(&mut remap);
        }
        block.terminator.remap_operands(&mut remap);
        if outside {
            return Err(RewriteFailure::unsupported(
                "a value from before a split loop",
            ));
        }
    }
    outlined.blocks = blocks;
    narrow_borrows(&mut outlined, &mut nested, &scope, written);
    for region in &mut outlined.analysis.regions {
        region.entry = renumber(region.entry).unwrap_or(IrBlockId(0));
    }
    let offset = range.start;
    let mut chunk_layout = Layout {
        order: (0..outlined.blocks.len())
            .map(|block| IrBlockId::from_index(block).ok_or(RewriteFailure::malformed()))
            .collect::<Result<Vec<_>, _>>()?,
        // The chunk's values keep the function's numbers. Whether it writes
        // the entries of a key set is its borrow's own [`narrow_borrows`].
        held_entries: layout.held_entries.clone(),
        read_borrows: layout.read_borrows.clone(),
        ..Layout::default()
    };
    chunk_layout.added = layout
        .added
        .iter()
        .filter_map(|block| renumber(*block).ok())
        .collect();
    chunk_layout.chunks = nested;
    // What follows the loop goes on where the loop was entered, an atomic
    // statement's ledger that begins there included. An atomic statement in
    // the loop is lowered in the chunk, and its ledger with it: every block
    // it names is the loop's.
    let mut ledgers = std::mem::take(&mut layout.ledgers);
    for ledger in &mut ledgers {
        ledger.renumber(|block| if block == exit { entry } else { block });
    }
    for mut ledger in ledgers {
        let outside = std::cell::Cell::new(ledger.body_entry.is_none());
        ledger.clone().renumber(|block| {
            if !position.contains_key(&block) {
                outside.set(true);
            }
            block
        });
        if outside.get() {
            layout.ledgers.push(ledger);
        } else {
            ledger.renumber(|block| renumber(block).unwrap_or(block));
            chunk_layout.ledgers.push(ledger);
        }
    }
    // An exit of an atomic statement in the loop goes with it.
    for (releases, edge) in std::mem::take(&mut layout.exits) {
        if position.contains_key(&releases) && position.contains_key(&edge) {
            chunk_layout
                .exits
                .insert(renumber(releases)?, renumber(edge)?);
        } else {
            layout.exits.insert(releases, edge);
        }
    }
    for counted in &layout.counted {
        if counted.blocks.start >= range.start && counted.blocks.end <= range.end {
            let (lower, upper) = if counted.continuation == exit {
                (lower_parameter, upper_parameter)
            } else {
                (counted.lower, counted.upper)
            };
            chunk_layout.counted.push(CountedLoop {
                blocks: (counted.blocks.start - offset + 1)..(counted.blocks.end - offset + 1),
                continuation: renumber(counted.continuation)?,
                lower,
                upper,
                ranged: counted.ranged,
            });
        }
    }

    // The function: the placeholder where the loop was entered, then what
    // followed the loop, each carried root with a new content.
    // Typed in the function's own table: the chunk's grew apart from it.
    let result_type = match accumulator {
        Some(root) => root_type(function, root),
        None => IrType::Checked(intern(function, CheckedType::Unit)?),
    };
    let result = fresh(function, result_type)?;
    let mut new_contents = Vec::new();
    let mut replaced = HashMap::new();
    for ((value, _), role) in header_parameters.iter().zip(&header_roles) {
        let IrParameterOf::Content(root) = role.of else {
            return Err(RewriteFailure::malformed());
        };
        if root == binder {
            continue;
        }
        let content = fresh_content(function, root)?;
        new_contents.push(IrNewContent { root, content });
        replaced.insert(*value, content);
    }
    let split = IrInstruction::Analysis(IrAnalysisInstruction::LoopSplit {
        result,
        chunk,
        lower,
        upper,
        captures,
        replaced: rewritten,
        accumulator,
        new_contents,
        indexed: indexed
            .iter()
            .map(|family| IrIndexedRun {
                run: family.run,
                owner: family.owner.as_ref().map(|owner| owner.place),
            })
            .collect(),
    });
    let after = std::mem::replace(
        &mut function.blocks[exit.index()],
        IrBlock {
            sources: Vec::new(),
            parameters: Vec::new(),
            instructions: Vec::new(),
            terminator: IrTerminator::Unreachable,
            origins: Vec::new(),
            parameter_roles: Vec::new(),
        },
    );
    let entry_block = &mut function.blocks[entry.index()];
    if !matches!(entry_block.terminator, IrTerminator::Jump { target, .. } if target == header) {
        return Err(RewriteFailure::malformed());
    }
    entry_block.instructions.push(split);
    entry_block.origins.push(origin);
    entry_block.instructions.extend(after.instructions);
    entry_block.origins.extend(after.origins);
    entry_block.terminator = after.terminator;
    // The statements after the loop began in its exit, a later split loop's
    // entry among them.
    for described in &mut function.analysis.regions {
        if described.entry == exit {
            described.entry = entry;
        }
    }
    for block in &taken {
        removed.insert(*block);
    }
    let remap = |value: IrValueId| replaced.get(&value).copied().unwrap_or(value);
    for (index, block) in function.blocks.iter_mut().enumerate() {
        if removed.contains(&IrBlockId::from_index(index).ok_or(RewriteFailure::malformed())?) {
            continue;
        }
        for instruction in &mut block.instructions {
            instruction.remap_operands(&remap);
        }
        block.terminator.remap_operands(&remap);
    }

    // The layout without the loop's blocks.
    let length = range.len();
    layout.order.drain(range.clone());
    let mut counted = Vec::with_capacity(layout.counted.len());
    let mut counted_at = None;
    for mut entry in std::mem::take(&mut layout.counted) {
        if entry.blocks.start >= range.start && entry.blocks.end <= range.end {
            counted_at.get_or_insert(counted.len());
            continue;
        }
        if entry.blocks.start >= range.end {
            entry.blocks = (entry.blocks.start - length)..(entry.blocks.end - length);
        } else if entry.blocks.end >= range.end {
            entry.blocks.end -= length;
        }
        counted.push(entry);
    }
    layout.counted = counted;
    Ok(Outlined {
        counted_at: counted_at.ok_or(RewriteFailure::malformed())?,
        function: outlined,
        layout: chunk_layout,
        actualization,
        statement: path,
        position: range.start,
        indexed,
        sequential: Vec::new(),
        marked: Vec::new(),
    })
}

/// Points every edge of `terminator` at the block `renumber` gives.
pub(crate) fn retarget(
    terminator: &mut IrTerminator,
    renumber: impl Fn(IrBlockId) -> Result<IrBlockId, RewriteFailure>,
) -> Result<(), RewriteFailure> {
    match terminator {
        IrTerminator::Unreachable | IrTerminator::Return { .. } => {}
        IrTerminator::Jump { target, .. } => *target = renumber(*target)?,
        IrTerminator::Match { targets, .. } => {
            for target in targets {
                target.block = renumber(target.block)?;
            }
        }
        IrTerminator::IntegerMatch {
            targets, default, ..
        } => {
            for target in targets {
                target.block = renumber(target.block)?;
            }
            if let Some(default) = default {
                *default = renumber(*default)?;
            }
        }
    }
    Ok(())
}

/// Removes the blocks in `removed`, which no edge reaches any more, and
/// renumbers the others in `function` and `layout`.
pub(super) fn remove_blocks(
    function: &mut IrFunction,
    layout: &mut Layout,
    removed: &HashSet<IrBlockId>,
) -> Result<(), RewriteFailure> {
    if removed.is_empty() {
        return Ok(());
    }
    let mut numbers = Vec::with_capacity(function.blocks.len());
    let mut next = 0_usize;
    for index in 0..function.blocks.len() {
        let block = IrBlockId::from_index(index).ok_or(RewriteFailure::malformed())?;
        if removed.contains(&block) {
            numbers.push(None);
        } else {
            numbers.push(Some(
                IrBlockId::from_index(next).ok_or(RewriteFailure::malformed())?,
            ));
            next += 1;
        }
    }
    let renumber = |block: IrBlockId| {
        numbers
            .get(block.index())
            .copied()
            .flatten()
            .ok_or(RewriteFailure::malformed())
    };
    let blocks = std::mem::take(&mut function.blocks);
    for (index, mut block) in blocks.into_iter().enumerate() {
        if numbers[index].is_none() {
            continue;
        }
        retarget(&mut block.terminator, renumber)?;
        function.blocks.push(block);
    }
    for block in &mut layout.order {
        *block = renumber(*block)?;
    }
    for counted in &mut layout.counted {
        counted.continuation = renumber(counted.continuation)?;
    }
    layout.added = layout
        .added
        .iter()
        .filter_map(|block| renumber(*block).ok())
        .collect();
    layout.exits = std::mem::take(&mut layout.exits)
        .into_iter()
        .map(|(releases, edge)| Ok((renumber(releases)?, renumber(edge)?)))
        .collect::<Result<_, RewriteFailure>>()?;
    // An atomic statement's ledger keeps its blocks, unless it was in what
    // went.
    let lost = std::cell::Cell::new(false);
    for ledger in &mut layout.ledgers {
        ledger.renumber(|block| {
            renumber(block).unwrap_or_else(|_| {
                lost.set(true);
                block
            })
        });
    }
    if lost.get() {
        return Err(RewriteFailure::unsupported(
            "an atomic statement in a split loop",
        ));
    }
    for region in &mut function.analysis.regions {
        region.entry = renumber(region.entry).unwrap_or(IrBlockId(0));
    }
    Ok(())
}
