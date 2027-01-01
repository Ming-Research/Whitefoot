//! Completing: the range splits of a function, once it and its chunks are
//! represented. Of each chunk the expanding step outlined, only the captures
//! the chunk uses are kept when its frame is estimated too wide, and the loop
//! is split when the frame then fits the lane: the split, with the captures
//! it passes, goes where the placeholder stood. Otherwise the chunk's blocks
//! go back into the function where the loop was.

use std::cmp::Reverse;

use super::expand::{CountedLoop, Layout, Outlined, OutlinedFamily, retarget};
use super::represent::{
    Capture, CaptureSource, ChunkBlock, ChunkFamily, FamilyCaptures, PendingHelper, PendingSplit,
    represent, sources,
};
use super::storage::Storages;
use super::{Groups, RewriteFailure, order, validated};
use crate::ir::{
    IrIndexedFamilyKind, IrIndexedProjection, IrIndexedReduction, IrIndexedRoot, IrKept,
};
use crate::lowering::builder::{
    LoweringContext, chunk_symbol, frame_decline_detail, frame_estimate, identity, keep_captures,
    lower_scalar_constant, operation, split_detail, split_line, splitter, used_captures,
};
use crate::lowering::lower_type;
use crate::semantic::{
    CheckedFunction, CheckedResolvedPlace, CheckedResolvedStep, IndexedFamilyKind, KeptEnd,
    KeptPath, KeptStep, LoopActualization,
};
use crate::target::{LANE_FRAME_BYTES, parallel_lane_frame_layout};
use crate::{
    IrBlock, IrBlockId, IrConstant, IrFunction, IrInstruction, IrNodeId, IrOperation, IrStep,
    IrTerminator, IrType, IrValueId, NodePath,
};

const U64: IrType = IrType::Integer {
    width: 64,
    signed: false,
};

/// A new value of `ty` in `function`.
fn fresh(function: &mut IrFunction, ty: IrType) -> Result<IrValueId, RewriteFailure> {
    let value = IrValueId::from_index(function.values.len()).ok_or(RewriteFailure::malformed())?;
    function.values.push(ty);
    Ok(value)
}

/// The node of source path `path` in `function`'s node table, which gains
/// it if it lacks it.
fn node_of(function: &mut IrFunction, path: &NodePath) -> Result<IrNodeId, RewriteFailure> {
    let nodes = &mut function.analysis.nodes;
    let index = match nodes.iter().position(|known| known == path) {
        Some(index) => index,
        None => {
            nodes.push(path.clone());
            nodes.len() - 1
        }
    };
    IrNodeId::from_index(index).ok_or(RewriteFailure::malformed())
}

/// Defines a new value of `ty` in `function` by `operation`, in `out`.
fn define(
    function: &mut IrFunction,
    out: &mut Vec<IrInstruction>,
    ty: IrType,
    operation: IrOperation,
) -> Result<IrValueId, RewriteFailure> {
    let result = fresh(function, ty)?;
    out.push(IrInstruction::Define {
        result,
        ty,
        operation,
    });
    Ok(result)
}

/// What goes where a placeholder stood.
enum Completion {
    /// A split: the instructions that pass its captures and split the loop.
    Kept(Vec<IrInstruction>),
    /// A split refused for its frame: the chunk, which goes back into the
    /// function.
    Refused(Box<Refused>),
}

/// A refused split's chunk, represented, its blocks ordered and with only
/// the captures it uses, and where its loop stood in the function.
struct Refused {
    chunk: IrFunction,
    captures: Vec<Capture>,
    position: usize,
    counted_at: usize,
}

/// A refused split's blocks in the function, which its layout does not
/// place yet: the block that takes the split's result, then the chunk's.
struct Placed {
    position: usize,
    chunk: u32,
    counted_at: usize,
    blocks: Vec<IrBlockId>,
    /// The chunk's counted loops, their ranges from the first of `blocks`.
    counted: Vec<CountedLoop>,
}

/// Completes every range split of `function`, the physical function `index`
/// of `checked` whose symbol is `symbol`, whose roots keep their contents as
/// `storages` says, whose block order is `layout` and whose bodies' overlap
/// groups `groups` selects:
/// `splits` are the placeholders the representing step met and `chunks` the
/// chunks the expanding step outlined, by the chunk numbers the placeholders
/// name. Each of `helpers` is filed, and each loop whose split `layout` says
/// is declined is noted in the ledger, in statement order among the splits:
/// before the split of every loop whose statement comes after it. Gives the
/// calls marked in the chunks to enter their callee's sequential clone.
#[allow(clippy::too_many_arguments)]
pub(crate) fn complete<'c>(
    function: &mut IrFunction,
    layout: &mut Layout,
    chunks: Vec<Outlined>,
    splits: Vec<PendingSplit>,
    helpers: Vec<PendingHelper>,
    checked: &CheckedFunction,
    storages: &Storages,
    context: &LoweringContext<'c>,
    groups: &Groups<'_>,
    index: usize,
    symbol: &'c str,
) -> Result<Vec<NodePath>, RewriteFailure> {
    if splits.len() != chunks.len() {
        return Err(RewriteFailure::malformed());
    }
    let mut splits = splits.into_iter().map(Some).collect::<Vec<_>>();
    let mut completions = Vec::with_capacity(chunks.len());
    let mut helpers = helpers.into_iter().peekable();
    let mut entered = Vec::new();
    let mut declined = std::mem::take(&mut layout.declined).into_iter().peekable();
    // In statement order: the declined loops and the helpers' sites that
    // come before a split's loop are noted and filed before the split is.
    for (number, outlined) in chunks.into_iter().enumerate() {
        while let Some((statement, detail)) =
            declined.next_if(|(statement, _)| *statement < outlined.statement)
        {
            context
                .synthesis
                .borrow_mut()
                .note(split_line(symbol, &statement, &detail));
        }
        while let Some(helper) = helpers.next_if(|helper| helper.site < outlined.statement) {
            helper.file(function, context, symbol)?;
        }
        let mut split = splits
            .iter_mut()
            .find(|split| {
                split
                    .as_ref()
                    .is_some_and(|split| split.chunk as usize == number)
            })
            .and_then(Option::take)
            .ok_or(RewriteFailure::malformed())?;
        let Outlined {
            function: mut chunk,
            layout: mut chunk_layout,
            actualization,
            statement,
            position,
            counted_at,
            indexed,
            sequential,
            marked,
        } = outlined;
        let (families, mut reductions) = families(context, &indexed, &split.families)?;
        split.signature.families = families;
        let signature = &split.signature;
        let result_type = signature.result;
        if let LoopActualization::Reduction { combine, .. } = actualization
            && identity(combine, result_type).is_none()
        {
            return Err(RewriteFailure::unsupported("a reduction with no identity"));
        }
        let estimate = |types: &mut dyn Iterator<Item = IrType>| {
            frame_estimate(result_type, types).map_err(RewriteFailure::Lowering)
        };
        // A frame that fits keeps the whole capture interface and its helpers'
        // ordinals before any helper the chunk's body synthesizes.
        let wide =
            estimate(&mut signature.captures.iter().map(|capture| capture.ty))? > LANE_FRAME_BYTES;
        let reserved = if wide {
            None
        } else {
            let mut synthesis = context.synthesis.borrow_mut();
            Some((
                synthesis
                    .reserve(symbol)
                    .map_err(RewriteFailure::Lowering)?,
                synthesis
                    .reserve(symbol)
                    .map_err(RewriteFailure::Lowering)?,
            ))
        };
        // The ledger's lines from here on are the chunk's own splits', which
        // a refusal of this split comes before.
        let ledger_start = context.synthesis.borrow().noted();
        let (nested, chunk_helpers) = represent(
            &mut chunk,
            &mut chunk_layout,
            checked,
            storages,
            context,
            index,
            symbol,
            Some(signature),
        )?;
        // The loops split in the chunk, completed as part of the chunk before
        // this split is decided.
        let inner = std::mem::take(&mut chunk_layout.chunks);
        let mut reached = complete(
            &mut chunk,
            &mut chunk_layout,
            inner,
            nested,
            chunk_helpers,
            checked,
            storages,
            context,
            groups,
            index,
            symbol,
        )?;
        validated(&chunk)?;
        // The chunk's lock ledger's lines carry the name of the function it
        // is outlined from, so the chunk is ordered under that name.
        symbol.clone_into(&mut chunk.name);
        order(&mut chunk, &chunk_layout)?;
        // A pair inside the loop body is permitted as it was before the
        // split, so the chunk's groups are selected as the body's, before its
        // captures are pruned.
        chunk.overlaps = groups.select(&chunk, context, symbol);
        reached.extend(mark_calls(&mut chunk, &sequential));
        all_reached(&marked, &reached)?;
        entered.append(&mut reached);
        let reconstructions = signature
            .captures
            .iter()
            .map(|capture| reconstruction_count(capture.source))
            .sum();
        // The splitter reads what the indexed families give, whether or not
        // the chunk does.
        let retained = chunk
            .parameters
            .get(3..)
            .ok_or(RewriteFailure::malformed())?
            .iter()
            .zip(&signature.captures)
            .filter_map(|((value, _), capture)| {
                matches!(capture.source, CaptureSource::Built(_)).then_some(*value)
            })
            .collect::<Vec<_>>();
        let used = used_captures(&mut chunk, reconstructions, &retained)
            .map_err(RewriteFailure::Lowering)?;
        let needed = if wide {
            keep_captures(&mut chunk, &used).map_err(RewriteFailure::Lowering)?;
            used.clone()
        } else {
            vec![true; signature.captures.len()]
        };
        validated(&chunk)?;
        for reduction in &mut reductions {
            for at in [
                &mut reduction.capture,
                &mut reduction.private,
                &mut reduction.count,
            ] {
                *at = needed
                    .get(..*at)
                    .ok_or(RewriteFailure::malformed())?
                    .iter()
                    .filter(|needed| **needed)
                    .count();
            }
        }
        let captures = signature
            .captures
            .iter()
            .zip(&needed)
            .filter_map(|(capture, needed)| needed.then_some(*capture))
            .collect::<Vec<_>>();
        let used = used
            .into_iter()
            .zip(needed)
            .filter_map(|(used, needed)| needed.then_some(used))
            .collect::<Vec<_>>();
        let capture_types = captures
            .iter()
            .map(|capture| capture.ty)
            .collect::<Vec<_>>();
        let bytes = estimate(&mut capture_types.iter().copied())?;
        if bytes > LANE_FRAME_BYTES
            && parallel_lane_frame_layout(
                context.target,
                context.nominals,
                context.elements,
                [result_type, U64, U64]
                    .into_iter()
                    .chain(capture_types.iter().copied())
                    .chain([U64]),
                result_type,
                false,
            )
            .map_err(|failure| RewriteFailure::Lowering(failure.into()))?
            .is_none()
        {
            context.synthesis.borrow_mut().note_at(
                ledger_start,
                split_line(
                    symbol,
                    &statement,
                    &frame_decline_detail(bytes, captures.len()),
                ),
            );
            completions.push((
                split,
                Completion::Refused(Box::new(Refused {
                    chunk,
                    captures,
                    position,
                    counted_at,
                })),
            ));
            continue;
        }
        let ((splitter_ordinal, splitter_name), (chunk_ordinal, chunk_name)) = match reserved {
            Some(pair) => pair,
            None => {
                let mut synthesis = context.synthesis.borrow_mut();
                (
                    synthesis
                        .reserve(symbol)
                        .map_err(RewriteFailure::Lowering)?,
                    synthesis
                        .reserve(symbol)
                        .map_err(RewriteFailure::Lowering)?,
                )
            }
        };
        chunk.name = chunk_symbol(&chunk_name);

        // Where the placeholder stood: each capture's value, the seed, then
        // the split.
        let mut out = Vec::new();
        let mut values = Vec::with_capacity(captures.len());
        for (capture, used) in captures.iter().zip(used) {
            // A reference the chunk never uses, or a `Box` it is formed from,
            // is not read to pass it.
            let reference = matches!(
                (capture.source, capture.ty),
                (
                    CaptureSource::BoxSlot { .. } | CaptureSource::Payload { .. },
                    _
                ) | (
                    _,
                    IrType::Address(_)
                        | IrType::Range { .. }
                        | IrType::Run { .. }
                        | IrType::EntriesReference { .. }
                )
            );
            if !used && reference {
                values.push(define(
                    function,
                    &mut out,
                    capture.ty,
                    IrOperation::UnusedReference,
                )?);
                continue;
            }
            values.push(match capture.source {
                CaptureSource::Direct(value) => value,
                CaptureSource::BoxSlot { address, referent } => define(
                    function,
                    &mut out,
                    referent.ty(),
                    IrOperation::Load { address, referent },
                )?,
                CaptureSource::Payload {
                    address,
                    nominal,
                    referent,
                } => {
                    let owner = define(
                        function,
                        &mut out,
                        referent.ty(),
                        IrOperation::Load { address, referent },
                    )?;
                    define(
                        function,
                        &mut out,
                        capture.ty,
                        IrOperation::RuntimeBoxPayload { nominal, owner },
                    )?
                }
                CaptureSource::Built(at) => {
                    let (instructions, value) =
                        split.built.get(at).ok_or(RewriteFailure::malformed())?;
                    out.extend(instructions.iter().cloned());
                    *value
                }
            });
        }
        let seed = match split.seed {
            Some(seed) => seed,
            None => define(
                function,
                &mut out,
                IrType::Unit,
                IrOperation::Constant(IrConstant::Unit),
            )?,
        };
        *function
            .values
            .get_mut(split.result.index())
            .ok_or(RewriteFailure::malformed())? = result_type;
        out.push(IrInstruction::Define {
            result: split.result,
            ty: result_type,
            operation: IrOperation::LoopSplit {
                splitter: splitter_ordinal,
                chunk: chunk_ordinal,
                seed,
                lower: split.lower,
                upper: split.upper,
                captures: values,
                weight: 0,
                work: None,
                indexed: reductions.clone(),
            },
        });
        let splitter_function = splitter(
            *context,
            (splitter_ordinal, &splitter_name),
            chunk_ordinal,
            actualization,
            result_type,
            &capture_types,
            &reductions,
        )
        .map_err(RewriteFailure::Lowering)?;
        let mut synthesis = context.synthesis.borrow_mut();
        synthesis
            .file(chunk_ordinal, chunk)
            .map_err(RewriteFailure::Lowering)?;
        synthesis
            .file(splitter_ordinal, splitter_function)
            .map_err(RewriteFailure::Lowering)?;
        synthesis.note(split_line(
            symbol,
            &statement,
            &split_detail(actualization, captures.len()),
        ));
        for (_, note) in &marked {
            synthesis.note(split_line(symbol, &statement, note));
        }
        completions.push((split, Completion::Kept(out)));
    }
    for (statement, detail) in declined {
        context
            .synthesis
            .borrow_mut()
            .note(split_line(symbol, &statement, &detail));
    }
    for helper in helpers {
        helper.file(function, context, symbol)?;
    }
    // From the last place in each block first, so the others' places hold,
    // and of two at one place the later loop first, so that the earlier
    // one's instructions go before its.
    completions.sort_by_key(|(split, _)| Reverse((split.block, split.at, split.chunk)));
    let mut placed = Vec::new();
    for (split, completion) in completions {
        match completion {
            Completion::Kept(out) => {
                let block = function
                    .blocks
                    .get_mut(split.block)
                    .ok_or(RewriteFailure::malformed())?;
                sources::insert(block, split.at, split.node, out)?;
            }
            Completion::Refused(refused) => placed.push(splice(function, &split, *refused)?),
        }
    }
    // From the last place first too, and of two at one place the later loop
    // first, so that the earlier one's blocks go before its.
    placed.sort_by_key(|placed| Reverse((placed.position, placed.chunk)));
    for placed in placed {
        place(layout, placed)?;
    }
    Ok(entered)
}

/// Marks the calls of `chunk` whose paths `sequential` holds to enter their
/// callee's sequential clone, and gives the paths of the ones marked.
pub(super) fn mark_calls(chunk: &mut IrFunction, sequential: &[NodePath]) -> Vec<NodePath> {
    let (results, paths): (Vec<_>, Vec<_>) = chunk
        .sourced_calls()
        .into_iter()
        .filter(|(_, _, path)| sequential.contains(path))
        .map(|(_, result, path)| (result, path.clone()))
        .unzip();
    chunk.sequential_calls = results;
    paths
}

/// Each call a split loop marks is one of `reached`, the calls marked in its
/// chunk and in those nested in it: without its mark, a call would enter the
/// version of its callee that splits.
pub(super) fn all_reached(
    marked: &[(NodePath, String)],
    reached: &[NodePath],
) -> Result<(), RewriteFailure> {
    if marked.iter().all(|(call, _)| reached.contains(call)) {
        Ok(())
    } else {
        Err(RewriteFailure::malformed())
    }
}

/// How many instructions at the start of a chunk's entry rebuild a capture
/// passed from `source`.
const fn reconstruction_count(source: CaptureSource) -> usize {
    match source {
        CaptureSource::Direct(_) => 0,
        CaptureSource::BoxSlot { .. } => 1,
        CaptureSource::Payload { .. } => 2,
        CaptureSource::Built(_) => 0,
    }
}

/// The indexed families of a split, `indexed`, with their captures in
/// `captures`: as its chunk reaches them, and as the split hands them to its
/// leaves, before the chunk's unused captures are pruned [PAR-2].
fn families(
    context: &LoweringContext<'_>,
    indexed: &[OutlinedFamily],
    captures: &[FamilyCaptures],
) -> Result<(Vec<ChunkFamily>, Vec<IrIndexedReduction>), RewriteFailure> {
    if indexed.len() != captures.len() {
        return Err(RewriteFailure::malformed());
    }
    let mut families = Vec::with_capacity(indexed.len());
    let mut reductions = Vec::with_capacity(indexed.len());
    for (
        OutlinedFamily {
            family,
            resolved,
            owner,
            counted,
            ..
        },
        at,
    ) in indexed.iter().zip(captures)
    {
        let element =
            match lower_type(context.erasure, family.root.ty).map_err(RewriteFailure::Lowering)? {
                IrType::Array { element, .. }
                | IrType::Buffer { element }
                | IrType::Window { element, .. } => element,
                _ => return Err(RewriteFailure::malformed()),
            };
        let value_type =
            lower_type(context.erasure, family.value_type).map_err(RewriteFailure::Lowering)?;
        let projection = IrIndexedProjection {
            root_element: context
                .elements
                .get(element.index())
                .copied()
                .ok_or(RewriteFailure::malformed())?,
            fields: family.fields.clone(),
            value_type,
        };
        let (kind, private_type, mark) = match &family.kind {
            IndexedFamilyKind::Reduce { op } => (
                IrIndexedFamilyKind::Reduce {
                    op: operation(*op),
                    identity: identity(*op, value_type).ok_or(RewriteFailure::malformed())?,
                },
                value_type,
                None,
            ),
            IndexedFamilyKind::Mark { constant } => {
                let constant = lower_scalar_constant(constant).map_err(RewriteFailure::Lowering)?;
                (
                    IrIndexedFamilyKind::Mark { constant },
                    IrType::Bool,
                    Some(constant),
                )
            }
        };
        let block = match (owner, at.block) {
            (Some(owner), Some(referent)) => Some(ChunkBlock {
                capture: at.range,
                referent,
                resolved: owner.resolved.clone(),
                steps: owner.fields.iter().copied().map(IrStep::Field).collect(),
            }),
            (None, None) => None,
            _ => return Err(RewriteFailure::malformed()),
        };
        let root = match (&block, owner) {
            (Some(block), Some(owner)) => Some(IrIndexedRoot {
                block_type: block.referent.ty(),
                fields: owner.fields.clone(),
                kept: IrKept(kept_in(&owner.resolved, indexed)),
            }),
            _ => None,
        };
        families.push(ChunkFamily {
            resolved: resolved.clone(),
            fields: family.fields.clone(),
            range: at.range,
            private: at.private,
            projection: projection.clone(),
            private_type,
            mark,
            block,
            calls: family.calls.clone(),
        });
        // A family of an enclosing split's leaf the split does not reduce.
        if !counted {
            continue;
        }
        reductions.push(IrIndexedReduction {
            capture: at.range,
            private: at.private,
            count: at.count.ok_or(RewriteFailure::malformed())?,
            projection,
            kind,
            root,
        });
    }
    Ok((families, reductions))
}

/// What a leaf's copy of `block` takes from the original, below the block:
/// what each family of `indexed` in it, and each call that updates one, is
/// given of it.
fn kept_in(block: &CheckedResolvedPlace, indexed: &[OutlinedFamily]) -> Vec<KeptPath> {
    let mut kept: Vec<KeptPath> = Vec::new();
    let mut keep = |path: KeptPath| {
        if !kept.contains(&path) {
            kept.push(path);
        }
    };
    for OutlinedFamily { family, owner, .. } in indexed {
        let Some(owner) = owner.as_ref().filter(|owner| {
            owner.resolved.path.len() == block.path.len() && block.contains(&owner.resolved)
        }) else {
            continue;
        };
        keep(KeptPath::run(
            owner.fields.iter().copied().map(KeptStep::Field),
        ));
        for call in &family.calls {
            call.kept
                .iter()
                .filter_map(|path| path_in(block, &call.actual, path))
                .for_each(&mut keep);
        }
    }
    kept
}

/// `path`, which starts at `actual`, from `block` on; none where it does not
/// reach the block.
fn path_in(
    block: &CheckedResolvedPlace,
    actual: &CheckedResolvedPlace,
    path: &KeptPath,
) -> Option<KeptPath> {
    let step = |step: &CheckedResolvedStep| match step {
        CheckedResolvedStep::Field(field) => Some(KeptStep::Field(*field)),
        CheckedResolvedStep::Deref => Some(KeptStep::Deref),
        _ => None,
    };
    if block.contains(actual) {
        let mut steps = actual.path[block.path.len()..]
            .iter()
            .map(step)
            .collect::<Option<Vec<_>>>()?;
        steps.extend_from_slice(&path.steps);
        return Some(KeptPath {
            steps,
            end: path.end,
        });
    }
    if !actual.contains(block) {
        return None;
    }
    let mut rest = path.steps.as_slice();
    for above in &block.path[actual.path.len()..] {
        let Some((first, below)) = rest.split_first() else {
            return (path.end == KeptEnd::Below).then(|| KeptPath {
                steps: Vec::new(),
                end: KeptEnd::Below,
            });
        };
        if step(above) != Some(*first) {
            return None;
        }
        rest = below;
    }
    Some(KeptPath {
        steps: rest.to_vec(),
        end: path.end,
    })
}

/// Puts a refused split's chunk into `function` where its placeholder
/// stood, so the loop runs in the function: the placeholder's block enters
/// the chunk's blocks, which take the function's values for its seed,
/// endpoints and captures, each of the chunk's returns goes to a new block
/// that takes the split's result, and what followed the placeholder goes on
/// there.
fn splice(
    function: &mut IrFunction,
    split: &PendingSplit,
    refused: Refused,
) -> Result<Placed, RewriteFailure> {
    let Refused {
        mut chunk,
        captures,
        position,
        counted_at,
    } = refused;
    let mut out = Vec::new();
    let seed = match split.seed {
        Some(seed) => seed,
        None => define(
            function,
            &mut out,
            IrType::Unit,
            IrOperation::Constant(IrConstant::Unit),
        )?,
    };
    // Each of the chunk's values becomes a new one of the function's, but its
    // parameters and what rebuilds its captures, which stand for the
    // function's own values and slots.
    let mut values = chunk
        .values
        .iter()
        .map(|ty| fresh(function, *ty))
        .collect::<Result<Vec<_>, _>>()?;
    let parameters = chunk
        .parameters
        .iter()
        .map(|(value, _)| *value)
        .collect::<Vec<_>>();
    if parameters.len() != 3 + captures.len() {
        return Err(RewriteFailure::malformed());
    }
    for (parameter, actual) in parameters.iter().zip([seed, split.lower, split.upper]) {
        values[parameter.index()] = actual;
    }
    let entry = chunk
        .blocks
        .first_mut()
        .ok_or(RewriteFailure::malformed())?;
    let mut rebuilt = 0;
    for (parameter, capture) in parameters[3..].iter().zip(&captures) {
        let address = match capture.source {
            CaptureSource::Direct(value) => {
                values[parameter.index()] = value;
                continue;
            }
            // Defined after the seed, in the order of the captures.
            CaptureSource::Built(at) => {
                let (instructions, value) =
                    split.built.get(at).ok_or(RewriteFailure::malformed())?;
                out.extend(instructions.iter().cloned());
                values[parameter.index()] = *value;
                continue;
            }
            CaptureSource::BoxSlot { address, .. } | CaptureSource::Payload { address, .. } => {
                address
            }
        };
        rebuilt += reconstruction_count(capture.source);
        let Some(IrInstruction::Define { result, .. }) = entry.instructions.get(rebuilt - 1) else {
            return Err(RewriteFailure::malformed());
        };
        values[result.index()] = address;
    }
    entry.instructions.drain(..rebuilt);
    if !entry.sources.is_empty() {
        entry.sources.drain(..rebuilt);
    }
    chunk.remap_values(|value| values[value.index()]);
    // The chunk's sources, in the function's node table.
    let nodes = chunk
        .analysis
        .nodes
        .iter()
        .map(|path| node_of(function, path))
        .collect::<Result<Vec<_>, _>>()?;

    let continuation =
        IrBlockId::from_index(function.blocks.len()).ok_or(RewriteFailure::malformed())?;
    let first = continuation.index() + 1;
    let block = |original: IrBlockId| {
        IrBlockId::from_index(first + original.index()).ok_or(RewriteFailure::malformed())
    };
    let result_type = split.signature.result;
    *function
        .values
        .get_mut(split.result.index())
        .ok_or(RewriteFailure::malformed())? = result_type;
    let entered = function
        .blocks
        .get_mut(split.block)
        .ok_or(RewriteFailure::malformed())?;
    if split.at > entered.instructions.len() || entered.sources.len() != entered.instructions.len()
    {
        return Err(RewriteFailure::malformed());
    }
    let after = entered.instructions.split_off(split.at);
    let after_sources = entered.sources.split_off(split.at);
    entered
        .sources
        .extend(std::iter::repeat_n(Some(split.node), out.len()));
    entered.instructions.extend(out);
    let terminator = std::mem::replace(
        &mut entered.terminator,
        IrTerminator::Jump {
            target: block(IrBlockId(0))?,
            arguments: Vec::new(),
            drops: Vec::new(),
        },
    );
    function.blocks.push(IrBlock {
        sources: after_sources,
        parameters: vec![(split.result, result_type)],
        instructions: after,
        terminator,
        origins: Vec::new(),
        parameter_roles: Vec::new(),
    });
    let count = chunk.blocks.len();
    for mut original in std::mem::take(&mut chunk.blocks) {
        original.terminator = match original.terminator {
            IrTerminator::Return { value, drops } => IrTerminator::Jump {
                target: continuation,
                arguments: vec![value],
                drops,
            },
            mut terminator => {
                retarget(&mut terminator, block)?;
                terminator
            }
        };
        for source in original.sources.iter_mut().flatten() {
            *source = *nodes
                .get(source.index())
                .ok_or(RewriteFailure::malformed())?;
        }
        function.blocks.push(original);
    }
    if split.calls > function.source_calls.len() {
        return Err(RewriteFailure::malformed());
    }
    function
        .source_calls
        .splice(split.calls..split.calls, chunk.source_calls);
    // The chunk's counted ranges are the loops it lists; one no iteration
    // of which completes is listed nowhere, and nothing outlines it again.
    let counted = chunk
        .counted_ranges
        .iter()
        .map(|range| {
            Ok(CountedLoop {
                blocks: (range.blocks.start + 1)..(range.blocks.end + 1),
                continuation: block(range.continuation)?,
                lower: range.lower,
                upper: range.upper,
                ranged: true,
            })
        })
        .collect::<Result<Vec<_>, RewriteFailure>>()?;
    let blocks = (continuation.index()..first + count)
        .map(|index| IrBlockId::from_index(index).ok_or(RewriteFailure::malformed()))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Placed {
        position,
        chunk: split.chunk,
        counted_at,
        blocks,
        counted,
    })
}

/// Puts a spliced chunk's blocks where its loop's stood in `layout`, and its
/// counted loops where the loop's stood among the function's: a loop that
/// completed before it keeps its range, one that encloses it grows by its
/// blocks, and one after it moves past them.
fn place(layout: &mut Layout, placed: Placed) -> Result<(), RewriteFailure> {
    let Placed {
        position,
        counted_at,
        blocks,
        counted,
        ..
    } = placed;
    if position > layout.order.len() || counted_at > layout.counted.len() {
        return Err(RewriteFailure::malformed());
    }
    let added = blocks.len();
    layout.order.splice(position..position, blocks);
    for entry in &mut layout.counted[counted_at..] {
        if entry.blocks.start >= position {
            entry.blocks = (entry.blocks.start + added)..(entry.blocks.end + added);
        } else {
            entry.blocks.end += added;
        }
    }
    layout.counted.splice(
        counted_at..counted_at,
        counted.into_iter().map(|mut entry| {
            entry.blocks = (entry.blocks.start + position)..(entry.blocks.end + position);
            entry
        }),
    );
    Ok(())
}
