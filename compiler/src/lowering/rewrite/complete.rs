//! Completing: the range splits of a function, once it and its chunks are
//! represented. Today's lowering builds a candidate's chunk, keeps only the
//! captures the chunk uses when its frame is estimated too wide, and splits
//! the loop when the frame then fits the lane. This step does the same with
//! each chunk the expanding step outlined, and puts the split, with the
//! captures it passes, where the placeholder stood.

use super::expand::Outlined;
use super::represent::{CaptureSource, PendingSplit, represent};
use super::{RewriteFailure, order, validated};
use crate::lowering::builder::{
    LoweringContext, chunk_symbol, frame_estimate, identity, prune_capture_parameters,
    split_detail, split_line, splitter,
};
use crate::semantic::{CheckedFunction, LoopActualization};
use crate::target::{LANE_FRAME_BYTES, parallel_lane_frame_layout};
use crate::{IrConstant, IrFunction, IrInstruction, IrOperation, IrType, IrValueId, OverlapLowering};

const U64: IrType = IrType::Integer {
    width: 64,
    signed: false,
};

/// Defines a new value of `ty` in `function` by `operation`, in `out`.
fn define(
    function: &mut IrFunction,
    out: &mut Vec<IrInstruction>,
    ty: IrType,
    operation: IrOperation,
) -> Result<IrValueId, RewriteFailure> {
    let result = IrValueId::from_index(function.values.len()).ok_or(RewriteFailure::Malformed)?;
    function.values.push(ty);
    out.push(IrInstruction::Define {
        result,
        ty,
        operation,
    });
    Ok(result)
}

/// Completes every range split of `function`, the physical function `index`
/// of `checked` whose symbol is `symbol`: `splits` are the placeholders the
/// representing step met and `chunks` the chunks the expanding step
/// outlined, by the chunk numbers the placeholders name.
#[allow(clippy::too_many_arguments)]
pub(crate) fn complete<'c>(
    function: &mut IrFunction,
    chunks: Vec<Outlined>,
    splits: Vec<PendingSplit>,
    checked: &CheckedFunction,
    context: &LoweringContext<'c>,
    overlap: OverlapLowering,
    index: usize,
    symbol: &'c str,
) -> Result<(), RewriteFailure> {
    if splits.len() != chunks.len() {
        return Err(RewriteFailure::Malformed);
    }
    let mut splits = splits.into_iter().map(Some).collect::<Vec<_>>();
    let mut inserts = Vec::with_capacity(chunks.len());
    // In statement order, as today's lowering reserves the helpers.
    for (number, outlined) in chunks.into_iter().enumerate() {
        let split = splits
            .iter_mut()
            .find(|split| split.as_ref().is_some_and(|split| split.chunk as usize == number))
            .and_then(Option::take)
            .ok_or(RewriteFailure::Malformed)?;
        let Outlined {
            function: mut chunk,
            layout: mut chunk_layout,
            actualization,
            statement,
            ..
        } = outlined;
        let signature = &split.signature;
        let result_type = signature.result;
        if let LoopActualization::Reduction { combine, .. } = actualization
            && identity(combine, result_type).is_none()
        {
            return Err(RewriteFailure::Unsupported("a reduction with no identity"));
        }
        let estimate = |types: &mut dyn Iterator<Item = IrType>| {
            frame_estimate(result_type, types).map_err(RewriteFailure::Lowering)
        };
        // A frame that fits keeps the whole capture interface and its helpers'
        // ordinals before any helper the chunk's body synthesizes.
        let wide = estimate(&mut signature.captures.iter().map(|capture| capture.ty))? > LANE_FRAME_BYTES;
        let reserved = if wide {
            None
        } else {
            let mut synthesis = context.synthesis.borrow_mut();
            Some((
                synthesis.reserve(symbol).map_err(RewriteFailure::Lowering)?,
                synthesis.reserve(symbol).map_err(RewriteFailure::Lowering)?,
            ))
        };
        let nested = represent(
            &mut chunk,
            &mut chunk_layout,
            checked,
            context,
            overlap,
            index,
            symbol,
            Some(signature),
        )?;
        if !nested.is_empty() {
            return Err(RewriteFailure::Unsupported("a split inside a split"));
        }
        validated(&chunk)?;
        order(&mut chunk, &chunk_layout)?;
        validated(&chunk)?;
        let reconstructions = signature
            .captures
            .iter()
            .map(|capture| match capture.source {
                CaptureSource::Direct(_) => 0,
                CaptureSource::BoxSlot { .. } => 1,
                CaptureSource::Payload { .. } => 2,
            })
            .sum();
        let needed = if wide {
            prune_capture_parameters(&mut chunk, reconstructions, &[]).map_err(RewriteFailure::Lowering)?
        } else {
            vec![true; signature.captures.len()]
        };
        let captures = signature
            .captures
            .iter()
            .zip(needed)
            .filter_map(|(capture, needed)| needed.then_some(*capture))
            .collect::<Vec<_>>();
        let capture_types = captures.iter().map(|capture| capture.ty).collect::<Vec<_>>();
        if estimate(&mut capture_types.iter().copied())? > LANE_FRAME_BYTES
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
            return Err(RewriteFailure::Unsupported("a split refused for its frame"));
        }
        let ((splitter_ordinal, splitter_name), (chunk_ordinal, chunk_name)) = match reserved {
            Some(pair) => pair,
            None => {
                let mut synthesis = context.synthesis.borrow_mut();
                (
                    synthesis.reserve(symbol).map_err(RewriteFailure::Lowering)?,
                    synthesis.reserve(symbol).map_err(RewriteFailure::Lowering)?,
                )
            }
        };
        chunk.name = chunk_symbol(&chunk_name);

        // Where the placeholder stood: each capture's value, the seed, then
        // the split.
        let mut out = Vec::new();
        let mut values = Vec::with_capacity(captures.len());
        for capture in &captures {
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
            .ok_or(RewriteFailure::Malformed)? = result_type;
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
                indexed: Vec::new(),
            },
        });
        let splitter_function = splitter(
            *context,
            overlap,
            symbol,
            (splitter_ordinal, &splitter_name),
            chunk_ordinal,
            actualization,
            result_type,
            &capture_types,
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
        inserts.push((split.block, split.at, out));
    }
    // From the last place in each block first, so the others' places hold.
    inserts.sort_by(|left, right| (right.0, right.1).cmp(&(left.0, left.1)));
    for (block, at, out) in inserts {
        let instructions = &mut function
            .blocks
            .get_mut(block)
            .ok_or(RewriteFailure::Malformed)?
            .instructions;
        if at > instructions.len() {
            return Err(RewriteFailure::Malformed);
        }
        instructions.splice(at..at, out);
    }
    Ok(())
}
