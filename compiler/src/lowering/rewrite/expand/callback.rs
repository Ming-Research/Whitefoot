//! A helper guard's wake callback: a function a writer calls while it holds
//! the watched object, to decide whether a parked statement's guard may now
//! hold. It is built from the guard alone, its target bound to the state and
//! each local the guard reads passed as a value: this step outlines the
//! guard's own instructions into such a function.

use super::{RewriteFailure, intern};
use crate::semantic::CheckedType;
use crate::{
    IrAnalysisInstruction, IrBlock, IrBlockId, IrFunction, IrInstruction, IrOrigin, IrPhase,
    IrRootId, IrTerminator, IrType, IrValueId,
};

/// One guard's callback, in the expanded phase, and what it takes.
#[derive(Clone, Debug)]
pub(crate) struct Callback {
    /// One block: an entry content for `target` and for each root of
    /// `captures`, then the guard's instructions, returning the guard's
    /// value.
    pub(crate) function: IrFunction,
    /// The watched target's holder root, whose content, the state, is the
    /// callback's first parameter.
    pub(crate) target: IrRootId,
    /// The root of each local the guard reads, with the run-phase type it
    /// comes in by, in the order of the callback's other parameters.
    pub(crate) captures: Vec<(IrRootId, IrType)>,
}

/// The callback of the guard `function` evaluates by `guard` into `value`,
/// for the target whose holder is `target`, taking `captures`; `origin` is
/// its statement's.
pub(super) fn outline(
    function: &IrFunction,
    guard: &[(IrInstruction, IrOrigin)],
    value: IrValueId,
    target: IrRootId,
    captures: Vec<(IrRootId, IrType)>,
    origin: IrOrigin,
) -> Result<Callback, RewriteFailure> {
    // Outlined while the function is still being expanded.
    let mut outlined = function.clone();
    outlined.phase = IrPhase::Expanded;
    outlined.source_calls = Vec::new();
    outlined.counted_ranges = Vec::new();
    outlined.overlaps = Vec::new();
    outlined.sequential_calls = Vec::new();
    outlined.result = IrType::Checked(intern(&mut outlined, CheckedType::Bool)?);
    let mut instructions = Vec::with_capacity(1 + captures.len() + guard.len());
    let mut origins = Vec::with_capacity(instructions.capacity());
    for root in std::iter::once(target).chain(captures.iter().map(|(root, _)| *root)) {
        let ty = outlined
            .analysis
            .roots
            .get(root.index())
            .ok_or(RewriteFailure::malformed())?
            .ty;
        let result =
            IrValueId::from_index(outlined.values.len()).ok_or(RewriteFailure::malformed())?;
        outlined.values.push(IrType::Checked(ty));
        instructions.push(IrInstruction::Analysis(
            IrAnalysisInstruction::EntryContent { result, root },
        ));
        origins.push(origin);
    }
    for (instruction, origin) in guard {
        instructions.push(instruction.clone());
        origins.push(*origin);
    }
    outlined.blocks = vec![IrBlock {
        sources: Vec::new(),
        parameters: Vec::new(),
        instructions,
        terminator: IrTerminator::Return {
            value,
            drops: Vec::new(),
        },
        origins,
        parameter_roles: Vec::new(),
    }];
    for region in &mut outlined.analysis.regions {
        region.entry = IrBlockId(0);
    }
    Ok(Callback {
        function: outlined,
        target,
        captures,
    })
}
