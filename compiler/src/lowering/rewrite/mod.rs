//! The rewrites that take one function's analysis phase to the run phase the
//! backend reads, in place, one phase at a time (#451, conclusion 4.5).
//!
//! Attaching erases the proof instructions ([`attach`]). Each root's storage
//! is then chosen from the attached phase ([`storage`]), once for the
//! function and everything outlined from it. The later steps expand the
//! lowerings that read statement structure into placeholders, give every
//! root that storage and every type its target form, complete the
//! range splits, splitting each loop whose frame fits and putting the others
//! back, and put the blocks in the order the backend's estimates read. The validator checks
//! each step's output against its phase in a build with debug assertions.
//! The program the compiler emits is these rewrites' output.

mod attach;
mod complete;
mod expand;
mod order;
mod overlaps;
mod represent;
mod storage;

pub(crate) use attach::attach;
pub(crate) use complete::complete;
#[cfg(test)]
pub(crate) use expand::WaitSite;
pub(crate) use expand::expand;
pub(crate) use expand::{WaitSiteKind, wait_sites};
pub(crate) use order::order;
pub(crate) use overlaps::Groups;
pub(crate) use represent::represent;
pub(crate) use storage::Storages;

use super::builder::{ProgramSetup, lower_program_with};
use crate::ir::validate::{
    IrViolation, validate_function, validate_rewritten, validate_sequential_calls,
    validate_unnamed_parameters,
};
use crate::semantic::{
    CheckedBodyDisposition, CheckedProgram, FunctionId, ProgramAnalysis, SemanticCompilerFailure,
};
use crate::target::TargetLayout;
use crate::{IrFunction, IrPhase, IrProgram, LoweringFailure, OverlapLowering};

/// Takes every physical function of `checked` with a body from its analysis
/// phase to the run phase, under `overlap` for `target`: the program the
/// compiler emits. A function without a body, or whose body is uninhabited,
/// reads no statement: it is a compiler-owned body, an external
/// declaration or an unreachable stub, built by the program setup. A step
/// that stops is a [`LoweringFailure::Rewrite`] naming the physical
/// function, but a refusal of a lowering a step shares with the setup keeps
/// its own failure.
pub(crate) fn rewrite_checked(
    checked: &CheckedProgram,
    overlap: OverlapLowering,
    target: TargetLayout,
    roots: Option<&[FunctionId]>,
) -> Result<IrProgram, LoweringFailure> {
    lower_program_with(checked, overlap, target, roots, |setup| {
        let analysis = ProgramAnalysis::of(setup.data);
        let mut functions = Vec::with_capacity(setup.variants.len());
        for index in 0..setup.variants.len() {
            let function = setup.function(index)?;
            let statements = function.body.is_some()
                && !matches!(
                    function.body_disposition,
                    CheckedBodyDisposition::Uninhabited
                );
            if !statements {
                functions.push(setup.lower_function(index)?);
                continue;
            }
            let rewritten = rewrite_function(setup, &analysis, index)
                .map_err(|failure| failure.of_function(index))?;
            functions.push(rewritten);
        }
        Ok(functions)
    })
}

/// The rewrites of physical function `index`, each step's output checked
/// against its phase.
fn rewrite_function(
    setup: &ProgramSetup<'_>,
    analysis: &ProgramAnalysis<'_>,
    index: usize,
) -> Result<IrFunction, RewriteFailure> {
    let checked = setup.function(index).map_err(RewriteFailure::Lowering)?;
    let context = setup.context(index).map_err(RewriteFailure::Lowering)?;
    let symbol = &setup.symbols[index];
    let overlap = setup.overlap;
    let permissions = setup.permissions(checked);
    let mut function = analysis
        .build(checked)
        .map_err(|failure| RewriteFailure::Stop(RewriteStop::Build(failure)))?;
    validated(&function)?;
    attach(&mut function)?;
    validated(&function)?;
    let storages = Storages::of(&function, checked);
    let mut layout = expand(
        &mut function,
        checked,
        &storages,
        &context,
        overlap,
        permissions,
    )?;
    // Each loop the expanding step outlined is built once, whether
    // completing splits it or puts its blocks back.
    #[cfg(test)]
    {
        context.synthesis.borrow_mut().candidate_constructions += outlined(&layout.chunks);
    }
    validated(&function)?;
    validated_chunks(&layout.chunks)?;
    for callback in &layout.callbacks {
        validated(&callback.function)?;
    }
    let awaited = std::mem::take(&mut layout.awaited);
    let groups = Groups::of(checked, &storages, overlap, permissions, &awaited);
    let (splits, helpers) = represent(
        &mut function,
        &mut layout,
        checked,
        &storages,
        &context,
        index,
        symbol,
        None,
    )?;
    let chunks = std::mem::take(&mut layout.chunks);
    complete(
        &mut function,
        &mut layout,
        chunks,
        splits,
        helpers,
        checked,
        &storages,
        &context,
        &groups,
        index,
        symbol,
    )?;
    // Representing and completing are one step: the loop split the first
    // leaves is resolved by the second.
    validated(&function)?;
    order(&mut function, &layout)?;
    function.overlaps = groups.select(&function, &context, symbol);
    validated(&function)?;
    Ok(function)
}

/// How many loops `chunks` outlined, those nested in them included.
#[cfg(test)]
fn outlined(chunks: &[expand::Outlined]) -> usize {
    chunks
        .iter()
        .map(|chunk| 1 + outlined(&chunk.layout.chunks))
        .sum()
}

/// Checks each outlined chunk against its phase, and the chunks outlined
/// from it, in a build with debug assertions.
fn validated_chunks(chunks: &[expand::Outlined]) -> Result<(), RewriteFailure> {
    if !cfg!(debug_assertions) {
        return Ok(());
    }
    for chunk in chunks {
        validated(&chunk.function)?;
        validated_chunks(&chunk.layout.chunks)?;
    }
    Ok(())
}

/// Why a rewrite step stopped, apart from a refusal of a lowering it shares
/// with the program setup. None is a source verdict: `Unsupported` is a
/// capability the compiler has not implemented, and the others a defect of
/// the compiler.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RewriteStop {
    /// A step was given a function in another phase than the one it reads.
    Phase {
        /// The phase the step reads.
        expected: IrPhase,
        /// The phase the function was in.
        found: IrPhase,
    },
    /// A step's output broke an invariant of the phase it produced.
    Invalid {
        /// The phase the step produced.
        phase: IrPhase,
        /// The invariant broken and where.
        violation: IrViolation,
    },
    /// A function's analysis phase could not be built, for the reason the
    /// builder gave.
    Build(SemanticCompilerFailure),
    /// A step met a shape its input phase does not have, at the place in
    /// the rewrites that met it.
    Malformed(&'static std::panic::Location<'static>),
    /// A runtime wait or ledger entry lost its originating source coordinate.
    MissingSourceLocation(&'static str),
    /// A step met a construct the rewrites do not handle yet.
    Unsupported(&'static str),
}

/// Why a rewrite stopped.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RewriteFailure {
    /// A step stopped for a reason of its own.
    Stop(RewriteStop),
    /// A lowering the rewrite shares with the program setup refused.
    Lowering(crate::LoweringFailure),
}

impl RewriteFailure {
    /// The failure of a step that met a shape its input phase does not
    /// have, where it is called.
    #[track_caller]
    pub(crate) fn malformed() -> Self {
        Self::Stop(RewriteStop::Malformed(std::panic::Location::caller()))
    }

    pub(crate) fn missing_source_location(site: &'static str) -> Self {
        Self::Stop(RewriteStop::MissingSourceLocation(site))
    }

    /// The failure of a step that met `construct`, which the rewrites do
    /// not handle yet.
    pub(crate) fn unsupported(construct: &'static str) -> Self {
        Self::Stop(RewriteStop::Unsupported(construct))
    }

    /// The lowering failure of the rewrite of physical function `index`
    /// stopping: a step's own stop names the function, and a shared
    /// lowering's refusal stays as it refused.
    pub(crate) fn of_function(self, index: usize) -> LoweringFailure {
        match self {
            Self::Stop(stop) => LoweringFailure::Rewrite {
                function: u32::try_from(index).unwrap_or(u32::MAX),
                stop,
            },
            Self::Lowering(inner) => inner,
        }
    }
}

/// Refuses a function that is not in the phase a step reads.
fn expect_phase(function: &IrFunction, expected: IrPhase) -> Result<(), RewriteFailure> {
    if function.phase == expected {
        Ok(())
    } else {
        Err(RewriteFailure::Stop(RewriteStop::Phase {
            expected,
            found: function.phase,
        }))
    }
}

/// Checks a step's output against the phase it is in, in a build with debug
/// assertions, as the analysis phase is checked when the checker builds it.
pub(crate) fn validated(function: &IrFunction) -> Result<(), RewriteFailure> {
    if !cfg!(debug_assertions) {
        return Ok(());
    }
    let result = if function.phase == IrPhase::Run {
        validate_rewritten(function)
    } else {
        validate_function(function)
    };
    result.map_err(|violation| {
        RewriteFailure::Stop(RewriteStop::Invalid {
            phase: function.phase,
            violation,
        })
    })
}

/// Check sequential calls after numbering in every build. Debug builds
/// also check that no reference parameter omitted from the row is used.
pub(crate) fn validated_uses(function: &IrFunction) -> Result<(), RewriteFailure> {
    let invalid = |violation| {
        RewriteFailure::Stop(RewriteStop::Invalid {
            phase: function.phase,
            violation,
        })
    };
    validate_sequential_calls(function).map_err(invalid)?;
    if cfg!(debug_assertions) {
        validate_unnamed_parameters(function).map_err(invalid)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests;
