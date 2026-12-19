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
//! each step's output against its phase. Today's lowering stays the path
//! that generates code, and `crate::ir::compare` checks the rewrites' output
//! against it.

mod attach;
mod complete;
mod expand;
mod order;
mod overlaps;
mod report;
mod represent;
mod storage;

pub(crate) use attach::attach;
pub(crate) use complete::complete;
pub(crate) use expand::expand;
#[cfg(test)]
pub(crate) use expand::{WaitSite, WaitSiteKind, wait_sites};
pub(crate) use order::order;
pub(crate) use overlaps::Groups;
pub(crate) use report::LoweringComparison;
pub(crate) use represent::represent;
pub(crate) use storage::Storages;

use super::builder::{ProgramSetup, function_overlap, lower_program_with};
use crate::ir::validate::{IrViolation, validate_function, validate_rewritten};
use crate::semantic::{
    CheckedBodyDisposition, CheckedProgram, FunctionId, ProgramAnalysis, SemanticCompilerFailure,
};
use crate::target::TargetLayout;
use crate::{IrFunction, IrPhase, IrProgram, LoweringFailure, OverlapLowering};

/// A program whose functions the rewrites produced, beside the functions
/// they could not: each of those is today's lowering of it, so that the
/// others still see its calls and estimates as today's lowering gives them.
pub(crate) struct Rewritten {
    pub(crate) program: IrProgram,
    /// Each physical function the rewrites stopped on, by name, and why.
    pub(crate) failures: Vec<(String, RewriteFailure)>,
    /// The position in `program` of each function that is today's lowering
    /// because a rewrite stopped, the function's and each helper's its
    /// lowering synthesized, with the place of that stop in `failures`.
    pub(crate) inherited: Vec<(usize, usize)>,
}

/// Takes every physical function of `checked` with a body from its analysis
/// phase to the run phase, as today's lowering would lower the program
/// under `overlap` for `target`. A function without a body, or whose body is
/// uninhabited, reads no statement and is lowered as today.
pub(crate) fn rewrite_checked(
    checked: &CheckedProgram,
    overlap: OverlapLowering,
    target: TargetLayout,
    roots: Option<&[FunctionId]>,
) -> Result<Rewritten, LoweringFailure> {
    let mut failures = Vec::new();
    let mut inherited = Vec::new();
    let program = lower_program_with(checked, overlap, target, roots, |setup| {
        let analysis = ProgramAnalysis::of(setup.data);
        let mut functions = Vec::with_capacity(setup.variants.len());
        // Helpers follow every source function, in the order of their
        // reservation.
        let helpers = setup.variants.len();
        for index in 0..setup.variants.len() {
            let function = setup.function(index)?;
            let statements = function.body.is_some()
                && !matches!(
                    function.body_disposition,
                    CheckedBodyDisposition::Uninhabited { .. }
                );
            if !statements {
                functions.push(setup.lower_function(index)?);
                continue;
            }
            // A rewrite that stops leaves no helper it synthesized, so that
            // today's lowering of the function numbers its own as it would.
            let synthesis = setup.context(index)?.synthesis;
            let checkpoint = synthesis.borrow().checkpoint();
            match rewrite_function(setup, &analysis, index) {
                Ok(rewritten) => functions.push(rewritten),
                Err(failure) => {
                    synthesis.borrow_mut().restore(checkpoint);
                    let first = synthesis.borrow().reserved();
                    let stop = failures.len();
                    failures.push((setup.symbols[index].clone(), failure));
                    functions.push(setup.lower_function(index)?);
                    let last = synthesis.borrow().reserved();
                    inherited.extend(
                        std::iter::once(index)
                            .chain((first..last).map(|helper| helpers + helper))
                            .map(|position| (position, stop)),
                    );
                }
            }
        }
        Ok(functions)
    })?;
    Ok(Rewritten {
        program,
        failures,
        inherited,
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
    let overlap = function_overlap(checked, symbol, &context, setup.overlap);
    let permissions = setup.permissions(checked);
    let mut function = analysis.build(checked).map_err(RewriteFailure::Build)?;
    validated(&function)?;
    attach(&mut function)?;
    validated(&function)?;
    let storages = Storages::of(&function, checked);
    let mut layout = expand(&mut function, checked, &storages, &context, overlap, permissions)?;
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
        overlap,
        &groups,
        index,
        symbol,
    )?;
    // Representing and completing are one step: the loop split the first
    // leaves is resolved by the second.
    validated(&function)?;
    order(&mut function, &layout)?;
    function.overlaps = groups.select(&function, &layout.guards, &context, symbol);
    validated(&function)?;
    Ok(function)
}

/// Checks each outlined chunk against its phase, and the chunks outlined
/// from it.
fn validated_chunks(chunks: &[expand::Outlined]) -> Result<(), RewriteFailure> {
    for chunk in chunks {
        validated(&chunk.function)?;
        validated_chunks(&chunk.layout.chunks)?;
    }
    Ok(())
}

/// Why a rewrite stopped. Each is a compiler defect, never a source verdict.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RewriteFailure {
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
    /// A step met a construct the rewrites do not handle yet.
    Unsupported(&'static str),
    /// A lowering the rewrite shares with today's lowering refused.
    Lowering(crate::LoweringFailure),
}

impl RewriteFailure {
    /// The failure of a step that met a shape its input phase does not
    /// have, where it is called.
    #[track_caller]
    pub(crate) fn malformed() -> Self {
        Self::Malformed(std::panic::Location::caller())
    }
}

impl std::fmt::Display for RewriteFailure {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Phase { expected, found } => {
                write!(formatter, "a step that reads {expected:?} was given {found:?}")
            }
            Self::Invalid { phase, violation } => {
                write!(formatter, "the {phase:?} phase breaks {violation:?}")
            }
            Self::Build(failure) => write!(formatter, "the analysis phase was not built: {failure:?}"),
            Self::Malformed(at) => write!(
                formatter,
                "a step met a shape its phase does not have at {}:{}",
                at.file(),
                at.line()
            ),
            Self::Unsupported(construct) => write!(formatter, "unsupported: {construct}"),
            Self::Lowering(failure) => write!(formatter, "a shared lowering refused: {failure:?}"),
        }
    }
}

/// Refuses a function that is not in the phase a step reads.
fn expect_phase(function: &IrFunction, expected: IrPhase) -> Result<(), RewriteFailure> {
    if function.phase == expected {
        Ok(())
    } else {
        Err(RewriteFailure::Phase {
            expected,
            found: function.phase,
        })
    }
}

/// Checks a step's output against the phase it is in.
pub(crate) fn validated(function: &IrFunction) -> Result<(), RewriteFailure> {
    let result = if function.phase == IrPhase::Run {
        validate_rewritten(function)
    } else {
        validate_function(function)
    };
    result.map_err(|violation| RewriteFailure::Invalid {
        phase: function.phase,
        violation,
    })
}

#[cfg(test)]
mod tests;
