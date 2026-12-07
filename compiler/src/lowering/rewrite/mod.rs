//! The rewrites that take one function's analysis phase to the run phase the
//! backend reads, in place, one phase at a time (#451, conclusion 4.5).
//!
//! Attaching erases the proof instructions ([`attach`]). The later steps
//! expand the lowerings that read statement structure into placeholders,
//! give every root its storage and every type its target form, and put the
//! blocks in the order the backend's estimates read. The validator checks
//! each step's output against its phase. Today's lowering stays the path
//! that generates code, and `crate::ir::compare` checks the rewrites' output
//! against it.
#![cfg_attr(not(test), allow(dead_code, unused_imports))]

mod attach;

pub(crate) use attach::attach;

use crate::ir::validate::{IrViolation, validate_function, validate_rewritten};
use crate::{IrFunction, IrPhase};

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
