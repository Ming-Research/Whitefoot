//! The comparison report of one program: how the rewrites' output, which the
//! compiler emits, compares with today's lowering, one line for each
//! function and a line of totals. It goes with today's lowering (#527).

use crate::IrProgram;
use crate::ir::compare::{IrFunctionComparison, compare_programs};

/// How the rewrites of one program compare with today's lowering of it.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct LoweringComparison {
    /// A line for the program's own tables when they differ, one line for
    /// each function by position, and a last line of totals.
    pub(crate) lines: Vec<String>,
    /// The first line that reports a difference, which a build that does
    /// not report the comparison stops at.
    pub(crate) disagreement: Option<String>,
}

impl LoweringComparison {
    /// Compares `rewritten`, the rewrites of a program, with `lowered`,
    /// today's lowering of the same program.
    pub(crate) fn of(rewritten: &IrProgram, lowered: &IrProgram) -> Self {
        let comparison = compare_programs(lowered, rewritten);
        let mut lines = Vec::with_capacity(comparison.functions.len() + 2);
        let mut disagreement = None;
        if let Some(difference) = &comparison.program {
            let line = format!("program: failed: {difference}");
            disagreement = Some(line.clone());
            lines.push(line);
        }
        let (mut equal, mut failed) = (0_usize, 0_usize);
        for (name, result) in &comparison.functions {
            lines.push(match result {
                IrFunctionComparison::Equal => {
                    equal += 1;
                    format!("{name}: equal")
                }
                IrFunctionComparison::Failed(difference) => {
                    failed += 1;
                    format!("{name}: failed: {difference}")
                }
            });
            if matches!(result, IrFunctionComparison::Failed(_)) && disagreement.is_none() {
                disagreement = lines.last().cloned();
            }
        }
        lines.push(format!(
            "totals: {} functions, {equal} equal, {failed} failed{}",
            comparison.functions.len(),
            if comparison.program.is_some() {
                ", program tables failed"
            } else {
                ""
            }
        ));
        Self { lines, disagreement }
    }
}
