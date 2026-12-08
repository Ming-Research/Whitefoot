//! The comparison report of one program: how the rewrites' output compares
//! with today's lowering, one line for each function and a line of totals.
//! It goes with the comparison once the rewrites generate the code (#527).

use std::collections::{BTreeMap, HashMap};

use super::Rewritten;
use crate::ir::compare::{IrFunctionComparison, IrNormalization, compare_programs};
use crate::{IrProgram, LoweringFailure};

/// How the rewrites of one program compare with today's lowering of it.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct LoweringComparison {
    /// A line for the program's own tables when they differ, one line for
    /// each function by position, and a last line of totals.
    pub(crate) lines: Vec<String>,
    /// The first line that reports a difference or a function not
    /// rewritten, which a build that does not report the comparison stops
    /// at.
    pub(crate) disagreement: Option<String>,
}

impl LoweringComparison {
    /// Compares `rewritten`, the rewrites of a program, with `lowered`,
    /// today's lowering of the same program.
    pub(crate) fn of(rewritten: Result<Rewritten, LoweringFailure>, lowered: &IrProgram) -> Self {
        let rewritten = match rewritten {
            Ok(rewritten) => rewritten,
            Err(failure) => {
                let line = format!("program: not rewritten: {failure:?}");
                return Self {
                    disagreement: Some(line.clone()),
                    lines: vec![line],
                };
            }
        };
        let comparison = compare_programs(lowered, &rewritten.program);
        let inherited: HashMap<usize, usize> = rewritten.inherited.iter().copied().collect();
        let mut lines = Vec::with_capacity(comparison.functions.len() + 2);
        let mut disagreement = None;
        if let Some(difference) = &comparison.program {
            let line = format!("program: failed: {difference}");
            disagreement = Some(line.clone());
            lines.push(line);
        }
        let (mut equal, mut normalized, mut failed, mut unported) =
            (0_usize, 0_usize, 0_usize, 0_usize);
        let mut needed = BTreeMap::<IrNormalization, usize>::new();
        for (position, (name, result)) in comparison.functions.iter().enumerate() {
            let agrees = matches!(
                (inherited.get(&position), result),
                (None, IrFunctionComparison::Equal | IrFunctionComparison::EqualUnder(_))
            );
            lines.push(match (inherited.get(&position), result) {
                (Some(&stop), _) => {
                    unported += 1;
                    match &rewritten.failures[stop] {
                        (stopped, failure) if stopped == name => {
                            format!("{name}: not rewritten: {failure}")
                        }
                        (stopped, _) => format!("{name}: not rewritten: a helper of {stopped}"),
                    }
                }
                (None, IrFunctionComparison::Equal) => {
                    equal += 1;
                    format!("{name}: equal")
                }
                (None, IrFunctionComparison::EqualUnder(normalizations)) => {
                    normalized += 1;
                    for normalization in normalizations {
                        *needed.entry(*normalization).or_default() += 1;
                    }
                    format!("{name}: equal under {normalizations:?}")
                }
                (None, IrFunctionComparison::Failed(difference)) => {
                    failed += 1;
                    format!("{name}: failed: {difference}")
                }
            });
            if !agrees && disagreement.is_none() {
                disagreement = lines.last().cloned();
            }
        }
        lines.push(format!(
            "totals: {} functions, {equal} equal, {normalized} equal under normalizations {needed:?}, {failed} failed, {unported} not rewritten{}",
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
