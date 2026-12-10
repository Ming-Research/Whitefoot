//! The comparison of two run-phase programs built for the same checked
//! program: today's lowering and the rewrites from the analysis phase.
//!
//! Blocks and functions are compared by position, which the work estimate,
//! loop depths, call indices and the emitter all read. Values are compared
//! under one renumbering: each side is renumbered in definition order as the
//! numbering pass does ([`IrFunction::number_values`]), and the two
//! renumbered functions are then compared with the equality the IR derives.
//! A field the renumbering left alone keeps each side's own numbers, so a
//! missed field shows as a difference, never as a false equality. Both sides
//! went through the numbering pass when they were lowered, so the
//! renumbering only matters to a comparison of functions built otherwise.
//! A function is equal, or failed with its first difference.

use std::fmt::Debug;

use super::{IrBlock, IrDrop, IrFunction, IrProgram, IrTerminator};

/// Where two functions or programs first differ, with each side's text.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct IrDifference {
    pub(crate) place: String,
    pub(crate) old: String,
    pub(crate) new: String,
}

impl std::fmt::Display for IrDifference {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "{}: lowering gives {}, the rewrites give {}",
            self.place, self.old, self.new
        )
    }
}

/// How one function of the two sides compares.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum IrFunctionComparison {
    Equal,
    /// Different after the renumbering; the first difference.
    Failed(IrDifference),
}

/// How two programs compare: their own tables, and each function by position.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct IrProgramComparison {
    /// The first difference of the program tables or the function count.
    pub(crate) program: Option<IrDifference>,
    /// Each function present on both sides, by position, with its name on
    /// the lowering's side.
    pub(crate) functions: Vec<(String, IrFunctionComparison)>,
}

impl IrProgramComparison {
    /// The first failure: of the program tables, else of the first function.
    #[cfg(test)]
    pub(crate) fn failure(&self) -> Option<(Option<&str>, &IrDifference)> {
        if let Some(difference) = &self.program {
            return Some((None, difference));
        }
        self.functions
            .iter()
            .find_map(|(name, comparison)| match comparison {
                IrFunctionComparison::Failed(difference) => Some((Some(name.as_str()), difference)),
                IrFunctionComparison::Equal => None,
            })
    }
}

/// Compares the lowering's program `old` with the rewrites' program `new`.
pub(crate) fn compare_programs(old: &IrProgram, new: &IrProgram) -> IrProgramComparison {
    let program = program_difference(old, new);
    let functions = old
        .functions
        .iter()
        .zip(&new.functions)
        .map(|(old, new)| (old.name.clone(), compare_functions(old, new)))
        .collect();
    IrProgramComparison { program, functions }
}

/// Compares one function of each side.
pub(crate) fn compare_functions(old: &IrFunction, new: &IrFunction) -> IrFunctionComparison {
    let old = canonical(old);
    let new = canonical(new);
    if old == new {
        return IrFunctionComparison::Equal;
    }
    IrFunctionComparison::Failed(first_difference(&old, &new).unwrap_or_else(|| IrDifference {
        place: "function".to_owned(),
        old: "unequal".to_owned(),
        new: "unequal".to_owned(),
    }))
}

fn program_difference(old: &IrProgram, new: &IrProgram) -> Option<IrDifference> {
    fn field<T: Debug + PartialEq>(name: &str, old: &T, new: &T) -> Option<IrDifference> {
        (old != new).then(|| IrDifference {
            place: format!("program {name}"),
            old: format!("{old:?}"),
            new: format!("{new:?}"),
        })
    }
    field(
        "nominal ceilings",
        &old.nominal_ceilings,
        &new.nominal_ceilings,
    )
    .or_else(|| field("nominals", &old.nominals, &new.nominals))
    .or_else(|| field("elements", &old.elements, &new.elements))
    .or_else(|| field("constants", &old.constants, &new.constants))
    .or_else(|| field("actualization", &old.actualization, &new.actualization))
    .or_else(|| {
        field(
            "sequential compute refusal",
            &old.sequential_compute_refusal,
            &new.sequential_compute_refusal,
        )
    })
    .or_else(|| {
        field(
            "recursion budget",
            &old.recursion_budget,
            &new.recursion_budget,
        )
    })
    .or_else(|| {
        let names = |program: &IrProgram| {
            program
                .functions
                .iter()
                .map(|function| function.name.clone())
                .collect::<Vec<_>>()
        };
        (old.functions.len() != new.functions.len())
            .then(|| field("functions", &names(old), &names(new)))
            .flatten()
    })
}

/// The function renumbered in definition order, as the numbering pass
/// leaves every lowered function ([`IrFunction::number_values`]), without
/// the run phase's instruction sources and their nodes, which only the
/// rewrites give.
fn canonical(function: &IrFunction) -> IrFunction {
    let mut renumbered = function.clone();
    renumbered.number_values();
    if renumbered.phase == super::IrPhase::Run {
        renumbered.analysis.nodes.clear();
        for block in &mut renumbered.blocks {
            block.sources.clear();
        }
    }
    renumbered
}

fn differ<T: Debug + PartialEq>(
    place: impl FnOnce() -> String,
    old: &T,
    new: &T,
) -> Option<IrDifference> {
    (old != new).then(|| IrDifference {
        place: place(),
        old: format!("{old:?}"),
        new: format!("{new:?}"),
    })
}

fn sequence_difference<T: Debug + PartialEq>(
    place: &str,
    old: &[T],
    new: &[T],
) -> Option<IrDifference> {
    old.iter()
        .zip(new)
        .enumerate()
        .find_map(|(index, (old, new))| differ(|| format!("{place} {index}"), old, new))
        .or_else(|| differ(|| format!("{place} count"), &old.len(), &new.len()))
}

fn drops_difference(place: &str, old: &[IrDrop], new: &[IrDrop]) -> Option<IrDifference> {
    sequence_difference(place, old, new)
}

fn terminator_difference(
    place: &str,
    old: &IrTerminator,
    new: &IrTerminator,
) -> Option<IrDifference> {
    match (old, new) {
        (
            IrTerminator::Jump {
                target: old_target,
                arguments: old_arguments,
                drops: old_drops,
            },
            IrTerminator::Jump {
                target: new_target,
                arguments: new_arguments,
                drops: new_drops,
            },
        ) => differ(|| format!("{place} target"), old_target, new_target)
            .or_else(|| {
                sequence_difference(&format!("{place} argument"), old_arguments, new_arguments)
            })
            .or_else(|| drops_difference(&format!("{place} drop"), old_drops, new_drops)),
        (
            IrTerminator::Return {
                value: old_value,
                drops: old_drops,
            },
            IrTerminator::Return {
                value: new_value,
                drops: new_drops,
            },
        ) => differ(|| format!("{place} value"), old_value, new_value)
            .or_else(|| drops_difference(&format!("{place} drop"), old_drops, new_drops)),
        _ => differ(|| place.to_owned(), old, new),
    }
}

fn block_difference(index: usize, old: &IrBlock, new: &IrBlock) -> Option<IrDifference> {
    let place = format!("block {index}");
    sequence_difference(
        &format!("{place} parameter"),
        &old.parameters,
        &new.parameters,
    )
    .or_else(|| {
        sequence_difference(
            &format!("{place} instruction"),
            &old.instructions,
            &new.instructions,
        )
    })
    .or_else(|| {
        terminator_difference(
            &format!("{place} terminator"),
            &old.terminator,
            &new.terminator,
        )
    })
    .or_else(|| sequence_difference(&format!("{place} origin"), &old.origins, &new.origins))
    .or_else(|| {
        sequence_difference(
            &format!("{place} parameter role"),
            &old.parameter_roles,
            &new.parameter_roles,
        )
    })
}

/// The first difference of two canonical functions: signature fields, then
/// block by block, then the value-indexed tables and the value types; `None`
/// when they are equal.
fn first_difference(old: &IrFunction, new: &IrFunction) -> Option<IrDifference> {
    differ(|| "name".to_owned(), &old.name, &new.name)
        .or_else(|| differ(|| "phase".to_owned(), &old.phase, &new.phase))
        .or_else(|| sequence_difference("parameter", &old.parameters, &new.parameters))
        .or_else(|| differ(|| "result".to_owned(), &old.result, &new.result))
        .or_else(|| differ(|| "waits".to_owned(), &old.waits, &new.waits))
        .or_else(|| differ(|| "synthesis".to_owned(), &old.synthesis, &new.synthesis))
        .or_else(|| {
            differ(
                || "source signature".to_owned(),
                &old.source_signature,
                &new.source_signature,
            )
        })
        .or_else(|| {
            old.blocks
                .iter()
                .zip(&new.blocks)
                .enumerate()
                .find_map(|(index, (old, new))| block_difference(index, old, new))
        })
        .or_else(|| {
            differ(
                || "block count".to_owned(),
                &old.blocks.len(),
                &new.blocks.len(),
            )
        })
        .or_else(|| {
            sequence_difference(
                "read-only reference parameter",
                &old.readonly_reference_parameters,
                &new.readonly_reference_parameters,
            )
        })
        .or_else(|| {
            sequence_difference(
                "whole-read reference parameter",
                &old.whole_read_reference_parameters,
                &new.whole_read_reference_parameters,
            )
        })
        .or_else(|| {
            sequence_difference(
                "whole-write reference parameter",
                &old.whole_write_reference_parameters,
                &new.whole_write_reference_parameters,
            )
        })
        .or_else(|| {
            sequence_difference(
                "box-keeping reference parameter",
                &old.box_keeping_reference_parameters,
                &new.box_keeping_reference_parameters,
            )
        })
        .or_else(|| sequence_difference("source call", &old.source_calls, &new.source_calls))
        .or_else(|| sequence_difference("lock ledger line", &old.lock_ledger, &new.lock_ledger))
        .or_else(|| sequence_difference("counted range", &old.counted_ranges, &new.counted_ranges))
        .or_else(|| sequence_difference("overlap", &old.overlaps, &new.overlaps))
        .or_else(|| {
            differ(
                || "analysis tables".to_owned(),
                &old.analysis,
                &new.analysis,
            )
        })
        .or_else(|| sequence_difference("value type", &old.values, &new.values))
        .or_else(|| {
            (old != new).then(|| IrDifference {
                place: "function".to_owned(),
                old: format!("{old:?}"),
                new: format!("{new:?}"),
            })
        })
}

#[cfg(test)]
mod tests;
