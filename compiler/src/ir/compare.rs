//! The comparison of two run-phase programs built for the same checked
//! program: today's lowering and the rewrites from the analysis phase.
//!
//! Blocks and functions are compared by position, which the work estimate,
//! loop depths, call indices and the emitter all read. Values are compared
//! under one renumbering: each side is renumbered in definition order
//! (function parameters, then each block in index order, its parameters and
//! then its instruction results), a value used but never defined takes the
//! next number at its first use, and the two renumbered functions are then
//! compared with the equality the IR derives. A field the renumbering left
//! alone keeps each side's own numbers, so a missed field shows as a
//! difference, never as a false equality.
//!
//! A normalization ([`IrNormalization`]) removes one deliberate difference of
//! the rewrite design from both sides before the equality. A function is
//! equal, equal under the normalizations it needed, or failed with the first
//! difference left after every normalization.

// The driver's comparison of each lowered program reads this module; until
// the rewrites it compares are built, only its tests do.
#![cfg_attr(not(test), allow(dead_code))]

use std::fmt::Debug;

use super::{
    IrBlock, IrDrop, IrFunction, IrInstruction, IrOperation, IrProgram, IrTerminator, IrType,
    IrValueId, IrWorkEstimate,
};

/// One deliberate difference between the two sides, removed from both before
/// the equality. Each is defined, with its cause, in
/// `research/investigations/lowering-rewrites/DESIGN.md`.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum IrNormalization {
    /// Value ids that no parameter or instruction defines and nothing uses,
    /// with their types. The rewrites never renumber (#451, section 4.1), so the ids
    /// of the analysis phase's contents and proof instructions stay behind as
    /// slots; the backend walks every slot's type, so the count is recorded.
    UndefinedValueSlots,
}

impl IrNormalization {
    /// Every admitted normalization.
    pub(crate) const ALL: [Self; 1] = [Self::UndefinedValueSlots];
}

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
    /// Equal once these normalizations, each needed, are applied.
    EqualUnder(Vec<IrNormalization>),
    /// Still different after every normalization; the first difference.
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
    pub(crate) fn failure(&self) -> Option<(Option<&str>, &IrDifference)> {
        if let Some(difference) = &self.program {
            return Some((None, difference));
        }
        self.functions
            .iter()
            .find_map(|(name, comparison)| match comparison {
                IrFunctionComparison::Failed(difference) => Some((Some(name.as_str()), difference)),
                IrFunctionComparison::Equal | IrFunctionComparison::EqualUnder(_) => None,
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
    if canonical(old, &[]) == canonical(new, &[]) {
        return IrFunctionComparison::Equal;
    }
    let all = IrNormalization::ALL;
    let old_all = canonical(old, &all);
    let new_all = canonical(new, &all);
    if old_all != new_all {
        return IrFunctionComparison::Failed(first_difference(&old_all, &new_all).unwrap_or_else(
            || IrDifference {
                place: "function".to_owned(),
                old: "unequal".to_owned(),
                new: "unequal".to_owned(),
            },
        ));
    }
    let needed = all
        .iter()
        .copied()
        .filter(|normalization| {
            let others: Vec<IrNormalization> = all
                .iter()
                .copied()
                .filter(|other| other != normalization)
                .collect();
            canonical(old, &others) != canonical(new, &others)
        })
        .collect();
    IrFunctionComparison::EqualUnder(needed)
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

/// The renumbering of one function's values: old id to new id.
struct Renumbering {
    map: Vec<Option<IrValueId>>,
    /// The old id of each new id, in new order.
    order: Vec<IrValueId>,
}

impl Renumbering {
    fn number(&mut self, old: IrValueId) {
        let index = old.index();
        if self.map.len() <= index {
            self.map.resize(index + 1, None);
        }
        if self.map[index].is_none() {
            let next = IrValueId(u32::try_from(self.order.len()).unwrap_or(u32::MAX));
            self.map[index] = Some(next);
            self.order.push(old);
        }
    }

    fn get(&self, old: IrValueId) -> IrValueId {
        self.map.get(old.index()).copied().flatten().unwrap_or(old)
    }
}

/// Every value id an instruction defines.
fn instruction_results(instruction: &IrInstruction) -> Vec<IrValueId> {
    match instruction {
        IrInstruction::Define { result, .. } => vec![*result],
        IrInstruction::Analysis(analysis) => analysis.results(),
        IrInstruction::IndexedMark { .. }
        | IrInstruction::StoreSlice { .. }
        | IrInstruction::Store { .. }
        | IrInstruction::Drops(_) => Vec::new(),
    }
}

/// The value ids a loop split's work estimate names, which are no operands.
fn estimate_values(estimate: &IrWorkEstimate, values: &mut Vec<IrValueId>) {
    match estimate {
        IrWorkEstimate::Constant(_) => {}
        IrWorkEstimate::Value(value)
        | IrWorkEstimate::Length(value)
        | IrWorkEstimate::BoxArrayLength(value) => values.push(*value),
        IrWorkEstimate::Sum(terms) => {
            for term in terms {
                estimate_values(term, values);
            }
        }
        IrWorkEstimate::Product(left, right) | IrWorkEstimate::Difference(left, right) => {
            estimate_values(left, values);
            estimate_values(right, values);
        }
        IrWorkEstimate::Quotient(term, _) => estimate_values(term, values),
    }
}

fn remap_estimate(estimate: &mut IrWorkEstimate, remap: &impl Fn(IrValueId) -> IrValueId) {
    match estimate {
        IrWorkEstimate::Constant(_) => {}
        IrWorkEstimate::Value(value)
        | IrWorkEstimate::Length(value)
        | IrWorkEstimate::BoxArrayLength(value) => *value = remap(*value),
        IrWorkEstimate::Sum(terms) => {
            for term in terms {
                remap_estimate(term, remap);
            }
        }
        IrWorkEstimate::Product(left, right) | IrWorkEstimate::Difference(left, right) => {
            remap_estimate(left, remap);
            remap_estimate(right, remap);
        }
        IrWorkEstimate::Quotient(term, _) => remap_estimate(term, remap),
    }
}

/// The value ids an instruction reads, its loop-split estimate included.
fn instruction_uses(instruction: &IrInstruction) -> Vec<IrValueId> {
    let mut uses = instruction.operands();
    if let IrInstruction::Define {
        operation: IrOperation::LoopSplit {
            work: Some(work), ..
        },
        ..
    } = instruction
    {
        estimate_values(work, &mut uses);
    }
    uses
}

/// The value ids the function's tables name, in a fixed order.
fn table_values(function: &IrFunction) -> Vec<IrValueId> {
    let mut values = Vec::new();
    values.extend(&function.readonly_reference_parameters);
    values.extend(&function.whole_read_reference_parameters);
    values.extend(&function.whole_write_reference_parameters);
    values.extend(&function.box_keeping_reference_parameters);
    values.extend(function.source_calls.iter().map(|call| call.result));
    for range in &function.counted_ranges {
        values.push(range.lower);
        values.push(range.upper);
    }
    for overlap in &function.overlaps {
        values.extend(&overlap.members);
    }
    values
}

impl IrFunction {
    /// Renumbers every value of the function through `remap`: parameters,
    /// block parameters, definitions, operands, terminators, the loop-split
    /// estimate and every value-indexed table. The `values` table is left to
    /// the caller.
    pub(crate) fn remap_values(&mut self, remap: impl Fn(IrValueId) -> IrValueId) {
        for (value, _) in &mut self.parameters {
            *value = remap(*value);
        }
        for list in [
            &mut self.readonly_reference_parameters,
            &mut self.whole_read_reference_parameters,
            &mut self.whole_write_reference_parameters,
            &mut self.box_keeping_reference_parameters,
        ] {
            for value in list {
                *value = remap(*value);
            }
        }
        for call in &mut self.source_calls {
            call.result = remap(call.result);
        }
        for range in &mut self.counted_ranges {
            range.lower = remap(range.lower);
            range.upper = remap(range.upper);
        }
        for overlap in &mut self.overlaps {
            for member in &mut overlap.members {
                *member = remap(*member);
            }
        }
        for block in &mut self.blocks {
            remap_block(block, &remap);
        }
    }
}

fn remap_block(block: &mut IrBlock, remap: &impl Fn(IrValueId) -> IrValueId) {
    for (value, _) in &mut block.parameters {
        *value = remap(*value);
    }
    for instruction in &mut block.instructions {
        instruction.remap_operands(remap);
        match instruction {
            IrInstruction::Define {
                result, operation, ..
            } => {
                *result = remap(*result);
                if let IrOperation::LoopSplit {
                    work: Some(work), ..
                } = operation
                {
                    remap_estimate(work, remap);
                }
            }
            IrInstruction::Analysis(_)
            | IrInstruction::IndexedMark { .. }
            | IrInstruction::StoreSlice { .. }
            | IrInstruction::Store { .. }
            | IrInstruction::Drops(_) => {}
        }
    }
    block.terminator.remap_operands(remap);
}

/// The function renumbered in definition order, with `normalizations`
/// applied. An analysis instruction keeps its own result ids: no run-phase
/// function holds one, and the equality then shows it.
fn canonical(function: &IrFunction, normalizations: &[IrNormalization]) -> IrFunction {
    let mut numbering = Renumbering {
        map: Vec::new(),
        order: Vec::new(),
    };
    for (value, _) in &function.parameters {
        numbering.number(*value);
    }
    for block in &function.blocks {
        for (value, _) in &block.parameters {
            numbering.number(*value);
        }
        for instruction in &block.instructions {
            for result in instruction_results(instruction) {
                numbering.number(result);
            }
        }
    }
    for block in &function.blocks {
        for instruction in &block.instructions {
            for value in instruction_uses(instruction) {
                numbering.number(value);
            }
        }
        for value in block.terminator.operands() {
            numbering.number(value);
        }
    }
    for value in table_values(function) {
        numbering.number(value);
    }
    let mut values: Vec<IrType> = numbering
        .order
        .iter()
        .map(|old| {
            function
                .values
                .get(old.index())
                .copied()
                .unwrap_or(IrType::Unit)
        })
        .collect();
    if !normalizations.contains(&IrNormalization::UndefinedValueSlots) {
        // A slot nothing defines or uses has no position of its own: the
        // renumbering cannot place it, so its type is compared as one of a
        // multiset, after every numbered value.
        let mut slots: Vec<IrType> = function
            .values
            .iter()
            .enumerate()
            .filter(|(index, _)| numbering.map.get(*index).copied().flatten().is_none())
            .map(|(_, ty)| *ty)
            .collect();
        slots.sort_by_cached_key(|ty| format!("{ty:?}"));
        values.extend(slots);
    }
    let mut renumbered = function.clone();
    renumbered.remap_values(|value| numbering.get(value));
    renumbered.values = values;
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
