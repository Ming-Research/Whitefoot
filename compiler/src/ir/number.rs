//! Numbering: the last pass of a program's lowering gives each function's
//! values the ids of their definition order, and drops the ids nothing
//! defines or uses.
//!
//! The backend reads value ids as they stand: it makes frame slots in id
//! order, orders a split part's parameters by id, and walks the type of every
//! id the values table holds. Before this pass an id was whatever the step
//! that made the value allocated, and a pass that removed a definition left
//! its id behind with its type. After it, a function's ids are its
//! parameters, then each block in index order, its parameters and then its
//! instruction results, numbered from zero; a value used but defined nowhere
//! takes the next id at its first use; and the values table holds exactly
//! those ids.

use super::{IrBlock, IrFunction, IrInstruction, IrOperation, IrType, IrValueId, IrWorkEstimate};

impl IrFunction {
    /// Renumbers the function's values in definition order and drops every
    /// id nothing defines or uses from the values table.
    pub(crate) fn number_values(&mut self) {
        let mut numbering = Numbering::default();
        for (value, _) in &self.parameters {
            numbering.number(*value);
        }
        for block in &self.blocks {
            for (value, _) in &block.parameters {
                numbering.number(*value);
            }
            for instruction in &block.instructions {
                for result in instruction_results(instruction) {
                    numbering.number(result);
                }
            }
        }
        for block in &self.blocks {
            for instruction in &block.instructions {
                for value in instruction_uses(instruction) {
                    numbering.number(value);
                }
            }
            for value in block.terminator.operands() {
                numbering.number(value);
            }
        }
        for value in table_values(self) {
            numbering.number(value);
        }
        let values = numbering
            .order
            .iter()
            .map(|old| {
                self.values
                    .get(old.index())
                    .copied()
                    .unwrap_or(IrType::Unit)
            })
            .collect();
        self.remap_values(|value| numbering.get(value));
        self.values = values;
    }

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
            &mut self.unnamed_reference_parameters,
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
        for call in &mut self.sequential_calls {
            *call = remap(*call);
        }
        for block in &mut self.blocks {
            remap_block(block, &remap);
        }
    }
}

/// The renumbering of one function's values: old id to new id.
#[derive(Default)]
struct Numbering {
    map: Vec<Option<IrValueId>>,
    /// The old id of each new id, in new order.
    order: Vec<IrValueId>,
}

impl Numbering {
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
pub(super) fn instruction_uses(instruction: &IrInstruction) -> Vec<IrValueId> {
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
    values.extend(&function.unnamed_reference_parameters);
    values.extend(function.source_calls.iter().map(|call| call.result));
    for range in &function.counted_ranges {
        values.push(range.lower);
        values.push(range.upper);
    }
    for overlap in &function.overlaps {
        values.extend(&overlap.members);
    }
    values.extend(&function.sequential_calls);
    values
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

#[cfg(test)]
mod tests;
