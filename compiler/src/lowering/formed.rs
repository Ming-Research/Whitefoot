//! TEMPORARY (#1844): which formed addresses anything uses, and whether each
//! used address below a reference parameter has an entry in the function's row.

use super::{IrFunction, IrInstruction, IrOperation, IrTerminator, IrType, IrValueId};
use std::collections::{HashMap, HashSet};
use std::sync::{LazyLock, Mutex};

/// Parameters, by source function name and position, that the row names.
pub(crate) static ROWS: LazyLock<Mutex<HashMap<String, HashSet<usize>>>> = LazyLock::new(Default::default);

fn forms(operation: &IrOperation) -> bool {
    matches!(
        operation,
        IrOperation::ProjectAddress { .. }
            | IrOperation::SliceFromRun { .. }
            | IrOperation::SliceRange { .. }
            | IrOperation::SliceAddress { .. }
            | IrOperation::AddressOf { .. }
            | IrOperation::PagedPage { .. }
            | IrOperation::SegmentSlice { .. }
            | IrOperation::SegmentsAll { .. }
    )
}

fn loads(operation: &IrOperation) -> bool {
    match operation {
        IrOperation::ProjectAddress { projection, .. } => matches!(
            projection,
            super::IrPlaceStep::BoxReferent { .. } | super::IrPlaceStep::RunElement { .. }
        ),
        IrOperation::SliceFromRun { .. }
        | IrOperation::PagedPage { .. }
        | IrOperation::SegmentSlice { .. }
        | IrOperation::SegmentsAll { .. } => true,
        _ => false,
    }
}

fn addressed(ty: Option<&IrType>) -> bool {
    matches!(ty, Some(IrType::Address(_) | IrType::Range { .. } | IrType::Run { .. }))
}

/// The boxes whose array length a work estimate loads.
fn estimated(work: &super::IrWorkEstimate, set: &mut HashSet<IrValueId>) {
    match work {
        super::IrWorkEstimate::Constant(_)
        | super::IrWorkEstimate::Value(_)
        | super::IrWorkEstimate::Length(_) => {}
        super::IrWorkEstimate::BoxArrayLength(value) => {
            set.insert(*value);
        }
        super::IrWorkEstimate::Sum(parts) => parts.iter().for_each(|part| estimated(part, set)),
        super::IrWorkEstimate::Product(left, right) | super::IrWorkEstimate::Difference(left, right) => {
            estimated(left, set);
            estimated(right, set);
        }
        super::IrWorkEstimate::Quotient(value, _) => estimated(value, set),
    }
}

/// A range reference's captured extent, apart from its address.
fn extent(value: IrValueId) -> IrValueId {
    IrValueId(value.0 | 1 << 31)
}

pub(super) fn judge(functions: &mut [IrFunction]) {
    let mut needed: Vec<HashSet<IrValueId>> = vec![HashSet::new(); functions.len()];
    loop {
        let mut changed = false;
        for at in 0..functions.len() {
            let function = &functions[at];
            let mut set = std::mem::take(&mut needed[at]);
            let before = set.len();
            for block in function.blocks.iter().rev() {
                match &block.terminator {
                    IrTerminator::Jump { target, arguments, drops } => {
                        let parameters = &function.blocks[target.index()].parameters;
                        for ((parameter, _), argument) in parameters.iter().zip(arguments) {
                            if set.contains(&extent(*parameter)) {
                                set.insert(extent(*argument));
                            }
                            if set.contains(parameter) || !addressed(function.values.get(argument.index())) {
                                set.insert(*argument);
                            }
                        }
                        let _ = drops;
                        let operands = block.terminator.operands();
                        set.extend(&operands[arguments.len()..]);
                    }
                    other => set.extend(other.operands()),
                }
                for instruction in block.instructions.iter().rev() {
                    let IrInstruction::Define { result, operation, .. } = instruction else {
                        set.extend(instruction.operands());
                        continue;
                    };
                    let pass = |callee: u32, first: usize, arguments: &[IrValueId], set: &mut HashSet<IrValueId>| {
                        let own;
                        let target = callee as usize;
                        let uses = if target == at {
                            own = set.clone();
                            &own
                        } else {
                            &needed[target]
                        };
                        for (index, argument) in arguments.iter().enumerate() {
                            let used = functions[target]
                                .parameters
                                .get(first + index)
                                .is_none_or(|(value, _)| uses.contains(value));
                            if functions[target]
                                .parameters
                                .get(first + index)
                                .is_some_and(|(value, _)| uses.contains(&extent(*value)))
                            {
                                set.insert(extent(*argument));
                            }
                            let known = !functions[target].blocks.is_empty();
                            if used || !known || !addressed(function.values.get(argument.index())) {
                                set.insert(*argument);
                            }
                        }
                    };
                    match operation {
                        IrOperation::Call { function: callee, arguments } => pass(*callee, 0, arguments, &mut set),
                        IrOperation::LoopSplit { splitter, chunk, captures, work, .. } => {
                            pass(*chunk, 3, captures, &mut set);
                            pass(*splitter, 3, captures, &mut set);
                            if let Some(work) = work {
                                estimated(work, &mut set);
                            }
                            set.extend(&operation.operands()[..3]);
                        }
                        // The extent a range reference captured.
                        IrOperation::SliceMeasure { slice } => {
                            set.insert(extent(*slice));
                        }
                        IrOperation::SliceRange { start, end, .. } if !set.contains(result) => {
                            set.extend([*start, *end]);
                        }
                        _ if forms(operation) && !set.contains(result) && !set.contains(&extent(*result)) => {}
                        _ => set.extend(operation.operands()),
                    }
                }
            }
            changed |= set.len() != before;
            needed[at] = set;
        }
        if !changed {
            break;
        }
    }
    let rows = ROWS.lock().expect("rows");
    for (function, set) in functions.iter_mut().zip(&needed) {
        if let Some(row) = rows.get(&function.name) {
            for (index, (value, ty)) in function.parameters.iter().enumerate() {
                if addressed(Some(ty)) {
                    let used = set.contains(value);
                    if std::env::var_os("WF_FORMED").is_some() {
                        eprintln!("WFN param used={used} row={} {}#{index}", row.contains(&index), function.name);
                    }
                }
            }
        }
        let mut unused = Vec::new();
        for block in &function.blocks {
            for instruction in &block.instructions {
                if let IrInstruction::Define { result, operation, .. } = instruction
                    && loads(operation)
                {
                    let used = set.contains(result) || set.contains(&extent(*result));
                    if std::env::var_os("WF_FORMED").is_some() {
                        eprintln!("WFN load used={used} {} {result:?}", function.name);
                    }
                    if !used {
                        unused.push(*result);
                    }
                }
            }
        }
        function.unused_formations = unused;
    }
}
