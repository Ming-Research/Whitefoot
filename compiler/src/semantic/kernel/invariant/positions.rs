//! [INV-2, REL-3] the limit on carried invariants, judged at each position
//! that owes or gives a type's invariants: a parameter and a result of a
//! function whose body the build checks, a call of a function whose
//! definition the build supplies, a formation of a value and an atomic
//! statement's hold of a state. It is judged for every such function before
//! its fact sources are formed, since they list the invariants.
//!
//! The parameters and the results are asked first, then the body's
//! constructs in the order the analysis phase reaches them, and the first
//! type over the limit is the function's refusal. A construction a `const`
//! item writes is in no function; `judge_constant_limit` judges it.

use std::sync::Arc;

use super::boundary::listed_results;
use super::limit::{CarriedSet, Excess};
use crate::NodePath;
use crate::ir::{IrAnalysisInstruction, IrFunction, IrInstruction, IrType};
use crate::semantic::analysis_form::AnalysisInputs;
use crate::semantic::kernel::state::Types;
use crate::semantic::model::{CheckedFunction, CheckedMode, CheckedType};

/// A type over the limit at a position of a function.
#[derive(Clone, Debug)]
pub(crate) struct OverLimit {
    pub(crate) site: LimitSite,
    /// The type at the position.
    pub(crate) carrying: CheckedType,
    pub(crate) set: Arc<CarriedSet>,
}

impl OverLimit {
    pub(crate) fn excess(&self) -> Option<&Excess> {
        match &*self.set {
            CarriedSet::Over(excess) => Some(excess),
            CarriedSet::Within(_) => None,
        }
    }
}

/// The node a refusal is reported at.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum LimitSite {
    /// The written type of the parameter declared at this node.
    Parameter(NodePath),
    /// The written type of a result, this node.
    Result(NodePath),
    /// The call, the formation or the atomic statement's target at this node.
    Construct(NodePath),
}

/// The first position of `function`, whose analysis phase is `form`, whose
/// type carries an invariant on more paths than the limit allows.
pub(crate) fn over_limit(
    function: &CheckedFunction,
    form: &IrFunction,
    inputs: &AnalysisInputs<'_>,
) -> Option<OverLimit> {
    let types = Types {
        nominals: inputs.nominals,
        elements: inputs.elements,
        derived_consts: inputs.derived_consts,
        constants: inputs.constants,
    };
    let judge = |carrying: CheckedType, site: LimitSite| -> Option<OverLimit> {
        let set = inputs.contracts.carried(carrying, types);
        matches!(*set, CarriedSet::Over(_)).then_some(OverLimit { site, carrying, set })
    };
    if !(inputs.names.supplied)(function.id) {
        for parameter in &function.parameters {
            if matches!(parameter.mode, CheckedMode::Own | CheckedMode::Reference)
                && let Some(over) = judge(parameter.ty, LimitSite::Parameter(parameter.node_path.clone()))
            {
                return Some(over);
            }
        }
        let results = listed_results(types, function.result).unwrap_or_else(|| vec![function.result]);
        for (result, node) in results.into_iter().zip(&function.result_nodes) {
            if let Some(over) = judge(result, LimitSite::Result(node.clone())) {
                return Some(over);
            }
        }
    }
    for block in &form.blocks {
        for (instruction, origin) in block.instructions.iter().zip(&block.origins) {
            let IrInstruction::Analysis(instruction) = instruction else {
                continue;
            };
            let positions = match instruction {
                IrAnalysisInstruction::Construct { nominal, .. } => {
                    let formed = CheckedType::Nominal(*nominal);
                    // Each result of a list is a position of its own.
                    listed_results(types, formed).map_or_else(|| vec![formed], |_| Vec::new())
                }
                IrAnalysisInstruction::Hold { new_content, .. } => match form.values.get(new_content.index()) {
                    Some(IrType::Checked(ty)) => form.analysis.types.get(ty.index()).copied().into_iter().collect(),
                    _ => Vec::new(),
                },
                IrAnalysisInstruction::Call { call, .. } | IrAnalysisInstruction::ContextStart { call, .. }
                    if (inputs.names.supplied)(call.callee) =>
                {
                    inputs
                        .callees
                        .get(call.callee.0 as usize)
                        .into_iter()
                        .flat_map(|row| row.parameter_types.iter().zip(&row.parameter_modes))
                        .filter(|(_, mode)| matches!(mode, CheckedMode::Own | CheckedMode::Reference))
                        .map(|(ty, _)| *ty)
                        .collect()
                }
                _ => continue,
            };
            for ty in positions {
                let Some(node) = form.analysis.nodes.get(origin.node.index()) else {
                    continue;
                };
                if let Some(over) = judge(ty, LimitSite::Construct(node.clone())) {
                    return Some(over);
                }
            }
        }
    }
    None
}
