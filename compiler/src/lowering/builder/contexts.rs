//! [WAIT-3] a spawn statement, lowered to a started context over a
//! synthesized wrapper, and the joins it owes.
//!
//! The wrapper takes the call's arguments as parameters and makes the one
//! call. For an expression statement it releases the result exactly as the
//! statement would have [OWN-1], and the activation joins every such context
//! before each of its exits. For a `let` it returns the result, which the
//! context constructs in a slot of the starting frame, and the binding is
//! defined by an await the checker's plan places before the binding's first
//! use or its block's end [WAIT-3]. The checker admitted the start only for
//! value parameters, so nothing the wrapper holds is borrowed from its
//! starter. The starting block evaluates the arguments where the statement
//! stands, which is where their moves and copies take effect, and hands the
//! values to the start; the wrapper runs later, in its own context.

use crate::semantic::{CheckedExpression, CheckedProjectedDrop, CheckedStatement};
use crate::{
    IrConstant, IrOperation, IrTerminator, IrType, IrValueId, LoweringFailure, NodePath,
    SourceDescription,
};

use super::IrBuilder;

/// The permission site of `statement`, which names it when its entry awaits a
/// bound context. Matches use their scrutinee or guarded call's occurrence
/// as their permission site, since they have no statement node of their own.
pub(in crate::lowering) fn permission_site(statement: &CheckedStatement) -> Option<&NodePath> {
    match statement {
        CheckedStatement::Let { node_path, .. }
        | CheckedStatement::DestructuringLet { node_path, .. }
        | CheckedStatement::PropagateLet { node_path, .. }
        | CheckedStatement::Set { node_path, .. }
        | CheckedStatement::Evaluate { node_path, .. }
        | CheckedStatement::DropExpression { node_path, .. }
        | CheckedStatement::Return { node_path, .. }
        | CheckedStatement::ValueMatchLet { node_path, .. }
        | CheckedStatement::Give { node_path, .. }
        | CheckedStatement::Loop { node_path, .. }
        | CheckedStatement::CountedRange { node_path, .. }
        | CheckedStatement::Break { node_path, .. }
        | CheckedStatement::Continue { node_path, .. }
        | CheckedStatement::Atomic { node_path, .. } => Some(node_path),
        CheckedStatement::Proof(proof) => Some(&proof.node_path),
        CheckedStatement::Match {
            scrutinee: CheckedExpression::UserCall { call, .. },
            ..
        } => Some(call),
        CheckedStatement::Match { .. } => {
            crate::semantic::permission::conditional_call(statement).map(|call| call.site)
        }
    }
}

/// Synthesizes the wrapper a context started over a call of physical
/// function `function` runs, with one parameter of each of `types`, filed
/// among `parent`'s helpers, and gives its ordinal. With `drops` the wrapper
/// releases the call's result and returns unit; without, it returns the
/// result.
pub(in crate::lowering) fn context_wrapper<'program>(
    context: super::LoweringContext<'program>,
    parent: &'program str,
    function: u32,
    types: &[IrType],
    drops: Option<&[CheckedProjectedDrop]>,
) -> Result<u32, LoweringFailure> {
    let result = *context
        .function_results
        .get(function as usize)
        .ok_or(LoweringFailure::InvalidCheckedProgram)?;
    let wrapper_result = if drops.is_some() {
        IrType::Unit
    } else {
        result
    };
    let mut wrapper = IrBuilder::new(context, wrapper_result)?;
    let parameters = types
        .iter()
        .map(|ty| wrapper.new_parameter(*ty))
        .collect::<Result<Vec<IrValueId>, _>>()?;
    let returned = wrapper.define(
        result,
        IrOperation::Call {
            function,
            arguments: parameters,
        },
    )?;
    let value = match drops {
        Some(drops) => {
            let mut lowered = Vec::with_capacity(drops.len());
            for drop in drops {
                lowered.push(wrapper.lower_projected_drop(returned, drop)?);
            }
            wrapper.append_drops(lowered)?;
            wrapper.define(IrType::Unit, IrOperation::Constant(IrConstant::Unit))?
        }
        None => returned,
    };
    wrapper.terminate(IrTerminator::Return {
        value,
        drops: Vec::new(),
    })?;
    let (ordinal, name) = context.synthesis.borrow_mut().reserve(parent)?;
    let mut function = wrapper.finish(context_symbol(&name), Vec::new(), None)?;
    function.name = context_symbol(&name);
    // The wrapper makes the waiting call, so it is a waiting function
    // itself [WAIT-1] and lowers to a resumable frame like its callee.
    function.waits = true;
    context.synthesis.borrow_mut().file(ordinal, function)?;
    Ok(ordinal)
}

/// What the join of every context before the exit `exit` says it waits
/// for: the exit and the unbound spawn sites of the activation [WAIT-3].
pub(in crate::lowering) fn join_description(
    context_starts: &[NodePath],
    context_awaits: &[(NodePath, Option<u32>)],
    wait_report_sources: &std::collections::HashMap<NodePath, SourceDescription>,
    exit: &NodePath,
) -> SourceDescription {
    let mut starts = context_starts
        .iter()
        .filter(|start| !context_awaits.iter().any(|(bound, _)| bound == *start))
        .collect::<Vec<_>>();
    starts.sort_by(|left, right| left.components().cmp(right.components()));
    let starts = starts
        .into_iter()
        .filter_map(|start| wait_report_sources.get(start).cloned())
        .collect::<Vec<_>>();
    let site = wait_report_sources
        .get(exit)
        .cloned()
        .unwrap_or_else(|| SourceDescription::literal("<unknown site>"));
    let mut description = SourceDescription::literal("waits at ");
    description.append(&site);
    description.push_text(
        " to join contexts (implicit join before leaving this activation; spawn sites in this activation: ",
    );
    if starts.is_empty() {
        description.push_text("source unavailable");
    }
    for (index, start) in starts.iter().enumerate() {
        if index != 0 {
            description.push_text(", ");
        }
        description.append(start);
    }
    description.push_text(")");
    description
}

/// What the await of the bound spawn at `statement` says it waits for.
pub(in crate::lowering) fn await_site(
    wait_report_sources: &std::collections::HashMap<NodePath, SourceDescription>,
    statement: &NodePath,
) -> SourceDescription {
    wait_report_sources
        .get(statement)
        .cloned()
        .unwrap_or_else(|| {
            SourceDescription::literal("waits to join a spawned context (source unavailable)")
        })
}

/// The wrapper's symbol stem. `wf_` precedes it and FORM-3 starts no IDENT
/// with an underscore, so no source function can collide with it.
fn context_symbol(name: &str) -> String {
    format!("_ctx_start_{name}")
}
