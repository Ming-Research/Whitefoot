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

use crate::semantic::{BindingId, CheckedExpression, CheckedProjectedDrop, CheckedStatement};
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

impl IrBuilder<'_> {
    /// Records the permission site of a statement whose entry just awaited a
    /// bound context ([`permission_site`]).
    pub(super) fn note_awaited_site(&mut self, statement: &CheckedStatement) {
        if let Some(site) = permission_site(statement) {
            self.awaited_sites.insert(site.clone());
        }
    }

    /// Whether the statement at `node_path` starts a context.
    pub(super) fn starts_context(&self, node_path: &NodePath) -> bool {
        self.context_starts.contains(node_path)
    }

    /// Before an exit of an activation that starts contexts, wait for them
    /// [WAIT-3]. Every return, propagated error and self transfer calls this.
    /// The plan awaits every bound context before any statement that may
    /// leave its block, so none is pending here; one that were would be
    /// awaited here rather than outlived by the frame its result lands in.
    pub(super) fn join_contexts(&mut self, exit: &NodePath) -> Result<(), LoweringFailure> {
        let pending = self
            .pending_contexts
            .iter()
            .map(|pending| (pending.start, pending.site.clone()))
            .collect::<Vec<_>>();
        for (start, site) in pending {
            let ty = self.bound_result_type(start)?;
            self.define(ty, IrOperation::ContextAwait { start, site })?;
        }
        if !self.context_starts.is_empty() {
            let site = join_description(
                &self.context_starts,
                &self.context_awaits,
                self.wait_report_sources,
                exit,
            );
            self.define(IrType::Unit, IrOperation::ContextJoin { site })?;
        }
        Ok(())
    }

    /// Awaits every bound context of the innermost block, started at or after
    /// `from` in the pending stack, whose plan joins it before the statement
    /// at `index`, and defines its binding [WAIT-3].
    pub(super) fn await_contexts_before(
        &mut self,
        from: usize,
        index: usize,
    ) -> Result<(), LoweringFailure> {
        let mut position = from;
        while position < self.pending_contexts.len() {
            let due = self.pending_contexts[position]
                .before
                .is_some_and(|before| before <= index);
            if !due {
                position += 1;
                continue;
            }
            let pending = self.pending_contexts.remove(position);
            self.await_context(pending)?;
        }
        Ok(())
    }

    /// At the block's normal end, awaits every context it still owns without
    /// touching contexts pending in an enclosing block [WAIT-3].
    pub(super) fn await_contexts_at_block_end(&mut self, from: usize) -> Result<(), LoweringFailure> {
        while self.pending_contexts.len() > from {
            let pending = self.pending_contexts.remove(from);
            self.await_context(pending)?;
        }
        Ok(())
    }

    fn await_context(&mut self, pending: PendingContext) -> Result<(), LoweringFailure> {
        let value = self.define(
            pending.result,
            IrOperation::ContextAwait {
                start: pending.start,
                site: pending.site,
            },
        )?;
        if self.bindings.insert(pending.binding, value).is_some() {
            return Err(LoweringFailure::InvalidCheckedProgram);
        }
        self.promote_binding_if_needed(pending.binding)
    }

    fn bound_result_type(&self, start: IrValueId) -> Result<IrType, LoweringFailure> {
        self.pending_contexts
            .iter()
            .find(|pending| pending.start == start)
            .map(|pending| pending.result)
            .ok_or(LoweringFailure::InvalidCheckedProgram)
    }

    /// Lowers one bound spawn at `index` of its block: its call's
    /// arguments here, the call in a wrapper that returns its result, and a
    /// pending await the plan places [WAIT-3].
    pub(super) fn start_bound_context(
        &mut self,
        node_path: &NodePath,
        binding: BindingId,
        expression: &CheckedExpression,
        index: usize,
    ) -> Result<(), LoweringFailure> {
        let before = self
            .context_awaits
            .iter()
            .find(|(statement, _)| statement == node_path)
            .map(|(_, before)| *before)
            .ok_or(LoweringFailure::InvalidCheckedProgram)?;
        let (start, result) = self.start_wrapped(expression, None)?;
        self.pending_contexts.push(PendingContext {
            binding,
            start,
            result,
            before: before.map(|before| index.saturating_add(before as usize)),
            site: await_site(self.wait_report_sources, node_path),
        });
        Ok(())
    }

    /// Lowers one context-starting statement: its call's arguments here, and
    /// the call with its release in a new wrapper the start names.
    pub(super) fn start_context(
        &mut self,
        expression: &CheckedExpression,
        drops: &[CheckedProjectedDrop],
    ) -> Result<(), LoweringFailure> {
        self.start_wrapped(expression, Some(drops)).map(|_| ())
    }

    /// Evaluates a started call's arguments where its statement stands and
    /// starts a context over a synthesized wrapper that makes the call. With
    /// `drops` the wrapper releases the result and returns unit; without, it
    /// returns the result, which the starting frame keeps. Returns the start
    /// and the wrapper's result type.
    fn start_wrapped(
        &mut self,
        expression: &CheckedExpression,
        drops: Option<&[CheckedProjectedDrop]>,
    ) -> Result<(IrValueId, IrType), LoweringFailure> {
        let CheckedExpression::UserCall {
            call, arguments, ..
        } = expression
        else {
            return Err(LoweringFailure::InvalidCheckedProgram);
        };
        let function = self
            .physical_calls
            .iter()
            .find_map(|(site, target)| (site == call).then_some(*target))
            .ok_or(LoweringFailure::InvalidCheckedProgram)?;
        let values = arguments
            .iter()
            .map(|argument| self.expression(argument))
            .collect::<Result<Vec<_>, _>>()?;
        let types = values
            .iter()
            .map(|value| self.value_type(*value))
            .collect::<Result<Vec<_>, _>>()?;
        let result = *self
            .function_results
            .get(function as usize)
            .ok_or(LoweringFailure::InvalidCheckedProgram)?;
        let ordinal = context_wrapper(
            self.context(),
            self.function_name,
            self.overlap,
            function,
            &types,
            drops,
        )?;

        let operation = if drops.is_some() {
            IrOperation::ContextStart {
                function: ordinal,
                arguments: values,
            }
        } else {
            IrOperation::ContextStartBound {
                function: ordinal,
                arguments: values,
            }
        };
        let start = self.define(IrType::Unit, operation)?;
        Ok((start, result))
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
    overlap: crate::OverlapLowering,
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
    let mut wrapper = IrBuilder::new(
        context,
        wrapper_result,
        std::collections::HashSet::new(),
        None,
        overlap,
        parent,
    )?;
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

/// [WAIT-3] one bound context started and not yet awaited.
pub(super) struct PendingContext {
    /// The binding its result defines.
    binding: BindingId,
    /// The start's value, which the await names.
    pub(super) start: IrValueId,
    /// The result's type.
    result: IrType,
    /// The index in its block of the statement it is awaited before, or
    /// `None` for the block's end.
    before: Option<usize>,
    /// Presentation retained independently of the join schedule.
    site: SourceDescription,
}

/// The wrapper's symbol stem. `wf_` precedes it and FORM-3 starts no IDENT
/// with an underscore, so no source function can collide with it.
fn context_symbol(name: &str) -> String {
    format!("_ctx_start_{name}")
}
