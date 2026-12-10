//! Overlap groups [PAR-1]: which permitted calls of a run-phase body are
//! handed out together, selected as today's lowering selects them
//! ([`select_overlaps`]) from the block and value each call it records lands
//! in.

use std::collections::{HashMap, HashSet};

use super::Storages;
use crate::lowering::builder::{LoweringContext, OverlapInputs, select_overlaps};
use crate::semantic::{BindingId, CheckedExpression, CheckedFunction, CheckedStatement, FunctionPermissions};
use crate::{IrFunction, IrOverlap, NodePath, OverlapLowering};

/// What the groups of a function and of the chunks outlined from it are
/// selected from, apart from each body's calls.
pub(crate) struct Groups<'a> {
    overlap: OverlapLowering,
    permissions: Option<&'a FunctionPermissions>,
    /// The call occurrences today's lowering records where their call lands.
    recorded: HashSet<&'a NodePath>,
    /// The permission sites an implicit context await precedes.
    awaited: &'a HashSet<NodePath>,
    /// The bindings kept in slots, which end a group at their call.
    slots: &'a HashSet<BindingId>,
}

impl<'a> Groups<'a> {
    /// The groups of `checked`'s bodies under `overlap` and `permissions`,
    /// whose roots keep their contents as `storages` says, with `awaited` the
    /// permission sites an await precedes.
    pub(crate) fn of(
        checked: &'a CheckedFunction,
        storages: &'a Storages,
        overlap: OverlapLowering,
        permissions: Option<&'a FunctionPermissions>,
        awaited: &'a HashSet<NodePath>,
    ) -> Self {
        let mut recorded = HashSet::new();
        if let Some(body) = checked.body.as_deref() {
            record(body, &mut recorded);
        }
        Self {
            overlap,
            permissions,
            recorded,
            awaited,
            slots: storages.slots(),
        }
    }

    /// The groups of `function`, a run-phase body of the checked function,
    /// whose source function is `symbol`, noting each narrowing in
    /// `context`'s ledger.
    pub(crate) fn select(&self, function: &IrFunction, context: &LoweringContext<'_>, symbol: &str) -> Vec<IrOverlap> {
        // The block and value of each recorded call, a guard function's call
        // by the conditional call it stands for, found by the call
        // instruction's source: an index for this one selection, since the
        // active checker names a permission's sites by their source paths.
        let call_results = function
            .sourced_calls()
            .into_iter()
            .filter(|(_, _, path)| self.recorded.contains(path))
            .map(|(block, result, path)| (path.clone(), (block, result)))
            .collect::<HashMap<_, _>>();
        select_overlaps(&OverlapInputs {
            overlap: self.overlap,
            permissions: self.permissions,
            awaited_sites: self.awaited,
            call_results: &call_results,
            addressed_bindings: self.slots,
            synthesis: context.synthesis,
            function_name: symbol,
        })
    }
}

/// The call occurrences of `statements` that today's lowering records where
/// the call lands: the call a `let`, a destructuring `let` or an expression
/// statement evaluates, and the call a `match` dispatches on.
fn record<'a>(statements: &'a [CheckedStatement], recorded: &mut HashSet<&'a NodePath>) {
    for statement in statements {
        match statement {
            CheckedStatement::Let {
                value: CheckedExpression::UserCall { call, .. },
                ..
            }
            | CheckedStatement::DestructuringLet {
                value: CheckedExpression::UserCall { call, .. },
                ..
            }
            | CheckedStatement::Evaluate {
                value: CheckedExpression::UserCall { call, .. },
                ..
            }
            | CheckedStatement::Match {
                scrutinee: CheckedExpression::UserCall { call, .. },
                ..
            }
            | CheckedStatement::ValueMatchLet {
                scrutinee: CheckedExpression::UserCall { call, .. },
                ..
            } => {
                recorded.insert(call);
            }
            _ => {}
        }
        match statement {
            CheckedStatement::Match { arms, .. } | CheckedStatement::ValueMatchLet { arms, .. } => {
                for arm in arms {
                    record(&arm.body, recorded);
                }
            }
            CheckedStatement::Loop { body, .. }
            | CheckedStatement::CountedRange { body, .. }
            | CheckedStatement::Atomic { body, .. } => record(body, recorded),
            _ => {}
        }
    }
}
