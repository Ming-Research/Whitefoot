//! The active checker's permission verdicts, handed to the new checker's
//! permission recording beside the new verdicts, for the compiler's tests.
//!
//! Where a test records, the concrete inventory's group takes the spelling
//! of each node its functions' analysis phases name, each separation
//! certificate's verdict [RANGE-5] and each adjacent pair's and counted
//! loop's permission [PAR-1, PAR-2], each by the README's KEY, and each
//! statement's own footprint. Nothing here runs otherwise, and nothing here
//! changes a verdict.

use std::collections::{BTreeMap, HashMap};

use super::super::kernel::permission::recording::{
    self, Key, OldVerdict, Spelling, module_of, node_key,
};
use super::super::loop_permission::LoopVerdict;
use super::super::model::{CheckedExpression, CheckedFunction, CheckedLoopId, CheckedStatement};
use super::super::permission::own_footprints::own_footprints;
use super::super::overlap::storage::CalleeBoundary;
use super::super::permission::{PermissionMetadata, PermissionSite, PermissionVerdict};
use super::super::range_judgment::{RangeIssue, RangeJudgment};
use super::Checker;
use crate::NodePath;

impl Checker<'_, '_> {
    /// Spells the concrete group's nodes and records each separation
    /// certificate's verdict.
    pub(super) fn record_apart_verdicts(&self, functions: &[CheckedFunction], ranges: &[RangeJudgment]) {
        if !recording::active() {
            return;
        }
        self.spell_permission_nodes();
        let mut verdicts = Vec::new();
        for (function, judged) in functions.iter().zip(ranges) {
            let loops = counted_loops(function.body.as_deref().unwrap_or_default());
            for (id, range) in &function.range_facts.loops {
                let (Some(apart), Some(node)) = (&range.apart, loops.get(id)) else {
                    continue;
                };
                let rejects = judged
                    .issues
                    .iter()
                    .any(|issue| matches!(issue, RangeIssue::Apart { node, .. } if *node == apart.node));
                let holds = judged.certified.iter().any(|certified| certified.id == *id);
                if rejects || holds {
                    verdicts.push(OldVerdict {
                        key: self.key(function, node, "PAR-3"),
                        granted: holds && !rejects,
                        denial: String::new(),
                    });
                }
            }
        }
        recording::record_old(verdicts);
    }

    /// Spells the nodes of this thread's group.
    pub(super) fn spell_permission_nodes(&self) {
        recording::spell(|node| self.spelling(node));
    }

    /// Records each adjacent pair's and counted loop's permission, each run,
    /// and each statement's own footprint.
    pub(super) fn record_permission_verdicts(
        &self,
        functions: &[CheckedFunction],
        signatures: &[CalleeBoundary],
        permission: &PermissionMetadata,
    ) {
        if !recording::active() {
            return;
        }
        let mut verdicts = Vec::new();
        let mut runs = BTreeMap::new();
        for (function, permissions) in functions.iter().zip(&permission.functions) {
            let acting = acting_calls(function.body.as_deref().unwrap_or_default());
            let statement = |site: &PermissionSite| acting.get(&site.statement).unwrap_or(&site.statement).clone();
            runs.insert(
                function.id.0,
                permissions.runs.iter().map(|run| run.sites.iter().map(statement).collect()).collect(),
            );
            for pair in &permissions.pairs {
                verdicts.push(self.pair_verdict(function, &statement(&pair.first), &pair.verdict));
            }
            for (first, verdict) in &permissions.unreported {
                verdicts.push(self.pair_verdict(function, first, verdict));
            }
            for counted in &permissions.loops {
                verdicts.push(OldVerdict {
                    key: self.key(function, &counted.statement, "PAR-2"),
                    granted: counted.verdict.is_permitted(),
                    denial: match &counted.verdict {
                        LoopVerdict::PermittedEligible => String::new(),
                        LoopVerdict::Denied(denial) => denial_kind(&format!("{denial:?}")),
                    },
                });
            }
        }
        recording::record_old(verdicts);
        recording::record_old_runs(runs);
        recording::record_footprints(
            functions
                .iter()
                .map(|function| (function.id.0, own_footprints(function, signatures)))
                .collect(),
        );
    }

    fn pair_verdict(&self, function: &CheckedFunction, first: &NodePath, verdict: &PermissionVerdict) -> OldVerdict {
        OldVerdict {
            key: self.key(function, first, "PAR-1"),
            granted: verdict.is_eligible(),
            denial: match verdict {
                PermissionVerdict::PermittedEligible => String::new(),
                PermissionVerdict::Denied(denial) => denial_kind(&format!("{denial:?}")),
            },
        }
    }

    fn key(&self, function: &CheckedFunction, node: &NodePath, role: &'static str) -> Key {
        Key {
            module: self.spelling(node).map(|spelling| spelling.module).unwrap_or_default(),
            function: function.name.clone(),
            node: node_key(node),
            role,
            n: 0,
        }
    }

    /// A node's module source and its text with its line, as the active
    /// checker's range diagnostics spell an access.
    fn spelling(&self, node: &NodePath) -> Option<Spelling> {
        let tree = &self.types.declarations.tree;
        let text = tree.path_spelling(node).ok()?;
        let text = text.split_whitespace().collect::<Vec<_>>().join(" ");
        let (display_path, line) = tree.source_line(node).ok()?;
        Some(Spelling {
            module: module_of(&display_path),
            text: format!("`{text}` (line {line})"),
        })
    }
}

/// The variant a denial's `shown` form names, with the statement form where it
/// names one.
fn denial_kind(shown: &str) -> String {
    let kind = shown.split([' ', '{']).next().unwrap_or_default();
    match shown.split_once("form: \"").and_then(|(_, form)| form.split('"').next()) {
        Some(form) => format!("{kind}, {form}"),
        None => kind.to_owned(),
    }
}

/// Each counted loop's `for_stmt` by its id, at any depth.
fn counted_loops(statements: &[CheckedStatement]) -> HashMap<CheckedLoopId, NodePath> {
    let mut loops = HashMap::new();
    let mut pending = statements.iter().collect::<Vec<_>>();
    while let Some(statement) = pending.pop() {
        match statement {
            CheckedStatement::CountedRange { id, node_path, body, .. } => {
                loops.insert(*id, node_path.clone());
                pending.extend(body);
            }
            CheckedStatement::Loop { body, .. } | CheckedStatement::Atomic { body, .. } => pending.extend(body),
            CheckedStatement::Match { arms, .. } | CheckedStatement::ValueMatchLet { arms, .. } => {
                pending.extend(arms.iter().flat_map(|arm| &arm.body));
            }
            _ => {}
        }
    }
    loops
}

/// The branch that the active checker names by a call, by that call: the one
/// the branch dispatches on, or the only statement of its arms.
fn acting_calls(statements: &[CheckedStatement]) -> HashMap<NodePath, NodePath> {
    let mut acting = HashMap::new();
    let mut pending = statements.iter().collect::<Vec<_>>();
    while let Some(statement) = pending.pop() {
        match statement {
            CheckedStatement::Loop { body, .. }
            | CheckedStatement::Atomic { body, .. }
            | CheckedStatement::CountedRange { body, .. } => pending.extend(body),
            CheckedStatement::ValueMatchLet { arms, .. } => pending.extend(arms.iter().flat_map(|arm| &arm.body)),
            CheckedStatement::Match { node_path, scrutinee, arms, .. } => {
                let within = arms.iter().flat_map(|arm| &arm.body).collect::<Vec<_>>();
                if let CheckedExpression::UserCall { call, .. } = scrutinee {
                    acting.insert(call.clone(), node_path.clone());
                } else if let [
                    CheckedStatement::Evaluate { node_path: only, value: CheckedExpression::UserCall { call, .. } }
                    | CheckedStatement::DropExpression { node_path: only, value: CheckedExpression::UserCall { call, .. }, .. },
                ] = within.as_slice()
                {
                    // Alone in its block, that statement is of no pair or run.
                    acting.insert(only.clone(), node_path.clone());
                    acting.insert(call.clone(), node_path.clone());
                }
                pending.extend(within);
            }
            _ => {}
        }
    }
    acting
}
