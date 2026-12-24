//! The active checker's permission verdicts, handed to the new checker's
//! permission recording beside the new verdicts, for the compiler's tests.
//!
//! Where a test records, the concrete inventory's group takes the spelling
//! of each node its functions' analysis phases name, each separation
//! certificate's verdict [RANGE-5] and each adjacent pair's and counted
//! loop's permission [PAR-1, PAR-2], each by the README's KEY, and each
//! statement's own footprint. Nothing here runs otherwise, and nothing here
//! changes a verdict.

use std::collections::HashMap;

use super::super::kernel::permission::recording::{
    self, Key, OldVerdict, Spelling, module_of, node_key,
};
use super::super::model::{CheckedFunction, CheckedLoopId, CheckedStatement};
use super::super::permission::own_footprints::own_footprints;
use super::super::permission::{PermissionMetadata, PermissionSignature};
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
        recording::spell(|node| self.spelling(node));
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
                    });
                }
            }
        }
        recording::record_old(verdicts);
    }

    /// Records each adjacent pair's and counted loop's permission, each run,
    /// and each statement's own footprint.
    pub(super) fn record_permission_verdicts(
        &self,
        functions: &[CheckedFunction],
        signatures: &[PermissionSignature],
        permission: &PermissionMetadata,
    ) {
        if !recording::active() {
            return;
        }
        let mut verdicts = Vec::new();
        for (function, permissions) in functions.iter().zip(&permission.functions) {
            for pair in &permissions.pairs {
                verdicts.push(OldVerdict {
                    key: self.key(function, &pair.first.statement, "PAR-1"),
                    granted: pair.verdict.is_eligible(),
                });
            }
            for counted in &permissions.loops {
                verdicts.push(OldVerdict {
                    key: self.key(function, &counted.statement, "PAR-2"),
                    granted: counted.verdict.is_permitted(),
                });
            }
        }
        recording::record_old(verdicts);
        recording::record_old_runs(
            functions
                .iter()
                .zip(&permission.functions)
                .map(|(function, permissions)| {
                    let runs = permissions
                        .runs
                        .iter()
                        .map(|run| run.sites.iter().map(|site| site.statement.clone()).collect())
                        .collect();
                    (function.id.0, runs)
                })
                .collect(),
        );
        recording::record_footprints(
            functions
                .iter()
                .map(|function| (function.id.0, own_footprints(function, signatures)))
                .collect(),
        );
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
