//! What the checker permits in each lowered function [PAR-1, PAR-2], with
//! the statements named as lowering names them, for the compiler's tests:
//! each pair and loop judged, granted or not, and how lowering splits each
//! loop granted.

use super::storage::CalleeBoundary;
use super::{IndexedReduction, LoopActualization, ProgramOverlap, Site, sites_by_node};
use crate::NodePath;
use crate::semantic::kernel::permission::{Accumulation, Permissions, Verdict};
use crate::semantic::model::{CheckedFunction, FunctionId};

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct PermissionTable {
    pub(crate) functions: Vec<FunctionPermissions>,
}

/// What is permitted in one function, in source order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct FunctionPermissions {
    pub(crate) function: String,
    pub(crate) pairs: Vec<JudgedPair>,
    pub(crate) runs: Vec<PermittedRun>,
    pub(crate) loops: Vec<JudgedLoop>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct JudgedPair {
    pub(crate) first: Site,
    pub(crate) second: Site,
    pub(crate) verdict: Verdict,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PermittedRun {
    pub(crate) sites: Vec<Site>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct JudgedLoop {
    pub(crate) statement: NodePath,
    pub(crate) verdict: Verdict,
    /// The row each accumulated cell is accumulated by [PAR-4].
    pub(crate) combines: Vec<&'static str>,
    pub(crate) actualization: Option<LoopActualization>,
    pub(crate) indexed: Vec<IndexedReduction>,
    /// As lowering is told them (`overlap::LoopOverlap::entered`).
    pub(crate) entered: Vec<NodePath>,
}

impl PermissionTable {
    pub(crate) fn of(
        functions: &[CheckedFunction],
        boundaries: &[CalleeBoundary],
        judged: impl Iterator<Item = (FunctionId, Permissions)>,
        overlap: &ProgramOverlap,
    ) -> Self {
        let functions = judged
            .map(|(id, permissions)| {
                let function = &functions[id.0 as usize];
                let sites = sites_by_node(function.body.as_deref().unwrap_or_default(), boundaries);
                let site = |node: &NodePath| {
                    sites
                        .get(node)
                        .cloned()
                        .unwrap_or_else(|| panic!("{} has the statement {node:?}", function.name))
                };
                let found = |statement: &NodePath| {
                    overlap
                        .function(id)?
                        .loops
                        .iter()
                        .find(|found| found.statement == *statement)
                };
                let split = |statement: &NodePath| found(statement).map(|found| &found.split);
                FunctionPermissions {
                    function: function.name.clone(),
                    pairs: permissions
                        .pairs
                        .iter()
                        .map(|pair| JudgedPair {
                            first: site(&pair.first),
                            second: site(&pair.second),
                            verdict: pair.verdict.clone(),
                        })
                        .collect(),
                    runs: permissions
                        .runs
                        .iter()
                        .map(|run| PermittedRun {
                            sites: run.iter().map(site).collect(),
                        })
                        .collect(),
                    loops: permissions
                        .loops
                        .into_iter()
                        .map(|judged| JudgedLoop {
                            combines: judged
                                .cells
                                .iter()
                                .filter_map(|cell| match cell.accumulation {
                                    Accumulation::Row(row) => Some(row),
                                    Accumulation::Mark(_) => None,
                                })
                                .collect(),
                            actualization: split(&judged.node)
                                .and_then(super::Split::actualization),
                            indexed: split(&judged.node)
                                .map_or_else(Vec::new, |split| split.indexed().to_vec()),
                            entered: found(&judged.node)
                                .map_or_else(Vec::new, |found| found.entered.clone()),
                            statement: judged.node,
                            verdict: judged.verdict,
                        })
                        .collect(),
                }
            })
            .collect();
        Self { functions }
    }

    /// The table of the function `name`.
    pub(crate) fn named(&self, name: &str) -> Option<&FunctionPermissions> {
        self.functions
            .iter()
            .find(|function| function.function == name)
    }
}

impl Verdict {
    pub(crate) const fn is_granted(&self) -> bool {
        matches!(self, Self::Granted)
    }
}
