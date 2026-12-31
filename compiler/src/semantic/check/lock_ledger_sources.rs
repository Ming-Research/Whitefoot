//! Source presentation for the non-normative lowering lock ledger.

use std::cell::{OnceCell, RefCell};
use std::collections::{HashMap, HashSet};

use crate::semantic::model::{
    CheckedBodyDisposition, CheckedFunction, CheckedStatement, FunctionId,
};
use crate::source::{DescriptionPosition, source_basename};
use crate::{NodePath, SourceDescription, SourceId, SyntaxCoordinate};

use super::DeclarationInventory;

/// Lazily indexed source lines, with no acceptance or lowering authority.
#[derive(Default)]
pub(super) struct SourceLines {
    starts: RefCell<HashMap<SourceId, Vec<usize>>>,
    duplicate_bundle_basenames: OnceCell<HashSet<String>>,
}

impl DeclarationInventory<'_> {
    pub(super) fn lock_ledger_site(
        &self,
        coordinate: SyntaxCoordinate,
    ) -> Option<SourceDescription> {
        let site = || {
            let bundle = self.resolved.syntax().classified_bundle().source_bundle();
            let file = bundle.file(coordinate.source())?;
            let start = usize::try_from(coordinate.start().value()).ok()?;
            if start > file.bytes().len() {
                return None;
            }
            let mut sources = self.ledger_line_starts.starts.borrow_mut();
            let line_starts = sources.entry(coordinate.source()).or_insert_with(|| {
                std::iter::once(0)
                    .chain(
                        file.bytes()
                            .iter()
                            .enumerate()
                            .filter_map(|(offset, byte)| (*byte == b'\n').then_some(offset + 1)),
                    )
                    .collect()
            });
            let line = line_starts.partition_point(|offset| *offset <= start);
            let line_start = *line_starts.get(line.checked_sub(1)?)?;
            let prefix = file.bytes().get(line_start..start)?;
            let column = std::str::from_utf8(prefix).ok()?.chars().count() + 1;
            let duplicate_bundle_input = if bundle.is_module_program() {
                None
            } else {
                let duplicates = self
                    .ledger_line_starts
                    .duplicate_bundle_basenames
                    .get_or_init(|| {
                        let mut seen = HashSet::new();
                        let mut duplicates = HashSet::new();
                        for name in bundle
                            .files()
                            .iter()
                            .filter_map(|file| source_basename(file.display_path()))
                        {
                            if !seen.insert(name) {
                                duplicates.insert(name.to_owned());
                            }
                        }
                        duplicates
                    });
                source_basename(file.display_path())
                    .filter(|name| duplicates.contains(*name))
                    .map(|_| {
                        usize::try_from(coordinate.source().ordinal())
                            .expect("source ordinal fits usize")
                            + 1
                    })
            };
            Some(SourceDescription::position(DescriptionPosition {
                module: if bundle.is_module_program() {
                    Some(bundle.module(file.module())?.qualified_name())
                } else {
                    None
                },
                logical_path: file.logical_path().as_str().to_owned(),
                display_path: file.display_path().to_owned(),
                duplicate_bundle_input,
                line,
                column,
            }))
        };
        site()
    }

    /// The written location of each atomic statement and first use. Lowering
    /// stops with `MissingSourceLocation`, an internal failure, where one that
    /// it needs is absent here.
    pub(super) fn lock_ledger_sources(
        &self,
        functions: &[CheckedFunction],
        executable_functions: &[FunctionId],
    ) -> HashMap<NodePath, SourceDescription> {
        let mut statements = Vec::new();
        for id in executable_functions {
            let Some(function) = functions.get(id.0 as usize) else {
                continue;
            };
            if matches!(function.body_disposition, CheckedBodyDisposition::Inhabited) {
                statements.extend(function.body.as_deref().unwrap_or_default());
            }
        }
        let mut sources = HashMap::new();
        while let Some(statement) = statements.pop() {
            match statement {
                CheckedStatement::Atomic {
                    node_path, body, ..
                } => {
                    statements.extend(body);
                    if sources.contains_key(node_path) {
                        continue;
                    }
                    let Some(node) = self.tree.node_with_path(node_path) else {
                        continue;
                    };
                    let mut descendants = vec![node];
                    while let Some(descendant) = descendants.pop() {
                        if let Ok(path) = self.tree.path(descendant)
                            && let Some(site) = self
                                .tree
                                .coordinate(descendant)
                                .ok()
                                .and_then(|coordinate| self.lock_ledger_site(coordinate))
                        {
                            sources.insert(path.clone(), site);
                        }
                        if let Ok(children) = self.tree.children(descendant) {
                            descendants.extend(children);
                        }
                    }
                }
                CheckedStatement::Match { arms, .. }
                | CheckedStatement::ValueMatchLet { arms, .. } => {
                    for arm in arms {
                        statements.extend(&arm.body);
                    }
                }
                CheckedStatement::Loop { body, .. }
                | CheckedStatement::CountedRange { body, .. } => statements.extend(body),
                CheckedStatement::Let { .. }
                | CheckedStatement::DestructuringLet { .. }
                | CheckedStatement::PropagateLet { .. }
                | CheckedStatement::Set { .. }
                | CheckedStatement::Evaluate { .. }
                | CheckedStatement::DropExpression { .. }
                | CheckedStatement::Proof(_)
                | CheckedStatement::Return { .. }
                | CheckedStatement::Give { .. }
                | CheckedStatement::Break { .. }
                | CheckedStatement::Continue { .. } => {}
            }
        }
        sources
    }
}
