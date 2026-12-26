//! What the loop permission tests read of a program: each judgment, with how
//! lowering's own table splits the loop it permits.

use super::super::super::loop_permission::LoopPermission;
use super::super::super::overlap::{IndexedReduction, LoopActualization};
use super::super::super::permission::{FunctionPermissions, PermissionMetadata};

/// The permission table of a program, with how each permitted loop splits.
pub(super) struct Table {
    pub(super) permission: PermissionMetadata,
    /// Of each function, by the order of the permission table.
    pub(super) loops: Vec<Vec<Judged>>,
}

/// One loop's permission, and how lowering reads the loop where it is
/// permitted.
#[derive(Clone, Debug)]
pub(super) struct Judged {
    pub(super) permission: LoopPermission,
    pub(super) actualization: Option<LoopActualization>,
    pub(super) indexed: Vec<IndexedReduction>,
}

impl std::ops::Deref for Judged {
    type Target = LoopPermission;

    fn deref(&self) -> &LoopPermission {
        &self.permission
    }
}

impl Table {
    pub(super) fn of(program: &crate::CheckedProgram) -> Self {
        let permission = program.data.permission.clone();
        let loops = permission
            .functions
            .iter()
            .zip(&program.data.overlap.functions)
            .map(|(judged, overlap)| {
                judged
                    .loops
                    .iter()
                    .map(|judged| {
                        let split = overlap
                            .loops
                            .iter()
                            .find(|permitted| permitted.statement == judged.statement)
                            .map(|permitted| &permitted.split);
                        assert_eq!(split.is_some(), judged.verdict.is_permitted());
                        Judged {
                            permission: judged.clone(),
                            actualization: split.and_then(|split| split.actualization()),
                            indexed: split.map_or_else(Vec::new, |split| split.indexed().to_vec()),
                        }
                    })
                    .collect()
            })
            .collect();
        Self { permission, loops }
    }

    pub(super) fn named(&self, name: &str) -> Option<&FunctionPermissions> {
        self.permission.named(name)
    }
}

/// The only counted loop of one function. Every fixture below keeps its
/// interesting function to a single loop so the assertion cannot drift onto a
/// neighbour; the nesting fixtures name their loops by ordinal instead.
pub(super) fn only_loop<'table>(table: &'table Table, name: &str) -> &'table Judged {
    let judged = &loops(table, name);
    assert_eq!(
        judged.len(),
        1,
        "{name} must have exactly one counted loop: {judged:?}"
    );
    judged[0]
}

pub(super) fn loops<'table>(table: &'table Table, name: &str) -> Vec<&'table Judged> {
    let function = table
        .permission
        .functions
        .iter()
        .position(|function| function.function == name)
        .unwrap_or_else(|| panic!("no permission table for {name}"));
    table.loops[function].iter().collect()
}
