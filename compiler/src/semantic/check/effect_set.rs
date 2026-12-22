//! The effects one body or boundary exhibits [EFF-1, EFF-2].

use super::super::model::CheckedStatePath;
use super::write_admission::WriteAdmission;
use crate::DeclarationId;

/// One ordinary resolved-place contribution to the enclosing effect row.
#[derive(Clone, Debug)]
pub(super) struct EffectPath {
    pub(super) path: CheckedStatePath,
    pub(super) inside_payload: bool,
}

impl From<CheckedStatePath> for EffectPath {
    fn from(path: CheckedStatePath) -> Self {
        Self {
            path,
            inside_payload: false,
        }
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct EffectSet {
    pub(super) reads: Vec<CheckedStatePath>,
    pub(super) writes: Vec<CheckedStatePath>,
    /// Roots written without a resolved enum payload step (before row truncation).
    pub(super) variant_writes: Vec<DeclarationId>,
    /// [EFF-3] whether the boundary this set describes allocates. It is not
    /// a row category [EFF-1, STOR-8]; it is the checked-program metadata
    /// [EFF-3]'s deduplication and reordering licence reads.
    pub(super) allocates: bool,
}

impl EffectSet {
    pub(super) const NONE: Self = Self {
        reads: Vec::new(),
        writes: Vec::new(),
        variant_writes: Vec::new(),
        allocates: false,
    };

    pub(super) fn union(mut self, other: Self) -> Self {
        for path in other.reads {
            Self::add_path(&mut self.reads, path.into());
        }
        for path in other.writes {
            Self::add_path(&mut self.writes, path.into());
        }
        for root in other.variant_writes {
            if !self.variant_writes.contains(&root) {
                self.variant_writes.push(root);
            }
        }
        self.variant_writes.sort_unstable();
        self.allocates |= other.allocates;
        self
    }

    pub(super) fn add_read(&mut self, path: impl Into<EffectPath>) {
        Self::add_path(&mut self.reads, path.into());
    }

    /// A write this body makes at a place it names, which the writability
    /// judgment admitted.
    pub(super) fn add_write(&mut self, path: impl Into<EffectPath>, _admission: &WriteAdmission) {
        self.record_write(path.into());
    }

    /// A write a callee's row makes through a reference argument whose place
    /// the writability judgment admitted.
    pub(super) fn add_projected_write(&mut self, path: EffectPath, _admission: &WriteAdmission) {
        self.record_write(path);
    }

    /// The consumption of a by-value argument, which [EFF-1] classes with the
    /// writes. Moving a value out is judged where the argument is checked, not
    /// by the writability judgment.
    pub(super) fn add_consumption(&mut self, path: EffectPath) {
        self.record_write(path);
    }

    /// A `writes` entry of a declared or suggested row, which states an
    /// interface and writes nothing itself.
    pub(super) fn add_declared_write(&mut self, path: impl Into<EffectPath>) {
        self.record_write(path.into());
    }

    fn record_write(&mut self, path: EffectPath) {
        if !path.inside_payload && !self.variant_writes.contains(&path.path.root) {
            self.variant_writes.push(path.path.root);
            self.variant_writes.sort_unstable();
        }
        Self::add_path(&mut self.writes, path);
    }

    fn add_path(paths: &mut Vec<CheckedStatePath>, contribution: EffectPath) {
        if !paths.contains(&contribution.path) {
            paths.push(contribution.path);
            paths.sort_unstable();
        }
    }

    /// [EFF-3] records that this boundary allocates.
    pub(super) fn add_allocation(&mut self) {
        self.allocates = true;
    }
}
