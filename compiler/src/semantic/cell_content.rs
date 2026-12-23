//! The content of a one-pointer cell [TYPE-9, SHARE-1]: an owned `Box`'s, or
//! the immutable value a `Frozen` handle shares.
//!
//! Both kinds are read by the same paths, so every reader takes the referent
//! from [`CellContent::read`]. Moving the content out, or freeing the cell and
//! leaving its content behind, is an owned cell's alone: those take an
//! [`ExclusiveContent`], which only [`CellContent::exclusive`] forms and which
//! a frozen cell does not give. The fields are private to this module, so a
//! new consumer cannot reach the content without choosing one of the two.

use super::model::{CheckedReleaseClass, CheckedType};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct CellContent {
    referent: CheckedType,
    /// [PROV-6, STOR-3, SHARE-1] release an owned cell or count out a frozen
    /// handle; only its last handle releases the immutable value.
    release: CheckedReleaseClass,
}

/// The content of a cell its one owner may empty.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ExclusiveContent {
    referent: CheckedType,
}

impl CellContent {
    /// The content of a `Box` [TYPE-9].
    pub(crate) const fn owned(referent: CheckedType) -> Self {
        Self {
            referent,
            release: CheckedReleaseClass::General,
        }
    }

    /// The content of a `Frozen` handle [SHARE-1].
    pub(crate) const fn frozen(referent: CheckedType) -> Self {
        Self {
            referent,
            release: CheckedReleaseClass::Frozen,
        }
    }

    /// The content's type, for a shared read, a place below it, typing or
    /// layout.
    pub(crate) const fn read(self) -> CheckedType {
        self.referent
    }

    /// Which release action the cell performs.
    pub(crate) const fn release(self) -> CheckedReleaseClass {
        self.release
    }

    pub(crate) const fn is_frozen(self) -> bool {
        matches!(self.release, CheckedReleaseClass::Frozen)
    }

    /// The content for a move out of the cell or a release of its shell
    /// [WIN-3]; none for a frozen value, which other handles still read.
    pub(crate) const fn exclusive(self) -> Option<ExclusiveContent> {
        match self.release {
            CheckedReleaseClass::General => Some(ExclusiveContent {
                referent: self.referent,
            }),
            CheckedReleaseClass::Frozen => None,
        }
    }
}

impl ExclusiveContent {
    pub(crate) const fn referent(self) -> CheckedType {
        self.referent
    }
}

#[cfg(test)]
mod tests {
    use super::{CellContent, CheckedType};

    #[test]
    fn a_frozen_content_is_read_and_never_exclusive() {
        let owned = CellContent::owned(CheckedType::Bool);
        let frozen = CellContent::frozen(CheckedType::Bool);
        assert_eq!(owned.read(), CheckedType::Bool);
        assert_eq!(frozen.read(), CheckedType::Bool);
        assert_eq!(
            owned.exclusive().map(super::ExclusiveContent::referent),
            Some(CheckedType::Bool)
        );
        assert_eq!(frozen.exclusive(), None);
    }
}
