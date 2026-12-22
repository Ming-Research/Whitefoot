//! Whether resolved places may be written [TYPE-2, SHARE-1, SHARE-2].
//!
//! A written place is formed by the same walk as a read one, so nothing about
//! its form says that a readonly field, a frozen value or a read-only state
//! lies on its path. The judgment here answers that, and a [`WriteAdmission`]
//! is its answer: only this module forms one, and an assignment target, a
//! call's write through a reference and a recorded write effect each need one,
//! so a write that skips the judgment does not compile.

use std::collections::HashMap;

use super::super::places::{PlaceRoot, Places, ResolvedPlace};
use super::{CheckContext, CheckStop, Checker, LocalBinding, TypeContext};
use crate::syntax::NodeId;
use crate::{DeclarationId, SemanticIssueKind, SemanticRule};

/// The proof that every place of one set may be written.
#[derive(Clone, Debug)]
pub(super) struct WriteAdmission {
    places: Places,
}

impl WriteAdmission {
    /// Whether this is the admission of `places`.
    pub(super) fn admits(&self, places: &Places) -> bool {
        self.places == *places
    }
}

impl TypeContext<'_> {
    /// [TYPE-2] applies the readonly provenance each resolved path carries to
    /// a write of a named place or of a written-reference call argument.
    pub(super) fn admit_write(
        &self,
        check_context: &CheckContext<'_>,
        target: NodeId,
        places: &Places,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<WriteAdmission, CheckStop> {
        for place in places.covering() {
            self.admit_place_write(check_context, target, &place, bindings)?;
        }
        Ok(WriteAdmission {
            places: places.clone(),
        })
    }

    /// The judgment of [`Self::admit_write`] on one place of a set.
    pub(super) fn admit_place_write(
        &self,
        check_context: &CheckContext<'_>,
        target: NodeId,
        place: &ResolvedPlace,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<(), CheckStop> {
        self.reject_shared_read_write(target, place, bindings)?;
        if let Some(spelling) =
            self.readonly_member_on_resolved_path(check_context, place, bindings)?
        {
            return self.declarations.issue_node(
                SemanticRule::Type2,
                target,
                SemanticIssueKind::ReadonlyWriteTarget {
                    spelling,
                    mechanical_fix: Checker::READONLY_WRITE_TARGET_FIX,
                },
            );
        }
        Ok(())
    }

    /// Read authority belongs to the resolved atomic root, not an alias's type.
    pub(super) fn reject_shared_read_write(
        &self,
        target: NodeId,
        path: &ResolvedPlace,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<(), CheckStop> {
        if bindings
            .values()
            .any(|local| local.read_only_state && path.root == PlaceRoot::Binding(local.binding))
        {
            return self.declarations.issue_node(
                SemanticRule::Share2,
                target,
                SemanticIssueKind::ReadonlyWriteTarget {
                    spelling: "SharedRead state".to_owned(),
                    mechanical_fix: "read this state without writing or consuming it; to update an ordinary shared object, use a target of a mutable Shared handle if one is available; fire cancellation through cancel_fire outside the atomic statement",
                },
            );
        }
        Ok(())
    }
}
