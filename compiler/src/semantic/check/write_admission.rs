//! Whether resolved places may be written [TYPE-2, SHARE-1, SHARE-2].
//!
//! A written place is formed by the same walk as a read one, so nothing about
//! its form says that a readonly field, a frozen value or a read-only state
//! lies on its path. The judgment here answers that, and a [`WriteAdmission`]
//! is its answer: only this module forms one, and an assignment target, a
//! call's write through a reference and a recorded write effect each need one,
//! so a write that skips the judgment does not compile.

use std::collections::HashMap;

use super::super::places::{PlaceRoot, PlaceStep, Places, ResolvedPlace};
use super::effect_set::{BesideRow, RowEntries};
use super::{CheckContext, CheckStop, Checker, FunctionSignature, LocalBinding, TypeContext};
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

/// How [SET-1]'s writability judgment stands at a path read from its root
/// down.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum RowWrite {
    /// A live local or an atomic statement's state, which no row states.
    Unstated,
    /// Storage nothing writes.
    Refused { through_reference: bool },
    /// A path below a reference parameter, beside the declared `writes`.
    Below(BesideRow),
}

impl RowWrite {
    pub(super) fn admitted(self) -> bool {
        match self {
            Self::Unstated => true,
            Self::Refused { .. } => false,
            Self::Below(beside) => beside.is_covered(),
        }
    }

    fn refused_through_reference(self) -> bool {
        match self {
            Self::Unstated => false,
            Self::Refused { through_reference } => through_reference,
            Self::Below(beside) => !beside.is_covered(),
        }
    }
}

impl Checker<'_, '_> {
    /// [SET-1, EFF-1] whether this target is writable through the reference
    /// it is reached by.
    ///
    /// A reference *variable* names a path of this body, which the resolver
    /// has already replaced by the path itself, so the question is asked of
    /// the resolved root: a live own-mode local root is writable on its own
    /// [SET-1], and a reference-parameter root needs this callable's declared
    /// row to carry `writes` of the path, which is the same fact [EFF-5]
    /// substitutes at every call.
    pub(super) fn reference_row_writes(
        &self,
        function: &FunctionSignature,
        places: &Places,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> bool {
        let entries = RowEntries::of(&function.declared_effects.writes);
        places
            .first_ending(
                &|root| self.row_write_root(&entries, root, bindings),
                &|above, step| self.row_write_below(&entries, above, step, bindings),
                &|write| !write.admitted(),
            )
            .is_none()
    }

    /// The first of the places reached through a reference that the declared
    /// row does not write, and where it stands in their order.
    pub(super) fn first_unwritten_through_reference(
        &self,
        function: &FunctionSignature,
        places: &Places,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Option<(Vec<u32>, ResolvedPlace)> {
        let entries = RowEntries::of(&function.declared_effects.writes);
        places.first_ending(
            &|root| self.row_write_root(&entries, root, bindings),
            &|above, step| self.row_write_below(&entries, above, step, bindings),
            &RowWrite::refused_through_reference,
        )
    }

    pub(super) fn row_write_root(
        &self,
        entries: &RowEntries,
        root: PlaceRoot,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> RowWrite {
        let refused = |through_reference| RowWrite::Refused { through_reference };
        let PlaceRoot::Binding(binding) = root else {
            // A named const is immutable static storage [CONST-2].
            return refused(false);
        };
        let Some(local) = bindings.values().find(|local| local.binding == binding) else {
            return refused(false);
        };
        if !local.mode.is_reference() {
            // [SET-1] a reference does not make a counted binder writable.
            return if local.live && !local.compiler_updated {
                RowWrite::Unstated
            } else {
                refused(false)
            };
        }
        // [SET-1, SHARE-2] an atomic statement's binding names the state of
        // a shared object, which is writable whatever row the callable
        // declares: the state belongs to no binding and no caller.
        match self.effect_root(root, bindings) {
            None => refused(true),
            Some(root) if self.is_atomic_binder(root) => RowWrite::Unstated,
            Some(root) => RowWrite::Below(entries.root(root)),
        }
    }

    pub(super) fn row_write_below(
        &self,
        entries: &RowEntries,
        above: RowWrite,
        step: PlaceStep,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> RowWrite {
        match above {
            RowWrite::Below(beside) => {
                RowWrite::Below(entries.below(beside, self.effect_step(step, bindings)))
            }
            RowWrite::Unstated | RowWrite::Refused { .. } => above,
        }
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
        if let Some(reason) = bindings.values()
            .find(|local| path.root == PlaceRoot::Binding(local.binding))
            .and_then(|local| local.read_only_state)
        {
            let (spelling, mechanical_fix) = match reason {
                super::StateRestriction::SharedRead => (
                    "SharedRead state",
                    "read this state without writing or consuming it; to update an ordinary shared object, use a target of a mutable Shared handle if one is available; fire cancellation through cancel_fire outside the atomic statement",
                ),
                super::StateRestriction::ExternalSettling => (
                    "settling state outside its declaring module",
                    "read this state without writing or consuming it; to fire cancellation, call cancel_fire on the source outside the atomic statement",
                ),
            };
            return self.declarations.issue_node(
                SemanticRule::Share2,
                target,
                SemanticIssueKind::ReadonlyWriteTarget {
                    spelling: spelling.to_owned(),
                    mechanical_fix,
                },
            );
        }
        Ok(())
    }
}
