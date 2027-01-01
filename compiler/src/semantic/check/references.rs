//! [REF-1, REF-2, REF-3, REF-4] references: the checker side.
//!
//! A reference is a local name for a path [REF-1]. It is not storage of its
//! own, it carries no permission marker, no region and no loan, and it never
//! escapes the function that formed it [REF-3]. What the checker therefore
//! carries each reference's possible paths and kind [REF-4], validity
//! [REF-2], preservation dependencies and atomic-header origins [SHARE-2].
//!
//! The validity fact is threaded through the statement walk rather than recomputed on demand,
//! because [REF-2]'s closing sentence puts it outside the derivation [DER-1] and its invalidation
//! set is exactly enumerated: a proper prefix of the path is written, or the path or a prefix is
//! moved out of or released, by a statement, by a call [EFF-5], or by a compiler-derived release at
//! scope exit [STOR-3]; the scope of the local variable the path starts at ends; or a window
//! operation removes its selected slot. An already selected payload survives its match's exit;
//! replacing its enum still invalidates it. Content writes preserve their captured target, while
//! unknown-depth covers conservatively invalidate other potentially destroyed targets. Primitive
//! leaf stores preserve pointers, never the old contents' proof facts.
//!
//! Every path question — prefix, overlap, index and range separation — is
//! [OWN-7]'s, asked through [`super::super::places`] and answered nowhere
//! else.

use crate::semantic::check::CheckContext;
use crate::semantic::check::FunctionContext;
use crate::semantic::check::{BodyChecker, DeclarationInventory, TypeContext};
use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::syntax::NodeId;
use crate::{
    DeclarationClass, DeclarationId, DeclarationRole, LexicalUseRole, Production, ResolvedTarget,
    SemanticCompilerFailure, SemanticIssueKind, SemanticRule, UnsupportedSemanticFeature,
};

use super::super::model::{
    BindingId, CheckedContainerRoot, CheckedEffectStep, CheckedExpression, CheckedLoopId,
    CheckedMeasure, CheckedMode, CheckedNominalKind, CheckedPlaceStep, CheckedRangeRoot,
    CheckedRangeSource, CheckedReferenceHolder, CheckedShared, CheckedTargetDomainObligation,
    CheckedType, EventNames, WindowShape,
};
use super::super::place_graph::Side;
#[cfg(test)]
use super::super::places::Listing;
use super::super::places::compare::{BelowWindow, Comparison, Known, Meeting};
use super::super::places::{
    CapturedRange, CapturedTerm, CapturedValue, DescendantTarget, HeaderPositions, PlaceRoot,
    PlaceStep, Places, ResolvedPlace,
};
use super::effect_set::{
    EffectPaths, EffectRow, EffectSet, EffectStep, GrowingPaths, effect_path_covers,
};
use super::expressions::flat_storage::RUN_SELECTOR_USES;
use super::separations::{EventSite, OpenPairs, OpenRule, Preservation, PreservationRule};
use super::{AccessRole, CheckStop, Checker, LocalBinding, PlaceAccess, TypedExpression};

/// The member of a `Segments<T>` place that names the run of every element
/// in segment order [TYPE-9].
const SEGMENTS_ALL: &str = "all";

// [DIAG-1] same-node judgment order at a reference use: OWN-1's liveness and
// spelling judgments are asked before REF-2's validity judgment, and REF-1
// fixes the path a reference names before REF-2 judges that path's validity,
// because each earlier-defined rule cites first at one offending use.
//
// This replaces the v0.59 ordering over OWN-5, OWN-6, OWN-10 and OWN-14,
// whose subject was the loan-and-reborrow apparatus; none of those four rules
// exists in the active specification, so the pinned order had nothing left to
// pin. The successor ordering is the one a reference use asks in.
const _: () = {
    assert!(SemanticRule::Own1.definition_rank() < SemanticRule::Ref1.definition_rank());
    assert!(SemanticRule::Ref1.definition_rank() < SemanticRule::Ref2.definition_rank());
    assert!(SemanticRule::Ref2.definition_rank() < SemanticRule::Ref3.definition_rank());
    assert!(SemanticRule::Ref3.definition_rank() < SemanticRule::Ref4.definition_rank());
};

/// [REF-1]'s restructuring for a `&` over a reference variable.
pub(super) const REF1_NAME_THE_PATH: &str = "name the path the reference names";

/// [REF-2]'s restructuring for a use of an invalidated reference.
pub(super) const REF2_FORM_AGAIN: &str = "form the reference again after that event";

/// [REF-3]'s restructuring for an escaping reference.
pub(super) const REF3_RETURN_AN_INDEX: &str =
    "return an index and let the caller form the reference";

/// [REF-4]'s restructuring for a range reference over a `Ring`.
pub(super) const REF4_RING: &str = "a ring hands out single slots; take the elements one at a time";
/// [REF-4] repair for a range over keyed entries.
pub(super) const REF4_KEYED_ENTRIES: &str = "keyed entries are entries of a table, not a run of storage; reach them one at a time as `entries^[i]`";

/// [WIN-3]'s restructuring for a move out of a window slot or array element.
pub(super) const WIN3_NO_TAKE: &str = "use take_back, remove_at, or swap [OP-10, OP-11]";

/// [OWN-1]'s restructuring for a `move` of a place reached through a `^`.
pub(super) const OWN1_ROOTED_CONSUME: &str =
    "consume a place rooted in a live own-mode binding of this function";

/// What a resolved place selects: a value of the type, or a run of them.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) struct SelectedType {
    pub(super) ty: CheckedType,
    pub(super) range: bool,
}

impl SelectedType {
    /// Whether it is one primitive value, which holds no other storage.
    const fn is_leaf(self) -> bool {
        !self.range
            && matches!(
                self.ty,
                CheckedType::Unit
                    | CheckedType::Bool
                    | CheckedType::Integer(_)
                    | CheckedType::Float(_)
                    | CheckedType::GenericInt(_)
                    | CheckedType::GenericFloat(_)
            )
    }
}

/// Which reference kind a binding names [GRAM-3, REF-4].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ReferenceKind {
    /// `&T`: one place.
    Single,
    /// `&[T]`: a range of elements, whose one measure is `len` [REF-4].
    Range,
}

/// One validity variable at a loop header, owned by the reference binding
/// whose preheader and backedge states it joins.
///
/// The ids are function-local, but every dependency is eliminated before the
/// checked function is published. Keeping the owner in the identity makes
/// aliases and mutually assigned references a finite dependency graph rather
/// than accidentally one boolean for the whole loop.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) struct LoopReferenceToken {
    pub(super) loop_id: CheckedLoopId,
    pub(super) owner: BindingId,
}

/// One reference use whose validity depends on an arbitrary loop header.
/// The checker retains it only until the owning loop closes and resolves all
/// of its header variables.
#[derive(Clone, Debug)]
pub(super) struct DeferredLoopReferenceUse {
    pub(super) node: NodeId,
    pub(super) declaration: DeclarationId,
    pub(super) dependencies: Vec<LoopReferenceToken>,
    pub(super) preservations: Vec<Rc<Preservation>>,
}

/// The exactly enumerated events [REF-2] admits as invalidating, carried into
/// the diagnostic so the rejection names the event rather than only the use.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum InvalidationEvent {
    /// A proper prefix of the path was written by a statement [SET-1].
    PrefixWritten,
    /// The path or a prefix of it was moved out of [OWN-1, WIN-3].
    PrefixMoved,
    /// The path or a prefix of it was the target an in-place update took
    /// before its later arguments [OP-12].
    TargetTaken,
    /// The path or a prefix of it was released by a compiler-derived release
    /// [STOR-3]: a move out of a field releases the owner's other affine
    /// parts at the move [WIN-3].
    PrefixReleased,
    /// A call's substituted row writes a proper prefix of the path
    /// [EFF-5 clause 3].
    CallWrite,
    /// The scope of the local variable the path starts at ended.
    RootScopeEnded,
    /// A key set that selects the entries the reference goes through was
    /// written, moved out of or released [SHARE-2]. The set is on no path of
    /// the reference.
    KeySetEnded,
    /// A window operation moved the boundary or the logical origin the
    /// reference's bound was formed under [OP-10, REF-4].
    ///
    /// This is not [EFF-5]'s prefix rule: `take_back` writes `r.len`, which
    /// is no prefix of `r[i]`. OP-10 explicitly invalidates selections at
    /// take_back, remove_at and clear, independently of any surviving bound.
    WindowBoundaryMoved,
}

impl InvalidationEvent {
    /// What makes a use after the event valid again.
    pub(super) const fn repair(&self) -> &'static str {
        match self {
            Self::TargetTaken => super::repairs::USE_AFTER_UPDATE_TAKE,
            _ => REF2_FORM_AGAIN,
        }
    }

    /// The exact event phrase the [REF-2] diagnostic carries.
    pub(super) const fn phrase(&self) -> &'static str {
        match self {
            Self::PrefixWritten => "a proper prefix of the reference's path was written",
            Self::PrefixMoved => "the reference's path or a prefix of it was moved out of",
            Self::TargetTaken => {
                "the in-place update took the reference's path or a prefix of it before evaluating this argument"
            }
            Self::PrefixReleased => "the reference's path or a prefix of it was released",
            Self::CallWrite => "a call wrote a proper prefix of the reference's path",
            Self::RootScopeEnded => "the scope of the local variable the path starts at ended",
            Self::KeySetEnded => {
                "a key set that selects the entries the reference goes through was written, moved out of or released"
            }
            Self::WindowBoundaryMoved => {
                "a window operation moved the boundary or origin the reference was formed under"
            }
        }
    }
}

/// [SHARE-1, SHARE-2] the places an atomic statement read one target's
/// handle from, and whether a write, move or release checked while the
/// statement's binding is in scope may overlap one of them [OWN-7].
///
/// The binding carries it through the same walk that carries [REF-2]
/// validity, so it sees every event that walk enumerates: a statement's
/// write or move, a call's substituted row [EFF-5] and a window operation.
/// A move out of a field also releases the rest of its owner [WIN-3], which
/// that walk does not enumerate; the consume reports each released part
/// here itself.
/// Unlike validity it is shared by every copy of the binding's state and is
/// never restored by a join, so an event on a path that leaves the block by
/// an edge marks it as well as one that falls through.
#[derive(Debug, Eq, PartialEq)]
pub(super) struct HandleWatch {
    places: Places,
    disturbed: std::cell::Cell<bool>,
}

impl HandleWatch {
    pub(super) const fn new(places: Places) -> Self {
        Self {
            places,
            disturbed: std::cell::Cell::new(false),
        }
    }

    /// Whether some event may have written, moved or released a watched
    /// place.
    pub(super) fn disturbed(&self) -> bool {
        self.disturbed.get()
    }

    /// Marks every watch in scope whose places `written` may overlap. A
    /// handle is opaque, so nothing is written below a watched place, and
    /// overlap in either direction marks.
    pub(super) fn observe(bindings: &HashMap<DeclarationId, LocalBinding>, written: &Places) {
        for watch in bindings
            .values()
            .filter_map(|local| local.handle_watch.as_deref())
        {
            if written.overlaps(&watch.places, &Comparison::of(Known::OneState)) {
                watch.disturbed.set(true);
            }
        }
    }
}

/// The bindings and places the indices of `places` still spell.
fn spelled_terms(places: &Places) -> impl Iterator<Item = CapturedTerm> {
    let steps = places.steps().into_iter();
    steps.filter_map(|step| step.spelled_index().map(|(_, term)| term))
}

/// [REF-2] "p is valid" is a fact like any other.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum ReferenceValidity {
    Valid,
    /// Re-established only by forming the reference again.
    Invalid(InvalidationEvent),
}

/// [REF-1] the selected target of a reference value, separately from its
/// possible storage supports. Aliases copy this identity; equal candidate
/// sets do not establish equal choices. Captured selectors identify their
/// original evaluations; this identity supplies no numeric or effect facts.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum ReferenceSelection {
    Exact(ResolvedPlace),
    Choice {
        origin: ReferenceSelectionOrigin,
        suffix: Vec<PlaceStep>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum ReferenceSelectionOrigin {
    Occurrence(crate::NodePath, BindingId),
    Loop(LoopReferenceToken),
}

impl ReferenceSelection {
    pub(super) fn extend(&mut self, step: PlaceStep) {
        match self {
            Self::Exact(place) => place.path.push(step),
            Self::Choice { suffix, .. } => suffix.push(step),
        }
    }

    /// Reuse the path comparison on relative suffixes of one choice. Its
    /// origin holder need not remain in scope and is never a display path.
    fn comparison_place(&self) -> ResolvedPlace {
        match self {
            Self::Exact(place) => place.clone(),
            Self::Choice { origin, suffix } => {
                let owner = match origin {
                    ReferenceSelectionOrigin::Occurrence(_, owner) => *owner,
                    ReferenceSelectionOrigin::Loop(token) => token.owner,
                };
                let mut place = ResolvedPlace::binding(owner);
                place.path.clone_from(suffix);
                place
            }
        }
    }

    pub(super) fn same_target(&self, other: &Self) -> bool {
        self.same_target_while(other, false)
    }

    /// [`Self::same_target`], where `offsets_current` says that every index
    /// of `self` still reads the value its source holds, as one of `other`,
    /// formed at this point, does.
    pub(super) fn same_target_while(&self, other: &Self, offsets_current: bool) -> bool {
        match (self, other) {
            (Self::Exact(_), Self::Exact(_)) => {}
            (Self::Choice { origin: left, .. }, Self::Choice { origin: right, .. })
                if left == right => {}
            _ => return false,
        }
        let left = self.comparison_place();
        let right = other.comparison_place();
        left.root == right.root && left.same_storage_while(&right, offsets_current)
    }
}

/// What one reference binding names [REF-1].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ReferenceInfo {
    pub(super) kind: ReferenceKind,
    /// The path set. It has more than one member only after a control-flow
    /// join, where [REF-1] takes the union of the incoming edges' sets and
    /// every check must hold for every member.
    pub(super) paths: Places,
    /// Formations and receiving joins establish this before a source
    /// reference is used. Address-validity-only guards do not consume it.
    pub(super) selection: Option<ReferenceSelection>,
    /// Places a write or move of which invalidates the reference as one of
    /// its paths would, though the reference names nothing of them: the key
    /// set an entry binder's entries follow [SHARE-2], whose elements a write
    /// through the binder does not write.
    pub(super) anchors: Places,
    /// The current validity of the paths and anchors.
    pub(super) validity: ReferenceValidity,
    /// Header validity variables this reference still depends on. A freshly
    /// formed reference has none. Copying a reference name retains the
    /// dependencies along with its path; forming a new reference through an
    /// old one first checks the old dependencies and then creates a fresh
    /// valid reference.
    loop_dependencies: Vec<LoopReferenceToken>,
    /// Conjunctive event-site questions needed to preserve this reference.
    /// They become obligations only when the reference is used.
    pub(super) preservations: Vec<Rc<Preservation>>,
}

/// What one loop header knows of one rebound holder: the paths it may name
/// [REF-1] and the places it may follow without naming them, which its
/// rebindings bring round the backedge as they bring its paths [REF-2].
#[derive(Clone, Debug, Default)]
pub(super) struct LoopHolderSummary {
    paths: LoopReferenceSummary,
    anchors: LoopReferenceSummary,
}

/// What one loop header knows of one list of locations of a rebound holder
/// [REF-1].
#[derive(Clone, Debug, Default)]
struct LoopReferenceSummary {
    /// The holder's description in this visit of the header: what enters it,
    /// joined with everything `added` holds.
    description: Vec<LoopReferenceLocation>,
    /// What the rebindings that reach the header contributed in every visit
    /// so far. It only grows, across the function's retries too.
    added: Vec<LoopReferenceLocation>,
}

/// One location of a rebound holder with its header identities. `target` is
/// the holder's at the header, with the restrictions the location's formation
/// crossed; a cover holds the same target in its path [REF-1].
#[derive(Clone, Debug)]
struct LoopReferenceLocation {
    path: ResolvedPlace,
    target: DescendantTarget,
}

impl LoopReferenceLocation {
    /// Takes the restrictions of `other` too. Returns whether that adds one.
    fn restrict(&mut self, other: &DescendantTarget) -> bool {
        let before = self.target;
        self.target.readonly |= other.readonly;
        self.target.frozen_content |= other.frozen_content;
        self.target != before
    }
}

impl LoopReferenceSummary {
    /// [REF-1] The description in a new visit of the header. A root's
    /// entering locations are kept apart while each is a static shape; where
    /// one is a cover they join to one cover, since a root has one
    /// description. What the rebindings added joins after them. Nothing of an
    /// earlier visit's description enters it, so the same entering locations
    /// give the same description whether or not the walk has restarted.
    fn enter(&mut self, entering: Vec<LoopReferenceLocation>) {
        let covered = entering
            .iter()
            .filter(|location| location.path.has_descendant())
            .map(|location| location.path.root)
            .collect::<Vec<_>>();
        let mut description = Vec::<LoopReferenceLocation>::new();
        for location in entering {
            if covered.contains(&location.path.root) {
                Self::contribute(&mut description, location);
            } else if let Some(same) = description
                .iter_mut()
                .find(|current| current.path == location.path)
            {
                same.restrict(&location.target);
            } else {
                description.push(location);
            }
        }
        for location in &self.added {
            Self::contribute(&mut description, location.clone());
        }
        self.description = description;
    }

    /// [REF-1] Join what a rebinding that reaches the header contributes.
    /// Returns whether the header's description changed. The description holds
    /// everything `added` does, so only a location `added` lacks changes it,
    /// and `added` can grow only finitely often.
    fn add(&mut self, location: LoopReferenceLocation) -> bool {
        if !Self::contribute(&mut self.description, location.clone()) {
            return false;
        }
        let grew = Self::contribute(&mut self.added, location);
        debug_assert!(grew, "a header's description holds what was added to it");
        true
    }

    fn paths(&self) -> Vec<ResolvedPlace> {
        self.description
            .iter()
            .map(|location| location.path.clone())
            .collect()
    }

    /// [REF-1] Join one location after its selectors have received their
    /// header identities. Every location keeps the restrictions recorded for
    /// it, so the join is the same where its root is not in scope. Returns
    /// whether `locations` changed.
    fn contribute(
        locations: &mut Vec<LoopReferenceLocation>,
        incoming: LoopReferenceLocation,
    ) -> bool {
        let LoopReferenceLocation { path, mut target } = incoming;
        if !path.has_descendant()
            && let Some(same) = locations.iter_mut().find(|current| {
                !current.path.has_descendant() && path_shapes_agree(&current.path, &path)
            })
        {
            return same.restrict(&target);
        }
        let same_root = locations
            .iter()
            .filter(|current| current.path.root == path.root)
            .collect::<Vec<_>>();
        // A static path can seed a new root as it stands. A projection
        // below a cover is relative to the sender's previous selection,
        // so even the first cover uses the receiving holder's target.
        if same_root.is_empty() && !path.has_descendant() {
            locations.push(LoopReferenceLocation { path, target });
            return true;
        }
        let mut prefix = path.cover_prefix().to_vec();
        for current in &same_root {
            target.readonly |= current.target.readonly;
            target.frozen_content |= current.target.frozen_content;
            let shared = prefix
                .iter()
                .zip(current.path.cover_prefix())
                .take_while(|(left, right)| left == right)
                .count();
            prefix.truncate(shared);
        }
        prefix.push(PlaceStep::Descendant(target));
        let joined = ResolvedPlace {
            atomic_aliases: path.atomic_aliases,
            root: path.root,
            path: prefix,
        };
        if matches!(same_root.as_slice(), [current] if current.path == joined) {
            return false;
        }
        let index = locations
            .iter()
            .position(|current| current.path.root == joined.root)
            .unwrap_or(locations.len());
        locations.retain(|current| current.path.root != joined.root);
        locations.insert(
            index,
            LoopReferenceLocation {
                path: joined,
                target,
            },
        );
        true
    }
}

impl ReferenceInfo {
    /// [REF-2, SHARE-2] ends the reference when a path or a key set it
    /// depends on starts at one of `leaving`, whose scopes end.
    pub(super) fn end_with_scopes(&mut self, leaving: &[BindingId]) {
        let leaves = |places: &Places| {
            places.roots().into_iter().any(|root| match root {
                PlaceRoot::Binding(binding) => leaving.contains(&binding),
                PlaceRoot::Constant(_) => false,
            })
        };
        if leaves(&self.paths) {
            self.invalidate(InvalidationEvent::RootScopeEnded);
        } else if leaves(&self.anchors) {
            self.invalidate(InvalidationEvent::KeySetEnded);
        }
    }

    /// One freshly formed reference naming every path its base may select at
    /// run time [REF-1]. No member is representative: validity, overlap and
    /// effect judgments must retain the complete union.
    ///
    /// `through` is the reference the formation's written root names, whose
    /// key sets the new reference depends on too [SHARE-2]; none where the
    /// root is storage.
    pub(super) fn formed(
        kind: ReferenceKind,
        paths: Places,
        through: Option<&ReferenceInfo>,
    ) -> Self {
        let selection = paths.single().map(ReferenceSelection::Exact);
        Self {
            kind,
            paths,
            selection,
            anchors: through
                .map(|reference| reference.anchors.clone())
                .unwrap_or_default(),
            validity: ReferenceValidity::Valid,
            loop_dependencies: Vec::new(),
            preservations: Vec::new(),
        }
    }

    /// Give a newly joined choice a stable identity for this occurrence.
    /// Existing selections, including an alias's snapshot, keep theirs.
    pub(super) fn anchor_selection(&mut self, node: &crate::NodePath, binding: BindingId) {
        if self.selection.is_none() {
            self.selection = Some(ReferenceSelection::Choice {
                origin: ReferenceSelectionOrigin::Occurrence(node.clone(), binding),
                suffix: Vec::new(),
            });
        }
    }

    pub(super) const fn is_valid(&self) -> bool {
        matches!(self.validity, ReferenceValidity::Valid)
    }

    /// [REF-1] one further step below every path this reference names, which
    /// is how a payload binder names the scrutinee path extended by its own
    /// payload step [OWN-13].
    ///
    /// The selection is checked under the current refinement [STATE-2];
    /// its existing place does not depend on that fact's lexical extent.
    pub(super) fn extend(&mut self, step: PlaceStep) {
        if let Some(selection) = &mut self.selection {
            selection.extend(step);
        }
        self.paths = self.paths.below([step]);
    }

    /// [REF-2] invalidation is a fact about the whole reference: a path set
    /// with one invalidated member is invalid, because every check on the
    /// binding must hold for every member of the set [REF-1].
    pub(super) fn invalidate(&mut self, event: InvalidationEvent) {
        if self.is_valid() {
            self.validity = ReferenceValidity::Invalid(event);
        }
    }

    /// Keeps one more question the reference's validity rests on, once.
    fn preserve(&mut self, preservation: &Rc<Preservation>) {
        if !self.preservations.contains(preservation) {
            self.preservations.push(Rc::clone(preservation));
        }
    }

    /// [REF-1] the join of two incoming edges: the union of the path sets,
    /// and the meet of the validity facts, because a check must hold on every
    /// incoming edge.
    ///
    /// An index one edge superseded is superseded after the join too, in the
    /// paths and the key sets alike, so the same capture on both edges stays
    /// one member rather than two.
    pub(super) fn join(&mut self, other: &Self) {
        if !self
            .selection
            .as_ref()
            .zip(other.selection.as_ref())
            .is_some_and(|(left, right)| left.same_target(right))
        {
            self.selection = None;
        }
        let paths = self.paths.or(&other.paths);
        let anchors = self.anchors.or(&other.anchors);
        let superseded = [&paths, &anchors]
            .into_iter()
            .flat_map(Places::superseded_captures)
            .map(|(capture, term)| (Some(capture), term))
            .collect::<Vec<_>>();
        self.paths = paths.superseding(&superseded);
        self.anchors = anchors.superseding(&superseded);
        if let ReferenceValidity::Invalid(event) = &other.validity {
            self.invalidate(event.clone());
        }
        for preservation in &other.preservations {
            self.preserve(preservation);
        }
        for dependency in &other.loop_dependencies {
            if !self.loop_dependencies.contains(dependency) {
                self.loop_dependencies.push(*dependency);
            }
        }
    }

    /// Marks this outer reference as one of a loop header's incoming values.
    /// Only a holder whose source body may rebind it takes the header's
    /// description [`Checker::enter_loop_reference_summary`]; every other
    /// holder retains its exact path precision.
    pub(super) fn enter_loop_header(&mut self, token: LoopReferenceToken, rebound: bool) {
        if !self.loop_dependencies.contains(&token) {
            self.loop_dependencies.push(token);
        }
        if rebound {
            self.selection = Some(ReferenceSelection::Choice {
                origin: ReferenceSelectionOrigin::Loop(token),
                suffix: Vec::new(),
            });
        }
    }

    pub(super) fn loop_dependencies(&self) -> &[LoopReferenceToken] {
        &self.loop_dependencies
    }

    /// Eliminates one completed loop's header variable from this reference.
    /// A failed dependency invalidates the reference with the event that made
    /// the arbitrary backedge invalid. A successful dependency is replaced
    /// by the still-open outer-loop variables its equation depends on.
    pub(super) fn resolve_loop_dependency(
        &mut self,
        token: LoopReferenceToken,
        resolution: Result<(&[LoopReferenceToken], &[Rc<Preservation>]), &InvalidationEvent>,
    ) {
        if !self.loop_dependencies.contains(&token) {
            return;
        }
        self.loop_dependencies
            .retain(|candidate| *candidate != token);
        match resolution {
            Ok((dependencies, preservations)) => {
                for preservation in preservations {
                    self.preserve(preservation);
                }
                for dependency in dependencies {
                    if !self.loop_dependencies.contains(dependency) {
                        self.loop_dependencies.push(*dependency);
                    }
                }
            }
            Err(event) => self.invalidate(event.clone()),
        }
    }

    /// Whether the alternatives still belong to the entering static shapes,
    /// before unknown-depth widening becomes necessary [REF-1].
    ///
    /// Two shapes agree when their roots agree and their step kinds agree
    /// step for step, ignoring captured index and endpoint values.
    #[cfg(test)]
    pub(super) fn shape_agrees_with(&self, other: &Self) -> bool {
        let others = other.paths.list(Listing::Rejection);
        self.paths
            .list(Listing::Rejection)
            .iter()
            .all(|left| others.iter().any(|right| path_shapes_agree(left, right)))
    }
}

/// The unknown steps below a key set a rebound holder follows.
const fn key_set_target(token: LoopReferenceToken) -> DescendantTarget {
    DescendantTarget {
        loop_id: token.loop_id,
        holder: token.owner,
        ty: CheckedType::KeySet,
        range: false,
        readonly: false,
        frozen_content: false,
    }
}

/// The locations `places` give the header of `token`'s loop, with the
/// identities and the target they have there; `target` gives the target with
/// the restrictions one place crosses [REF-1].
///
/// A root has one location: the one shape of its places, or a cover of their
/// common prefix.
fn loop_header_locations(
    places: &Places,
    token: LoopReferenceToken,
    positions: &mut HeaderPositions,
    mut target: impl FnMut(&ResolvedPlace) -> Result<DescendantTarget, CheckStop>,
) -> Result<Vec<LoopReferenceLocation>, CheckStop> {
    let mut locations = Vec::new();
    for described in places.described() {
        let mut path = described
            .path
            .loop_carried(token.loop_id, token.owner, positions)?;
        let mut joined: Option<DescendantTarget> = None;
        for crossed in &described.crossed {
            let one = target(crossed)?;
            joined = Some(joined.map_or(one, |joined| DescendantTarget {
                readonly: joined.readonly || one.readonly,
                frozen_content: joined.frozen_content || one.frozen_content,
                ..one
            }));
        }
        let Some(joined) = joined else {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        };
        if !described.whole {
            path.path.push(PlaceStep::Descendant(joined));
        }
        // Two of the set's roots are one root here where they differ
        // only in the storage they share [SHARE-2].
        LoopReferenceSummary::contribute(
            &mut locations,
            LoopReferenceLocation {
                path,
                target: joined,
            },
        );
    }
    Ok(locations)
}

/// Whether two resolved paths have one static shape [REF-1].
fn path_shapes_agree(left: &ResolvedPlace, right: &ResolvedPlace) -> bool {
    left.root == right.root
        && left.path.len() == right.path.len()
        && left
            .path
            .iter()
            .zip(&right.path)
            .all(|(left, right)| step_shapes_agree(*left, *right))
}

const fn step_shapes_agree(left: PlaceStep, right: PlaceStep) -> bool {
    match (left, right) {
        (PlaceStep::Descendant(left), PlaceStep::Descendant(right)) => {
            left.loop_id.0 == right.loop_id.0 && left.holder.0 == right.holder.0
        }
        (PlaceStep::Field(left), PlaceStep::Field(right)) => left == right,
        (PlaceStep::Deref, PlaceStep::Deref) => true,
        (
            PlaceStep::Payload {
                variant: left_variant,
                field: left_field,
            },
            PlaceStep::Payload {
                variant: right_variant,
                field: right_field,
            },
        ) => left_variant == right_variant && left_field == right_field,
        // An index, a range or a selection of entries is exactly what a
        // loop-carried rebinding may move, so two of them agree in shape
        // whatever they captured.
        (PlaceStep::Index(_), PlaceStep::Index(_))
        | (PlaceStep::Entries(_), PlaceStep::Entries(_))
        | (PlaceStep::Page(_), PlaceStep::Page(_))
        | (PlaceStep::Range(_), PlaceStep::Range(_)) => true,
        (PlaceStep::Part(left), PlaceStep::Part(right)) => matches!(
            (left, right),
            (
                super::super::places::WindowPart::Next,
                super::super::places::WindowPart::Next
            ) | (
                super::super::places::WindowPart::Last,
                super::super::places::WindowPart::Last
            ) | (
                super::super::places::WindowPart::Filled,
                super::super::places::WindowPart::Filled
            ) | (
                super::super::places::WindowPart::Free,
                super::super::places::WindowPart::Free
            )
        ),
        (PlaceStep::Measure(left), PlaceStep::Measure(right)) => left as u8 == right as u8,
        _ => false,
    }
}

/// The value a position requires of its operand [TYPE-5, TYPE-7].
///
/// A reference is read bare [TYPE-7], so a position that needs the referent
/// states what it needs and takes the path the reference names; there is no
/// read-through operation to insert.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum RequiredReferent {
    /// A position requires one exact value type, as counted endpoints require
    /// `own u64` [TYPE-5].
    Exact(CheckedType),
    /// A `match` scrutinee requires an enum value [OWN-13, ERR-2].
    Enum,
    /// An index root requires directly indexable storage [OP-4].
    IndexableStorage,
}

impl<'unit> Checker<'_, 'unit> {
    /// The [EFF-1] canonical row for one exhibited set: remove entries that
    /// another entry covers. Acyclic [EFF-2] repairs use it directly; recursive
    /// repairs close the captured call equations before choosing a row.
    ///
    /// The exhibited set records each access as the body made it, so it can
    /// hold a read and a write of one path, or a write of a whole parameter
    /// beside a write below it. A `writes` entry states every access at or
    /// below its path, so [EFF-1] refuses any entry it covers, and a `reads`
    /// entry covered by another `reads` entry adds nothing to the row. What
    /// remains is exact: every entry is an exhibited path, EFF-2 admits it in
    /// both directions, and EFF-1 admits it as written. Two entries left on one
    /// parameter either overlap at every position, which [EFF-5] does not
    /// compare, or overlap only for some position values, which the call's
    /// own proof decides.
    pub(super) fn suggested_effect_row(exhibited: &EffectRow) -> EffectRow {
        let mut suggested = EffectRow::PURE;
        for path in &exhibited.writes {
            let covered = exhibited
                .writes
                .iter()
                .any(|entry| entry != path && effect_path_covers(entry, path));
            if !covered {
                suggested.add_write(path.clone());
            }
        }
        for path in &exhibited.reads {
            let covered_by_write = exhibited
                .writes
                .iter()
                .any(|entry| effect_path_covers(entry, path));
            let covered_by_read = exhibited
                .reads
                .iter()
                .any(|entry| entry != path && effect_path_covers(entry, path));
            if !covered_by_write && !covered_by_read {
                suggested.add_read(path.clone());
            }
        }
        suggested
    }

    /// [REF-1, REF-2] forms the header's description of a rebound holder from
    /// the paths and anchors that enter it and what the rebindings of its loop
    /// added, and returns its paths and its anchors.
    pub(super) fn enter_loop_reference_summary(
        &mut self,
        check_context: &CheckContext<'_>,
        token: LoopReferenceToken,
        ty: CheckedType,
        reference: &ReferenceInfo,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<(Places, Places), CheckStop> {
        let paths = self.loop_reference_locations(check_context, token, ty, reference, bindings)?;
        let anchors = self.loop_anchor_locations(token, reference)?;
        let summary = self.body.loop_reference_summaries.entry(token).or_default();
        summary.paths.enter(paths);
        summary.anchors.enter(anchors);
        Ok((
            self.types.places.all(&summary.paths.paths()),
            self.types.places.all(&summary.anchors.paths()),
        ))
    }

    /// [REF-1, REF-2] joins a rebinding that reaches the header into its
    /// description, and returns whether that changed it: one root is added
    /// once, and a differing shape becomes a cone whose finite prefix can
    /// only shorten. Repeated visits cannot unroll its unknown tail or mint
    /// additional captured identities. A loop whose header this visit has not
    /// described takes nothing.
    pub(super) fn add_loop_reference_rebinding(
        &mut self,
        check_context: &CheckContext<'_>,
        token: LoopReferenceToken,
        ty: CheckedType,
        reference: &ReferenceInfo,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<bool, CheckStop> {
        if !self.body.loop_reference_summaries.contains_key(&token) {
            return Ok(false);
        }
        let paths = self.loop_reference_locations(check_context, token, ty, reference, bindings)?;
        let anchors = self.loop_anchor_locations(token, reference)?;
        let Some(summary) = self.body.loop_reference_summaries.get_mut(&token) else {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        };
        let mut changed = false;
        for location in paths {
            changed |= summary.paths.add(location);
        }
        for location in anchors {
            changed |= summary.anchors.add(location);
        }
        Ok(changed)
    }

    /// The paths as the header describes them.
    fn loop_reference_locations(
        &mut self,
        check_context: &CheckContext<'_>,
        token: LoopReferenceToken,
        ty: CheckedType,
        reference: &ReferenceInfo,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<Vec<LoopReferenceLocation>, CheckStop> {
        let types = &self.types;
        loop_header_locations(
            &reference.paths,
            token,
            &mut self.body.loop_header_positions,
            |path| {
                let (readonly, frozen_content) =
                    types.loop_reference_restrictions(check_context, path, bindings)?;
                Ok(DescendantTarget {
                    loop_id: token.loop_id,
                    holder: token.owner,
                    ty,
                    range: reference.kind == ReferenceKind::Range,
                    readonly,
                    frozen_content,
                })
            },
        )
    }

    /// The anchors as the header describes them. A target is the key set the
    /// holder follows [SHARE-2], which the holder reaches no write through, so
    /// it carries no restriction.
    fn loop_anchor_locations(
        &mut self,
        token: LoopReferenceToken,
        reference: &ReferenceInfo,
    ) -> Result<Vec<LoopReferenceLocation>, CheckStop> {
        loop_header_locations(
            &reference.anchors,
            token,
            &mut self.body.loop_header_positions,
            |_| Ok(key_set_target(token)),
        )
    }

    /// [REF-2] the validity judgment at one use of a reference binding.
    pub(super) fn check_reference_valid(
        &mut self,
        local: &LocalBinding,
        node: NodeId,
    ) -> Result<(), CheckStop> {
        let Some(reference) = &local.reference else {
            return Ok(());
        };
        self.check_reference_info_valid(local.declaration, reference, node)
    }

    pub(super) fn check_reference_info_valid(
        &mut self,
        declaration: DeclarationId,
        reference: &ReferenceInfo,
        node: NodeId,
    ) -> Result<(), CheckStop> {
        self.body.note_update_reference_use(declaration, node);
        match &reference.validity {
            ReferenceValidity::Invalid(event) => self.types.declarations.issue_node(
                SemanticRule::Ref2,
                node,
                SemanticIssueKind::InvalidReferenceUse {
                    binder: self.types.declarations.declaration_spelling(declaration)?,
                    event: event.phrase(),
                    mechanical_fix: event.repair().to_owned(),
                },
            ),
            ReferenceValidity::Valid if !reference.loop_dependencies().is_empty() => {
                // The one-pass checker does not yet know which arbitrary
                // backedge reaches this use. Retain the complete owner-tagged
                // dependency set; the owning loop solves it over its entry
                // and every executable backedge before publishing the checked
                // function. The function driver rejects any dependency that
                // survives its function-local loop-id namespace.
                self.body
                    .deferred_loop_reference_uses
                    .push(DeferredLoopReferenceUse {
                        node,
                        declaration,
                        dependencies: reference.loop_dependencies().to_vec(),
                        preservations: reference.preservations.clone(),
                    });
                Ok(())
            }
            ReferenceValidity::Valid => {
                self.demand_reference_preservations(node, declaration, &reference.preservations)
            }
        }
    }

    pub(super) fn demand_reference_preservations(
        &mut self,
        node: NodeId,
        declaration: DeclarationId,
        preservations: &[Rc<Preservation>],
    ) -> Result<(), CheckStop> {
        let used = self.types.declarations.tree.path(node)?.clone();
        for preservation in preservations {
            self.body.open_pairs.push(OpenPairs {
                site: preservation.site.clone(),
                rule: OpenRule::Preserved {
                    preservation: Rc::clone(preservation),
                    used: used.clone(),
                    binder: self.types.declarations.declaration_spelling(declaration)?,
                },
                names: EventNames::default(),
            });
        }
        Ok(())
    }

    /// [OP-10, REF-2] invalidate a window's selections at take_back,
    /// remove_at, clear or an origin shift, independently of any numeric
    /// bound.
    /// Other boundary calls use `preserve_window_references` to retain their
    /// post-call proof query.
    pub(super) fn invalidate_window_references(
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        window: &Places,
        shifts_origin: bool,
    ) {
        HandleWatch::observe(bindings, window);
        for reference in bindings
            .values_mut()
            .flat_map(|local| local.reference.iter_mut())
        {
            // The subject is a reference *into* the window, formed under a
            // selection bound: `&r[i]` under `i < r.len` and
            // `&r[lo..hi]` under `hi <= r.len` [REF-4]. A reference to the
            // window itself names the window whatever its boundary is, and a
            // callee that received one and moved that boundary still holds
            // it.
            if window.any(&reference.paths, &Comparison::WINDOW, |meeting| {
                // [STATE-1, REF-2] a descriptor field names no element
                // selected under a bound. A boundary move writes its
                // contents and preserves its selected storage.
                let descriptor = !shifts_origin && meeting.is_descriptor();
                !descriptor && meeting.may_be_prefix(false)
            }) {
                reference.invalidate(InvalidationEvent::WindowBoundaryMoved);
            }
        }
    }

    /// [REF-2] the scope-exit half: every reference whose path starts at a
    /// local variable whose scope ends here becomes invalid, and so does
    /// every reference through a place that scope's compiler-derived release
    /// reaches [STOR-3].
    pub(super) fn invalidate_references_leaving_scope(
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        leaving: &[BindingId],
    ) {
        for reference in bindings
            .values_mut()
            .flat_map(|local| local.reference.iter_mut())
        {
            reference.end_with_scopes(leaving);
        }
    }

    /// [REF-1] `&p` where `p` is a reference variable, and [REF-4] the whole
    /// `borrow_expr` judgment.
    ///
    /// `borrow_expr := "&" place` [GRAM-5]: there is no permission marker, no
    /// region, and no other qualifier, so the judgment is exactly the path
    /// resolution plus [REF-4]'s range-formation obligations.
    pub(super) fn check_borrow(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
    ) -> Result<TypedExpression, CheckStop> {
        let carrier = self
            .types
            .declarations
            .tree
            .parent(node)?
            .filter(|parent| {
                self.types.declarations.tree.production(*parent) == Ok(Production::Atom)
            })
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        let place_node = self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::Place)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        let mut formed =
            self.check_place_borrow(context, carrier, node, place_node, bindings, loop_depth)?;
        if formed.expression.formation_reads_place()
            && let Some(reference) = &formed.reference
        {
            for path in self.effect_paths_for_place(&reference.paths, bindings) {
                formed.effects.add_read(path);
            }
        }
        Ok(formed)
    }

    /// The [REF-1, REF-4] judgment of `&place`, for the `place` under
    /// `place_node`: `carrier` names the formed reference as an expression
    /// and `site` is the node a rejection of the formation as a whole cites.
    /// A `borrow_expr` and an `atomic_stmt`'s target [SHARE-2] share it.
    pub(super) fn check_place_borrow(
        &mut self,
        context: FunctionContext<'_, '_>,
        carrier: NodeId,
        site: NodeId,
        place_node: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
    ) -> Result<TypedExpression, CheckStop> {
        let formed = self.check_place_borrow_through(
            context,
            carrier,
            site,
            place_node,
            bindings,
            loop_depth,
            None,
            LexicalUseRole::PlaceBase,
        )?;
        // [OP-12, REF-2] the storage an update took holds no value to name.
        if let Some(reference) = &formed.reference {
            self.check_commit_places_live(&reference.paths, site)?;
        }
        Ok(formed)
    }

    /// The borrow of the place under `place_node`, or of the storage below its
    /// written prefix `supplied_suffixes`: the base a direct access selects,
    /// which forms no reference [OP-4].
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_place_borrow_through(
        &mut self,
        context: FunctionContext<'_, '_>,
        carrier: NodeId,
        site: NodeId,
        place_node: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
        supplied_suffixes: Option<&[NodeId]>,
        root_role: LexicalUseRole,
    ) -> Result<TypedExpression, CheckStop> {
        let FunctionContext { check_context, .. } = context;
        let pbase = self
            .types
            .declarations
            .tree
            .first_child_with(place_node, Production::Pbase)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        // `^` is an ordinary source path step [TYPE-7], so a `borrow_expr` over
        // one is an ordinary formation; the root of the complete path is what
        // decides the judgment.
        //
        // [REF-1] a place that goes through a reference variable is written
        // under that step — `&p^`, `&p^[i]` — and resolving the
        // step replaces it with the path the reference names. The root of the
        // complete path is therefore that reference variable itself, which is
        // what the reference-root replacement below already reads, so the two
        // spellings reach one judgment and one representation.
        let suffixes = self
            .types
            .declarations
            .tree
            .children_with(place_node, Production::Psuffix)?;
        let forms_reference = supplied_suffixes.is_none();
        let suffixes = supplied_suffixes.unwrap_or(&suffixes);
        let written_suffixes = suffixes;
        let written_deref = self.types.declarations.tree.reference_step(suffixes)? == Some(0);
        let suffixes = if written_deref {
            &suffixes[1..]
        } else {
            suffixes
        };
        // [TYPE-7] whether a step is written after the root.
        let written_steps = !suffixes.is_empty();
        let root_use = self
            .types
            .declarations
            .use_at(check_context, pbase, root_role)?;
        let (root, root_type, root_binding) = match root_use.target() {
            ResolvedTarget::Source {
                declaration,
                class: DeclarationClass::NamedConst,
            } => {
                let constant = *self
                    .types
                    .constants
                    .get(&declaration)
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                (
                    PlaceRoot::Constant(constant),
                    self.types.constant(constant)?.ty,
                    None,
                )
            }
            ResolvedTarget::Source {
                declaration,
                class: DeclarationClass::Value,
            } => {
                let local = bindings
                    .get(&declaration)
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                // [REF-1] a reference variable is not storage of its own, so
                // `&r` where `r` is one has no path to name that `r` does not
                // already name.
                if local.reference.is_some()
                    && !written_deref
                    && self.types.declarations.tree.children(pbase)?.is_empty()
                {
                    let suffixes = self
                        .types
                        .declarations
                        .tree
                        .children_with(place_node, Production::Psuffix)?;
                    if suffixes.is_empty() {
                        return self.types.declarations.issue_node(
                            SemanticRule::Ref1,
                            site,
                            SemanticIssueKind::ReferenceToReferenceVariable {
                                mechanical_fix: REF1_NAME_THE_PATH,
                            },
                        );
                    }
                }
                self.types.declarations.require_live(local, place_node)?;
                self.check_reference_valid(local, place_node)?;
                (
                    PlaceRoot::Binding(local.binding),
                    local.ty,
                    Some(local.clone()),
                )
            }
            _ => {
                return self
                    .types
                    .declarations
                    .unsupported(UnsupportedSemanticFeature::ReferenceFormation, place_node);
            }
        };
        if written_deref
            && root_binding
                .as_ref()
                .is_some_and(|local| local.mode.is_range())
        {
            self.types
                .declarations
                .check_range_referent(written_suffixes[0])?;
        }
        // [REF-1, TYPE-7] forming another reference still writes the step
        // through a reference holder; resolving the path grants no omission.
        if !written_deref
            && written_steps
            && root_binding
                .as_ref()
                .is_some_and(|local| local.mode.is_reference())
        {
            return self.types.declarations.issue_node(
                SemanticRule::Type7,
                place_node,
                SemanticIssueKind::MissingDereference {
                    mechanical_fix: "write `p^` before selecting a member or element".to_owned(),
                },
            );
        }
        if written_deref
            && !root_binding
                .as_ref()
                .is_some_and(|local| local.mode.is_reference())
        {
            return self.types.declarations.issue_node(
                SemanticRule::Type7,
                place_node,
                SemanticIssueKind::MissingDereference {
                    mechanical_fix: "apply `^` only to a reference; name an owned place as itself"
                        .to_owned(),
                },
            );
        }
        let length_prefix = if let Some((&last, prefix)) = written_suffixes.split_last()
            && self.types.declarations.tree.source_spelling(last)? == ".len"
        {
            Some(prefix)
        } else {
            None
        };
        // A terminal range can supply its length. Every earlier range still
        // needs a valid projection before the measure's base is classified.
        self.check_range_suffix_uses(length_prefix.unwrap_or(written_suffixes), true)?;
        // [MSR-1] `pages` is admitted in a page-count read, not in a
        // borrow of that derived observation. Judge its containing type so
        // an ordinary source struct's fields named `pages` and `len` keep
        // their ordinary [REF-1] meaning.
        if let Some(prefix) = length_prefix
            && let Some((&pages, base)) = prefix.split_last()
            && self.types.declarations.tree.source_spelling(pages)? == ".pages"
        {
            let selected =
                match self.selected_place_shape(context, place_node, base, bindings, root_role)? {
                    Some(shape) if !shape.run => Some(shape.ty),
                    Some(_) => None,
                    None => {
                        let (_, selected, _) = self.resolve_storage_path(
                            context,
                            &base[usize::from(written_deref)..],
                            root_type,
                            bindings,
                            loop_depth,
                        )?;
                        Some(selected)
                    }
                };
            if matches!(
                selected,
                Some(CheckedType::Window {
                    shape: WindowShape::Paged,
                    ..
                })
            ) {
                return self.derived_measure_borrow(place_node);
            }
        }
        // [MSR-1] a range holder and a selected run expose a length
        // observation without a field declaration. Classify the prefix by
        // its declared shape so an element's declared len remains borrowable.
        if let Some(prefix) = length_prefix
            && self
                .selected_place_shape(context, place_node, prefix, bindings, root_role)?
                .is_some_and(|shape| shape.run)
        {
            return self.derived_measure_borrow(place_node);
        }
        // A final range suffix forms a range reference. An earlier range
        // suffix supplies a run to the ordinary element projection below.
        if let Some(&last) = suffixes.last()
            && matches!(
                self.types.declarations.tree.place_suffix(last)?,
                crate::syntax::views::PlaceSuffix::Range { .. }
            )
        {
            return self.check_range_formation(
                context,
                carrier,
                place_node,
                last,
                &written_suffixes[..written_suffixes.len() - 1],
                root,
                root_type,
                root_binding.as_ref(),
                written_deref,
                bindings,
                loop_depth,
            );
        }
        // [REF-1, REF-4, OP-4] borrowing one element through a range names
        // that element place. The range's checked type is its element type,
        // so sending this suffix through the ordinary storage-path walk
        // would incorrectly ask whether T itself is an indexable base.
        let direct_range = if let Some(last) = self
            .types
            .declarations
            .tree
            .last_subscript(written_suffixes)?
        {
            let last =
                self.run_element_subscript(context, place_node, written_suffixes, bindings, last)?;
            if last > 0 {
                self.selected_run_place(
                    context,
                    place_node,
                    &written_suffixes[..last],
                    bindings,
                    loop_depth,
                    root_role,
                )?
                .map(|range| (range, last))
            } else {
                None
            }
        } else {
            None
        };
        let range_base = if let Some((range, last)) = direct_range {
            Some((
                range.root,
                range.resolved.members,
                range.offsets,
                &written_suffixes[last..],
            ))
        } else if written_deref
            && root_binding
                .as_ref()
                .is_some_and(|local| local.mode.is_range())
        {
            let local = root_binding
                .as_ref()
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            Some((
                CheckedRangeRoot {
                    formation: None,
                    root: PlaceRoot::Binding(local.binding),
                    element: self.types.intern_element(local.ty)?,
                    element_type: local.ty,
                    proof_base: self.body.exact_description(local),
                },
                local
                    .reference
                    .as_ref()
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?
                    .paths
                    .clone(),
                super::expressions::flat_storage::CarriedOperands::default(),
                suffixes,
            ))
        } else {
            None
        };
        if let Some((range, bases, formation_operands, suffixes)) = range_base
            && let Some(first) = suffixes.first()
            && let crate::syntax::views::PlaceSuffix::Index {
                offset: offset_node,
            } = self.types.declarations.tree.place_suffix(*first)?
        {
            let mut probe = bindings.clone();
            let offset = self.check_atom(context, offset_node, &mut probe, loop_depth)?;
            self.check_place_offset(offset_node, &offset)?;
            let captured = self
                .body
                .note_capture(self.captured_of(offset_node, &offset.expression), bindings);
            let (path, ty, mut carried, selection) = self.resolve_borrow_storage(
                context,
                &suffixes[1..],
                range.element_type,
                bindings,
                loop_depth,
            )?;
            let places = bases.below(
                std::iter::once(PlaceStep::Index(captured))
                    .chain(path.iter().map(CheckedPlaceStep::place_step)),
            );
            carried.effects = formation_operands.effects.union(carried.effects);
            carried.accesses.extend(formation_operands.accesses);
            let place = Box::new(crate::semantic::CheckedRangeElementPlace {
                root: range,
                offset: offset.expression,
                path,
                ty,
                obligation: self.types.declarations.tree.path(*first)?.clone(),
                target_domain: CheckedTargetDomainObligation::ElementAddress,
                captured,
            });
            if let Some(selection) = selection {
                let element = place
                    .element()
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                carried.effects = offset.effects.union(carried.effects);
                carried.accesses.extend(offset.accesses);
                return self.check_segment_borrow(
                    context,
                    carrier,
                    selection,
                    crate::semantic::CheckedSegmentSource::Element(place),
                    element,
                    carried,
                    forms_reference,
                    root_binding.as_ref(),
                    bindings,
                    loop_depth,
                );
            }
            let writable = self.reference_row_writes(context.function, &places, bindings);
            let mut reference = ReferenceInfo::formed(
                ReferenceKind::Single,
                places.clone(),
                root_binding
                    .as_ref()
                    .and_then(|local| local.reference.as_ref()),
            );
            self.follow_key_set(&mut reference, &place.path, bindings)?;
            let expression = CheckedExpression::BorrowRangeIndex {
                carrier: self.types.declarations.tree.path(carrier)?.clone(),
                place,
                writable,
                write_places: places.clone(),
            };
            let effects = offset.effects.union(carried.effects);
            let mut accesses = offset
                .accesses
                .into_iter()
                .map(PlaceAccess::operand)
                .collect::<Vec<_>>();
            accesses.extend(carried.accesses.into_iter().map(PlaceAccess::operand));
            accesses.push(PlaceAccess {
                place: places.clone(),
                role: AccessRole::Selected,
            });
            reference.selection =
                Some(self.payload_selection_identity(&expression, &places, carrier, bindings)?);
            return Ok(TypedExpression {
                expression,
                mode: CheckedMode::Reference,
                reference: Some(reference),
                reference_value: true,
                effects,
                accesses,
            });
        }
        if let Some(position) = self
            .types
            .declarations
            .tree
            .range_suffix_position(suffixes)?
        {
            return self.types.declarations.issue_node(
                SemanticRule::Op4,
                suffixes[position],
                SemanticIssueKind::type_mismatch(
                    RUN_SELECTOR_USES,
                    "another use of the run selector",
                ),
            );
        }
        // [STATE-1] retain the exact reference root for proof identity.
        let proof_base = root_binding
            .as_ref()
            .and_then(|local| self.body.exact_description(local));
        let (path, ty, carried, selection) =
            self.resolve_borrow_storage(context, suffixes, root_type, bindings, loop_depth)?;
        if let Some(selection) = selection {
            let element = match ty {
                CheckedType::Segments { element } | CheckedType::Window { element, .. } => element,
                _ => return Err(SemanticCompilerFailure::InvalidResolution.into()),
            };
            return self.check_segment_borrow(
                context,
                carrier,
                selection,
                crate::semantic::CheckedSegmentSource::Storage(CheckedContainerRoot {
                    root,
                    path,
                    ty,
                    proof_base,
                }),
                element,
                carried,
                forms_reference,
                root_binding.as_ref(),
                bindings,
                loop_depth,
            );
        }
        let place = ResolvedPlace {
            atomic_aliases: Vec::new(),
            root,
            path: path.iter().map(CheckedPlaceStep::place_step).collect(),
        };
        // [REF-1] the written steps continue the path the root names, so a
        // reference root is replaced by every path it may name before any
        // validity, overlap or effect judgment reads the formation.
        let places = self.named_places(root_binding.as_ref(), &place);
        let mut reference = ReferenceInfo::formed(
            ReferenceKind::Single,
            places.clone(),
            root_binding
                .as_ref()
                .and_then(|local| local.reference.as_ref()),
        );
        self.follow_key_set(&mut reference, &path, bindings)?;
        let kind = ReferenceKind::Single;
        // Retain the point-current ownership judgment, not the function-wide
        // union of a rebound holder's origins. Lowering refines captured places from their completed statements' write footprints.
        let writable = self.reference_row_writes(context.function, &places, bindings);
        let expression = CheckedExpression::BorrowAddressed {
            carrier: self.types.declarations.tree.path(carrier)?.clone(),
            root: CheckedContainerRoot {
                root,
                path,
                ty,
                proof_base,
            },
            writable,
            write_places: places.clone(),
        };
        reference.selection =
            Some(self.payload_selection_identity(&expression, &places, carrier, bindings)?);
        let mut accesses = carried
            .accesses
            .into_iter()
            .map(PlaceAccess::operand)
            .collect::<Vec<_>>();
        accesses.push(PlaceAccess {
            place: places.clone(),
            role: AccessRole::Selected,
        });
        Ok(TypedExpression {
            expression,
            mode: match kind {
                ReferenceKind::Single => CheckedMode::Reference,
                ReferenceKind::Range => CheckedMode::Range,
            },
            reference: Some(reference),
            reference_value: true,
            effects: carried.effects,
            accesses,
        })
    }

    /// [MSR-1] reject the complete path, naming its by-value observation.
    fn derived_measure_borrow<T>(&self, place: NodeId) -> Result<T, CheckStop> {
        let spelling = self.types.declarations.tree.source_spelling(place)?;
        self.types.declarations.issue_node(
            SemanticRule::Msr1,
            place,
            SemanticIssueKind::BorrowOfDerivedMeasure {
                mechanical_fix: super::repairs::derived_measure_borrow(&spelling),
            },
        )
    }

    /// Resolve storage and leave a terminal segment/page selector to REF-4.
    fn resolve_borrow_storage(
        &mut self,
        context: FunctionContext<'_, '_>,
        suffixes: &[NodeId],
        root_type: CheckedType,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
    ) -> Result<
        (
            Vec<CheckedPlaceStep>,
            CheckedType,
            super::expressions::flat_storage::CarriedOperands,
            Option<NodeId>,
        ),
        CheckStop,
    > {
        let (prefix, last) = match suffixes.split_last() {
            Some((last, prefix)) => (prefix, Some(*last)),
            None => (suffixes, None),
        };
        let page_prefix = prefix.last().is_some_and(|suffix| {
            self.types
                .declarations
                .tree
                .source_spelling(*suffix)
                .is_ok_and(|text| text == ".pages")
        });
        let storage_prefix = if page_prefix {
            &prefix[..prefix.len() - 1]
        } else {
            prefix
        };
        let (mut path, mut ty, mut carried) =
            self.resolve_storage_path(context, storage_prefix, root_type, bindings, loop_depth)?;
        if page_prefix {
            if let (
                Some(last),
                CheckedType::Window {
                    shape: WindowShape::Paged,
                    ..
                },
            ) = (last, ty)
                && self
                    .types
                    .declarations
                    .tree
                    .subscript_offset(last)?
                    .is_some()
            {
                return Ok((path, ty, carried, Some(last)));
            }
            // An ordinary source field named pages keeps the ordinary member walk.
            let (rest, selected, more) = self.resolve_storage_path(
                context,
                &prefix[prefix.len() - 1..],
                ty,
                bindings,
                loop_depth,
            )?;
            path.extend(rest);
            carried.effects = carried.effects.union(more.effects);
            carried.accesses.extend(more.accesses);
            ty = selected;
        }
        let ty = match (last, ty) {
            (Some(last), CheckedType::Segments { .. })
                if self.segment_selection(last)?.is_some() =>
            {
                return Ok((path, ty, carried, Some(last)));
            }
            (Some(last), ty) => {
                let previous = self.body.table_set_borrow.replace(last);
                let resolved =
                    self.resolve_storage_path(context, &[last], ty, bindings, loop_depth);
                self.body.table_set_borrow = previous;
                let (rest, ty, more) = resolved?;
                path.extend(rest);
                carried.effects = carried.effects.union(more.effects);
                carried.accesses.extend(more.accesses);
                ty
            }
            (None, ty) => ty,
        };
        Ok((path, ty, carried, None))
    }

    /// [SHARE-2] where `path` ends at the entries of a key set, `reference`
    /// follows the set, one step inside so that a write of the set itself
    /// ends the reference, and what the reference the set is reached through
    /// follows.
    fn follow_key_set(
        &self,
        reference: &mut ReferenceInfo,
        path: &[CheckedPlaceStep],
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<(), CheckStop> {
        if let Some(CheckedPlaceStep::Subscript(index)) = path.last()
            && index.selects_entries()
        {
            let keys = crate::semantic::places::named_place(&index.offset)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            let key_place = ResolvedPlace {
                atomic_aliases: Vec::new(),
                root: keys.root,
                path: keys.steps.into_iter().chain(keys.suffix).collect(),
            };
            let keys = match keys.root {
                PlaceRoot::Binding(root) => bindings.values().find(|local| local.binding == root),
                PlaceRoot::Constant(_) => None,
            };
            let set = self
                .named_places(keys, &key_place)
                .below([PlaceStep::Index(CapturedValue::unknown())]);
            let inherited = keys
                .and_then(|local| local.reference.as_ref())
                .map(|reference| reference.anchors.clone());
            let own = std::mem::take(&mut reference.anchors);
            reference.anchors = Places::join([own, set].into_iter().chain(inherited));
        }
        Ok(())
    }

    /// [REF-1] every place `place` names: a reference root is replaced by
    /// every path the reference `root` holds may name, with the written steps
    /// below.
    fn named_places(&self, root: Option<&LocalBinding>, place: &ResolvedPlace) -> Places {
        match root.and_then(|local| local.reference.as_ref()) {
            Some(reference) => reference.paths.below(place.path.iter().copied()),
            None => self.types.places.one(place),
        }
    }

    /// Which selection of a `Segments<T>` place one suffix writes: `Some(true)`
    /// for a segment subscript `[i]`, `Some(false)` for the member `all`, and
    /// `None` for any other suffix [TYPE-9].
    fn segment_selection(&self, suffix: NodeId) -> Result<Option<bool>, CheckStop> {
        Ok(match self.types.declarations.tree.place_suffix(suffix)? {
            crate::syntax::views::PlaceSuffix::Index { .. } => Some(true),
            crate::syntax::views::PlaceSuffix::Member(_) => (self
                .types
                .declarations
                .deferred_use_at(suffix, crate::DeferredUseRole::ProjectedField)?
                .spelling()
                == SEGMENTS_ALL)
                .then_some(false),
            crate::syntax::views::PlaceSuffix::Dereference
            | crate::syntax::views::PlaceSuffix::Range { .. } => None,
        })
    }

    /// [REF-4, TYPE-9] `&s[i]`, the range reference over segment i under
    /// `i < s.len` [OP-4], or `&s.all`, the range reference over every
    /// element in segment order.
    ///
    /// Segment i is named as the `Segments` place extended by an index step,
    /// so two segments with distinct offsets are distinct storage exactly as
    /// two array elements are [OWN-7]. The run of every element is named by
    /// a range step whose bounds no relation names, so it overlaps every
    /// segment; one formation's run is one run wherever it is used.
    #[allow(clippy::too_many_arguments)]
    fn check_segment_borrow(
        &mut self,
        context: FunctionContext<'_, '_>,
        carrier: NodeId,
        suffix: NodeId,
        base: crate::semantic::CheckedSegmentSource,
        element: crate::semantic::CheckedElement,
        mut carried: super::expressions::flat_storage::CarriedOperands,
        forms_reference: bool,
        root_binding: Option<&LocalBinding>,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
    ) -> Result<TypedExpression, CheckStop> {
        let segment =
            if let Some(offset_node) = self.types.declarations.tree.subscript_offset(suffix)? {
                let mut probe = bindings.clone();
                let offset = self.check_atom(context, offset_node, &mut probe, loop_depth)?;
                self.check_place_offset(offset_node, &offset)?;
                let captured = self.captured_of(offset_node, &offset.expression);
                let captured = self.body.note_capture(captured, bindings);
                carried.effects = carried.effects.union(offset.effects);
                carried.accesses.extend(offset.accesses);
                let index = Box::new(crate::semantic::CheckedSegmentIndex {
                    offset: offset.expression,
                    obligation: self.types.declarations.tree.path(suffix)?.clone(),
                    captured,
                });
                if matches!(
                    base.ty(),
                    CheckedType::Window {
                        shape: WindowShape::Paged,
                        ..
                    }
                ) {
                    crate::semantic::CheckedSegmentSelect::Page(index)
                } else {
                    crate::semantic::CheckedSegmentSelect::One(index)
                }
            } else {
                crate::semantic::CheckedSegmentSelect::All(CapturedRange::every_element(
                    carrier, suffix,
                )?)
            };
        let step = segment.place_step();
        let (root, path) = base.place();
        let formed = ResolvedPlace {
            atomic_aliases: Vec::new(),
            root,
            path,
        };
        let run = self.named_places(root_binding, &formed);
        let places = run.below([step]);
        // [REF-4, OP-4] the length the selection reads: a page's, wherever it
        // is selected, and a segment's or the segment count where a reference
        // is formed, which captures it.
        if let Some(length) = segment.length_read(forms_reference) {
            let length = run.below(length);
            for path in self.effect_paths_for_place(&length, bindings) {
                carried.effects.add_read(path);
            }
            carried.accesses.push(PlaceAccess {
                place: length,
                role: AccessRole::FormationLength,
            });
        }
        let element_type = self.types.element_type(element)?;
        let expression = CheckedExpression::BorrowSegment {
            carrier: self.types.declarations.tree.path(carrier)?.clone(),
            root: base,
            segment,
            forms_reference,
            element,
            element_type,
        };
        let mut accesses = carried
            .accesses
            .into_iter()
            .map(PlaceAccess::operand)
            .collect::<Vec<_>>();
        accesses.push(PlaceAccess {
            place: places.clone(),
            role: AccessRole::Selected,
        });
        let mut reference = ReferenceInfo::formed(
            ReferenceKind::Range,
            places.clone(),
            root_binding.and_then(|local| local.reference.as_ref()),
        );
        reference.selection =
            Some(self.payload_selection_identity(&expression, &places, carrier, bindings)?);
        Ok(TypedExpression {
            expression,
            mode: CheckedMode::Range,
            reference: Some(reference),
            reference_value: true,
            effects: carried.effects,
            accesses,
        })
    }

    /// [REF-4] `&x[lo..hi]`, over an indexable place or over another range
    /// reference, under `lo <= hi` and `hi <= x.len`.
    #[allow(clippy::too_many_arguments)]
    fn check_range_formation(
        &mut self,
        context: FunctionContext<'_, '_>,
        carrier: NodeId,
        place_node: NodeId,
        suffix: NodeId,
        written_base_suffixes: &[NodeId],
        root: PlaceRoot,
        root_type: CheckedType,
        root_binding: Option<&LocalBinding>,
        written_deref: bool,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
    ) -> Result<TypedExpression, CheckStop> {
        let crate::syntax::views::PlaceSuffix::Range {
            start: start_node,
            end: end_node,
        } = self.types.declarations.tree.place_suffix(suffix)?
        else {
            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
        };
        let base_suffixes = &written_base_suffixes[usize::from(written_deref)..];
        // [REF-4] re-slicing: the base is the run another range names, whose
        // element type the `^` already selected [TYPE-7].
        let range_base = written_deref && root_binding.is_some_and(|local| local.mode.is_range());
        let mut carried = super::expressions::flat_storage::CarriedOperands::default();
        // [OP-4] an element below a direct run selector is an ordinary
        // element place, including when its array or window is sliced.
        let direct_base = if let Some(&last) = written_base_suffixes.last()
            && matches!(
                self.types.declarations.tree.place_suffix(last)?,
                crate::syntax::views::PlaceSuffix::Range { .. }
            ) {
            self.selected_run_place(
                context,
                place_node,
                written_base_suffixes,
                bindings,
                loop_depth,
                LexicalUseRole::PlaceBase,
            )?
        } else {
            None
        };
        let direct_mode = direct_base.as_ref().map(|base| base.mode);
        let direct_range = if direct_base.is_none()
            && let Some(last) = self
                .types
                .declarations
                .tree
                .last_subscript(written_base_suffixes)?
        {
            let last = self.run_element_subscript(
                context,
                place_node,
                written_base_suffixes,
                bindings,
                last,
            )?;
            self.selected_run_place(
                context,
                place_node,
                &written_base_suffixes[..last],
                bindings,
                loop_depth,
                LexicalUseRole::PlaceBase,
            )?
            .map(|range| (range, last))
        } else {
            None
        };
        let element_base = if let Some((range, last)) = direct_range {
            carried = range.offsets;
            Some((
                range.root,
                range.resolved.members,
                &written_base_suffixes[last..],
            ))
        } else if direct_base.is_none() && range_base && !base_suffixes.is_empty() {
            let local = root_binding.ok_or(SemanticCompilerFailure::InvalidResolution)?;
            Some((
                CheckedRangeRoot {
                    formation: None,
                    root: PlaceRoot::Binding(local.binding),
                    element: self.types.intern_element(local.ty)?,
                    element_type: local.ty,
                    proof_base: self.body.exact_description(local),
                },
                local
                    .reference
                    .as_ref()
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?
                    .paths
                    .clone(),
                base_suffixes,
            ))
        } else {
            None
        };
        let (source, base_places, element_type) = if let Some((range, bases, suffixes)) =
            element_base
        {
            // [REF-4, OP-4] an indexable place below one element of the run
            // selected directly or named by a reference: select the element
            // as its borrow does, then continue the storage walk below it.
            let crate::syntax::views::PlaceSuffix::Index {
                offset: offset_node,
            } = self.types.declarations.tree.place_suffix(suffixes[0])?
            else {
                return self.types.declarations.issue_node(
                    SemanticRule::Op4,
                    suffixes[0],
                    SemanticIssueKind::type_mismatch(
                        RUN_SELECTOR_USES,
                        "another use of the run selector",
                    ),
                );
            };
            let mut probe = bindings.clone();
            let offset = self.check_atom(context, offset_node, &mut probe, loop_depth)?;
            self.check_place_offset(offset_node, &offset)?;
            let captured = self
                .body
                .note_capture(self.captured_of(offset_node, &offset.expression), bindings);
            let (path, ty, offsets) = self.resolve_storage_path(
                context,
                &suffixes[1..],
                range.element_type,
                bindings,
                loop_depth,
            )?;
            carried.effects = carried.effects.union(offset.effects).union(offsets.effects);
            carried.accesses.extend(offset.accesses);
            carried.accesses.extend(offsets.accesses);
            if matches!(
                ty,
                CheckedType::Window {
                    shape: WindowShape::Ring,
                    ..
                }
            ) {
                return self.types.declarations.issue_node(
                    SemanticRule::Ref4,
                    suffix,
                    SemanticIssueKind::RangeOverRing {
                        mechanical_fix: REF4_RING,
                    },
                );
            }
            let element = match ty {
                CheckedType::Array { element, .. }
                | CheckedType::Window { element, .. }
                | CheckedType::Buffer { element } => self.types.element_type(element)?,
                _ => {
                    return self.types.declarations.issue_node(
                        SemanticRule::Op4,
                        suffix,
                        SemanticIssueKind::type_mismatch(
                            "an indexable base",
                            self.types.checked_type_name(ty)?,
                        ),
                    );
                }
            };
            let named = bases.below(
                std::iter::once(PlaceStep::Index(captured))
                    .chain(path.iter().map(CheckedPlaceStep::place_step)),
            );
            (
                CheckedRangeSource::Element(Box::new(crate::semantic::CheckedRangeElementPlace {
                    root: range,
                    offset: offset.expression,
                    path,
                    ty,
                    obligation: self.types.declarations.tree.path(suffixes[0])?.clone(),
                    target_domain: CheckedTargetDomainObligation::ElementAddress,
                    captured,
                })),
                named,
                element,
            )
        } else if let Some(base) = direct_base {
            carried = base.offsets;
            (
                CheckedRangeSource::Range(base.root),
                base.resolved.members,
                base.element_type,
            )
        } else if range_base {
            let local = root_binding.ok_or(SemanticCompilerFailure::InvalidResolution)?;
            let element = self.types.intern_element(local.ty)?;
            let named = local
                .reference
                .as_ref()
                .map(|reference| reference.paths.clone())
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            (
                CheckedRangeSource::Range(CheckedRangeRoot {
                    formation: None,
                    root: PlaceRoot::Binding(local.binding),
                    element,
                    element_type: local.ty,
                    proof_base: self.body.exact_description(local),
                }),
                named,
                local.ty,
            )
        } else {
            let (path, ty, offsets) =
                self.resolve_storage_path(context, base_suffixes, root_type, bindings, loop_depth)?;
            carried = offsets;
            // [REF-4] a range over a `Ring` is refused: a wrapped window is
            // two extents and `&[T]` has one `len`.
            if matches!(
                ty,
                CheckedType::Window {
                    shape: WindowShape::Ring,
                    ..
                }
            ) {
                return self.types.declarations.issue_node(
                    SemanticRule::Ref4,
                    suffix,
                    SemanticIssueKind::RangeOverRing {
                        mechanical_fix: REF4_RING,
                    },
                );
            }
            let element = match ty {
                CheckedType::Array { element, .. } | CheckedType::Window { element, .. } => {
                    self.types.element_type(element)?
                }
                // [OP-4] a runtime-capacity `Array<T>` is an indexable base
                // exactly as the constant-capacity one is [TYPE-9].
                CheckedType::Buffer { element } => self.types.element_type(element)?,
                // [REF-4] keyed entries are each where its key's node keeps
                // it, no run of storage [SHARE-2].
                CheckedType::Entries { .. } => {
                    return self.types.declarations.issue_node(
                        SemanticRule::Ref4,
                        suffix,
                        SemanticIssueKind::RangeOverEntries {
                            mechanical_fix: REF4_KEYED_ENTRIES,
                        },
                    );
                }
                _ => {
                    return self.types.declarations.issue_node(
                        SemanticRule::Op4,
                        suffix,
                        SemanticIssueKind::type_mismatch(
                            "an indexable base",
                            self.types.checked_type_name(ty)?,
                        ),
                    );
                }
            };
            let base = ResolvedPlace {
                atomic_aliases: Vec::new(),
                root,
                path: path.iter().map(CheckedPlaceStep::place_step).collect(),
            };
            let bases = self.named_places(root_binding, &base);
            (
                CheckedRangeSource::Storage(CheckedContainerRoot {
                    root,
                    path,
                    ty,
                    proof_base: root_binding.and_then(|local| self.body.exact_description(local)),
                }),
                bases,
                element,
            )
        };
        let run = match &source {
            CheckedRangeSource::Storage(root) => matches!(
                root.ty,
                CheckedType::Window {
                    shape: WindowShape::Paged,
                    ..
                }
            ),
            CheckedRangeSource::Element(place) => matches!(
                place.ty,
                CheckedType::Window {
                    shape: WindowShape::Paged,
                    ..
                }
            ),
            CheckedRangeSource::Range(_) => direct_mode.map_or_else(
                || root_binding.is_some_and(|local| local.mode == CheckedMode::Run),
                |mode| mode == CheckedMode::Run,
            ),
        };
        let element = self.types.intern_element(element_type)?;
        let mut endpoints = Vec::with_capacity(2);
        for node in [start_node, end_node] {
            let mut probe = bindings.clone();
            let value = self.check_atom(context, node, &mut probe, loop_depth)?;
            if value.expression.ty()
                != CheckedType::Integer(crate::semantic::model::IntegerType::U64)
                || value.mode != CheckedMode::Own
            {
                self.types.declarations.reject_reference_operand(
                    node,
                    &value,
                    CheckedType::Integer(crate::semantic::model::IntegerType::U64),
                )?;
                return self.types.declarations.issue_node(
                    SemanticRule::Type5,
                    node,
                    SemanticIssueKind::type_mismatch(
                        "own u64",
                        self.types
                            .checked_value_name(value.mode, value.expression.ty())?,
                    ),
                );
            }
            carried.effects = carried.effects.union(value.effects.clone());
            carried.accesses.extend(value.accesses.clone());
            if let Ok(spelling) = self.types.declarations.tree.source_spelling(node) {
                self.types.source_spellings.insert(node, spelling);
            }
            endpoints.push(value);
        }
        let end = endpoints
            .pop()
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let start = endpoints
            .pop()
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        // [REF-1, OWN-7] each endpoint keeps the occurrence that evaluated it,
        // whatever its form, so this formation's endpoint images are its own.
        let captured_start = self.body.note_capture(
            Checker::captured_endpoint_of(start_node, &start.expression)?.with_source(start_node),
            bindings,
        );
        let captured_end = self.body.note_capture(
            Checker::captured_endpoint_of(end_node, &end.expression)?.with_source(end_node),
            bindings,
        );
        // [OWN-7] the formed reference names the base path extended by its
        // own range step; every later separation question reads that step.
        let captured = CapturedRange {
            start: captured_start,
            end: captured_end,
            all: false,
        };
        let places = base_places.below([PlaceStep::Range(captured)]);
        let expression = CheckedExpression::RangeOf {
            carrier: self.types.declarations.tree.path(carrier)?.clone(),
            source,
            element,
            element_type,
            start: Box::new(start.expression),
            end: Box::new(end.expression),
            obligation: self.types.declarations.tree.path(suffix)?.clone(),
            captured,
        };
        let mut accesses = carried
            .accesses
            .into_iter()
            .map(PlaceAccess::operand)
            .collect::<Vec<_>>();
        accesses.push(PlaceAccess {
            place: places.clone(),
            role: AccessRole::Selected,
        });
        let mut reference = ReferenceInfo::formed(
            ReferenceKind::Range,
            places.clone(),
            root_binding.and_then(|local| local.reference.as_ref()),
        );
        reference.selection =
            Some(self.payload_selection_identity(&expression, &places, carrier, bindings)?);
        Ok(TypedExpression {
            expression,
            mode: if run {
                CheckedMode::Run
            } else {
                CheckedMode::Range
            },
            reference: Some(reference),
            reference_value: true,
            effects: carried.effects,
            accesses,
        })
    }

    /// The step of the static state path a callable boundary declares for one
    /// step of a resolved runtime place [EFF-1, EFF-2].
    ///
    /// The path is complete wherever [EFF-1] can express it: field
    /// selections, Box-content steps, payload steps, window parts and measures map one
    /// for one, and an index or range position maps only when the value it
    /// captured is a value parameter of the same callable, which is the only
    /// index spelling a signature admits. Anything else is a dynamic element
    /// and maps to its nearest statically nameable enclosing path, which is
    /// the prefix above the step [EFF-2].
    pub(super) fn effect_step(
        &self,
        step: PlaceStep,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> EffectStep {
        let named = match step {
            PlaceStep::Descendant(_) => None,
            PlaceStep::Field(field) => Some(CheckedEffectStep::Field(field)),
            PlaceStep::Deref => Some(CheckedEffectStep::Deref),
            PlaceStep::Payload { variant, field } => {
                Some(CheckedEffectStep::Payload { variant, field })
            }
            PlaceStep::Part(part) => Some(CheckedEffectStep::Part(part)),
            PlaceStep::Measure(measure) => Some(CheckedEffectStep::Measure(measure)),
            PlaceStep::Page(captured) => {
                let Some(parameter) = self.captured_parameter(captured, bindings) else {
                    return EffectStep::Unnamed(Some(CheckedEffectStep::Part(
                        super::super::places::WindowPart::Filled,
                    )));
                };
                Some(CheckedEffectStep::Page(parameter))
            }
            PlaceStep::Index(captured) => self
                .captured_parameter(captured, bindings)
                .map(CheckedEffectStep::Index),
            // A row spells no key set, so the path ends at the map.
            PlaceStep::Entries(_) => None,
            PlaceStep::Range(range) => self
                .captured_parameter(range.start, bindings)
                .zip(self.captured_parameter(range.end, bindings))
                .map(|(start, end)| CheckedEffectStep::Range { start, end }),
        };
        named.map_or(EffectStep::Unnamed(None), EffectStep::Named)
    }

    /// The value parameter one captured index or endpoint read, when it read
    /// that parameter's call value [EFF-1]: a signature never contains an
    /// index expression, and a row evaluates its index parameter once at the
    /// call, so this is the only index a declared row admits.
    ///
    /// A capture read the call value when its formation recorded it so
    /// [`BodyChecker::note_capture`]. A spelled capture of a parameter that still
    /// holds its call value read it too, since no path to here wrote it.
    pub(super) fn captured_parameter(
        &self,
        captured: CapturedValue,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Option<DeclarationId> {
        let local = match captured.term {
            CapturedTerm::Binding(binding) | CapturedTerm::Superseded(binding) => {
                bindings.values().find(|local| local.binding == binding)?
            }
            CapturedTerm::Literal(_)
            | CapturedTerm::Const(_)
            | CapturedTerm::Place(_)
            | CapturedTerm::SupersededPlace(_)
            | CapturedTerm::Opaque => {
                return None;
            }
        };
        if local.mode != super::super::model::CheckedMode::Own {
            return None;
        }
        let holds_call_value =
            matches!(captured.term, CapturedTerm::Binding(_)) && local.call_value;
        if !holds_call_value && !self.body.call_value_captures.contains(&captured.capture) {
            return None;
        }
        self.types
            .declarations
            .resolved
            .declaration(local.declaration)
            .filter(|declaration| declaration.role() == DeclarationRole::Parameter)
            .map(|declaration| declaration.id())
    }

    /// Whether `declaration` is an atomic statement's binder [SHARE-2].
    pub(super) fn is_atomic_binder(&self, declaration: DeclarationId) -> bool {
        self.types
            .declarations
            .resolved
            .declaration(declaration)
            .is_some_and(|candidate| candidate.role() == DeclarationRole::AtomicBinder)
    }

    /// [EFF-2] the enclosing formal-rooted effects of one resolved access,
    /// one for each formal its places are rooted at.
    ///
    /// An access rooted only in local storage contributes no enclosing path,
    /// including through a local reference; the checked access and its
    /// ordinary footprint remain. A const root contributes no read.
    pub(super) fn effect_paths_for_place(
        &self,
        places: &Places,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Vec<EffectPaths> {
        self.growing_effect_paths(places, bindings)
            .iter()
            .filter_map(|paths| self.types.effect_graph.grown(paths))
            .collect()
    }

    /// The same, with the paths a dynamic step ended apart from the others.
    pub(super) fn growing_effect_paths(
        &self,
        places: &Places,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Vec<GrowingPaths> {
        let graph = &self.types.effect_graph;
        places
            .rebuilt(
                &mut |root| {
                    self.effect_root(root, bindings)
                        .map(|root| graph.root(root))
                        .into_iter()
                        .collect::<Vec<_>>()
                },
                &mut |above, step| {
                    if above.is_empty() {
                        return above;
                    }
                    let named = self.effect_step(step, bindings);
                    above
                        .into_iter()
                        .map(|above| graph.below(above, named))
                        .collect()
                },
                &mut |arms| graph.join(arms),
            )
            .unwrap_or_default()
    }

    /// The formal an access rooted at `root` has an effect path below.
    pub(super) fn effect_root(
        &self,
        root: PlaceRoot,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Option<DeclarationId> {
        let PlaceRoot::Binding(binding) = root else {
            return None;
        };
        let local = bindings.values().find(|local| local.binding == binding)?;
        // [EFF-1] every `effect_path` is rooted at one reference parameter of
        // the same callable; a by-value parameter has no effect entry at all.
        // An atomic statement's binder roots paths too, so the statement can
        // tell whether its block writes what it holds [SHARE-3]; the
        // statement removes them before its effects reach the row.
        if local.mode == CheckedMode::Own {
            return None;
        }
        self.types
            .declarations
            .resolved
            .declaration(local.declaration)
            .is_some_and(|declaration| {
                matches!(
                    declaration.role(),
                    DeclarationRole::Parameter | DeclarationRole::AtomicBinder
                )
            })
            .then_some(local.declaration)
    }

    /// Use the same descriptor word for the enclosing row and the access
    /// that participates in call-site separation [OP-15, EFF-5].
    pub(super) fn descriptor_read(
        &self,
        places: &Places,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        measure: CheckedMeasure,
        effects: &mut EffectSet,
    ) -> PlaceAccess {
        let place = places.below([PlaceStep::Measure(measure.support_word())]);
        for path in self.effect_paths_for_place(&place, bindings) {
            effects.add_read(path);
        }
        PlaceAccess {
            place,
            role: AccessRole::Selected,
        }
    }

    /// [REF-2] the bindings one scope exit ends, which are the bindings of
    /// the inner state the enclosing state does not declare.
    pub(super) fn bindings_leaving_scope(
        inner: &HashMap<DeclarationId, LocalBinding>,
        enclosing: &[DeclarationId],
    ) -> Vec<BindingId> {
        inner
            .iter()
            .filter(|(declaration, _)| !enclosing.contains(declaration))
            .map(|(_, local)| local.binding)
            .collect()
    }
}

/// [STATE-1] which reference variables and paths are exact in the function
/// being checked: the declarations some `set` of its body rebinds, reachable
/// or not, and among them the self-anchored reference variables, parameters
/// and `atomic` binders, whose own binding is the root of the path they name;
/// and the range aliases, each with the variable its places are
/// identified through.
#[derive(Clone, Copy)]
pub(super) struct Exactness<'body> {
    rebound_declarations: &'body std::collections::HashSet<DeclarationId>,
    rebound_anchors: &'body std::collections::HashSet<BindingId>,
    range_alias_sources: &'body HashMap<BindingId, BindingId>,
}

impl Exactness<'_> {
    /// Whether one resolved path names one place at every evaluation reading
    /// it [`ResolvedPlace::is_exact_path`] and starts at a root that names
    /// one storage throughout the body.
    ///
    /// A rebound anchor's own binding stands both for the storage it received
    /// and for whatever it names after a rebinding, and a place spelled
    /// through it is identified by that binding; a path rooted at it would
    /// give the received storage the term a later spelling forms for another.
    pub(super) fn is_exact_path(self, path: &ResolvedPlace) -> bool {
        path.is_exact_path()
            && match path.root {
                PlaceRoot::Constant(_) => true,
                PlaceRoot::Binding(root) => !self.rebound_anchors.contains(&root),
            }
    }

    /// The path an exact `&T` reference variable names at this point
    /// [REF-1, STATE-1]: one exact path of a variable no `set` rebinds.
    pub(super) fn exact_path(self, local: &LocalBinding) -> Option<ResolvedPlace> {
        let reference = local.reference.as_ref()?;
        if reference.kind != ReferenceKind::Single
            || self.rebound_declarations.contains(&local.declaration)
        {
            return None;
        }
        reference
            .paths
            .single()
            .filter(|path| self.is_exact_path(path))
    }

    /// The variable a place written through `binding` is identified through
    /// [STATE-1]: a range alias's source, and otherwise the variable
    /// itself.
    pub(super) fn proof_binding(self, binding: BindingId) -> BindingId {
        self.range_alias_sources
            .get(&binding)
            .copied()
            .unwrap_or(binding)
    }
}

/// Adds `places` to those `inventory` holds for `binding`.
fn retain_places(inventory: &mut Vec<Places>, binding: BindingId, places: &Places) {
    let index = binding.0 as usize;
    if inventory.len() <= index {
        inventory.resize_with(index + 1, Places::default);
    }
    inventory[index] = inventory[index].or(places);
}

impl BodyChecker {
    pub(super) const fn exactness(&self) -> Exactness<'_> {
        Exactness {
            rebound_declarations: &self.rebound_declarations,
            rebound_anchors: &self.rebound_anchors,
            range_alias_sources: &self.range_alias_sources,
        }
    }

    /// The proof base of every place written through `local` at this point
    /// [STATE-1]: its exact path, or for a range alias its source
    /// variable. A reference parameter that names itself needs none, its
    /// spelling being that path already, and neither does a range-reference
    /// variable that is no range alias.
    pub(super) fn exact_description(&self, local: &LocalBinding) -> Option<ResolvedPlace> {
        if local.mode.is_range() {
            return self
                .range_alias_sources
                .get(&local.binding)
                .map(|source| ResolvedPlace::binding(*source));
        }
        let path = self.exactness().exact_path(local)?;
        let itself = path.root == PlaceRoot::Binding(local.binding) && path.path.is_empty();
        (!itself).then(|| ResolvedPlace {
            // A spelled place carries no SHARE-2 aliases either; the
            // aliases only widen kills, which resolve the root again.
            atomic_aliases: Vec::new(),
            root: path.root,
            path: path.path,
        })
    }

    /// [STATE-1] records `alias`, bound by `let` to the bare range-reference
    /// variable `source`, as a range alias identified through `source`'s own
    /// identifying variable when no `set` of the body rebinds either of them,
    /// reachable or not. An alias forms no range, so it holds the one
    /// formation, and with it the `len`, its never-rebound source holds
    /// throughout the alias's scope.
    pub(super) fn note_range_alias(&mut self, alias: &LocalBinding, source: &LocalBinding) {
        if alias.mode.is_range()
            && source.mode.is_range()
            && !self.rebound_declarations.contains(&alias.declaration)
            && !self.rebound_declarations.contains(&source.declaration)
        {
            let identity = self.exactness().proof_binding(source.binding);
            self.range_alias_sources.insert(alias.binding, identity);
        }
    }

    /// Records an `atomic` binder that some `set` of the body rebinds as a
    /// rebound anchor [`Exactness`].
    pub(super) fn note_anchor(&mut self, binding: BindingId, declaration: DeclarationId) {
        if self.rebound_declarations.contains(&declaration) {
            self.rebound_anchors.insert(binding);
        }
    }

    /// Retains the structural walk's already-resolved [REF-1] paths without
    /// interpreting their roots again. Recording at formation and rebinding
    /// sites also retains origins of invalidated and out-of-scope holders;
    /// validity and point-current targets remain the ordinary walk's facts.
    /// The key sets the holder depends on [SHARE-2] are retained beside them.
    pub(super) fn record_reference(&mut self, binding: BindingId, reference: &ReferenceInfo) {
        // An anchor lies one unknown index inside its set.
        let key_sets = reference.anchors.above_last_index();
        retain_places(&mut self.reference_origins, binding, &reference.paths);
        retain_places(&mut self.reference_key_sets, binding, &key_sets);
    }

    /// [EFF-1] records a capture that reads a parameter while the parameter
    /// holds its call value on every path to the formation, which is exactly
    /// when the capture names the row's index parameter
    /// [`Checker::captured_parameter`]. Every formation of an index or a range
    /// endpoint passes its capture through here; a later write of the
    /// parameter, or a join with an edge that wrote it, does not change what
    /// the capture read.
    pub(super) fn note_capture(
        &mut self,
        captured: CapturedValue,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> CapturedValue {
        if let CapturedTerm::Binding(binding) = captured.term
            && bindings
                .values()
                .any(|local| local.binding == binding && local.call_value)
        {
            self.call_value_captures.insert(captured.capture);
        }
        captured
    }
}

impl<'unit> DeclarationInventory<'unit> {
    /// [OWN-1] refuses, at `node`, a use of a binding a consuming use ended.
    pub(super) fn require_live(&self, local: &LocalBinding, node: NodeId) -> Result<(), CheckStop> {
        if local.live {
            return Ok(());
        }
        self.issue_node(
            SemanticRule::Own17,
            node,
            SemanticIssueKind::UseAfterMove {
                mechanical_fix: super::repairs::REBIND_BEFORE_REUSE,
            },
        )
    }

    /// [STATE-1, REF-1] the declarations some `set` of this function names as
    /// its bare target, reachable or not: a syntactic scan, so a rebinding
    /// anywhere in the body counts wherever the variable is read.
    pub(super) fn rebound_declarations(
        &self,
        check_context: &CheckContext<'_>,
        function: NodeId,
    ) -> Result<std::collections::HashSet<DeclarationId>, CheckStop> {
        let mut rebound = std::collections::HashSet::new();
        for set in self.tree.descendants_with(function, Production::SetStmt)? {
            let [target] = self.tree.children_with(set, Production::Place)?[..] else {
                return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
            };
            if !self
                .tree
                .children_with(target, Production::Psuffix)?
                .is_empty()
            {
                continue;
            }
            if let Some(declaration) = self.complete_binding_target(check_context, target)? {
                rebound.insert(declaration);
            }
        }
        Ok(rebound)
    }

    /// [GRAM-3] the parameter kind follows its written prefix, independently
    /// of type substitution: `T`, `&T`, or `&[T]`.
    pub(super) fn parse_parameter_mode(&self, node: NodeId) -> Result<CheckedMode, CheckStop> {
        if !self.tree.has_fixed(node, crate::FixedTerminal::Ampersand)? {
            return Ok(CheckedMode::Own);
        }
        if self
            .tree
            .has_fixed(node, crate::FixedTerminal::LeftBracket)?
        {
            return Ok(CheckedMode::Range);
        }
        if let Some(ty) = self.tree.first_child_with(node, Production::Type)?
            && self.resolved.lexical_uses_at(ty).any(|usage| {
                usage.target() == ResolvedTarget::Prelude(crate::BuiltinPreludeId::RUN)
            })
        {
            return Ok(CheckedMode::Run);
        }
        Ok(CheckedMode::Reference)
    }
    /// [REF-3] a reference never escapes: it may not be assigned into any
    /// aggregate, returned, or captured by a stored function value.
    pub(super) fn reject_escaping_reference(
        &self,
        value: &TypedExpression,
        node: NodeId,
    ) -> Result<(), CheckStop> {
        if value.mode == CheckedMode::Own {
            return Ok(());
        }
        self.issue_node(
            SemanticRule::Ref3,
            node,
            SemanticIssueKind::EscapingReference {
                mechanical_fix: REF3_RETURN_AN_INDEX,
            },
        )
    }
}

/// What a place read from its root down is to
/// [`TypeContext::names_map_entry`].
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum EntryReading {
    /// No map's entry so far, and what the steps select where that is known.
    Above(Option<SelectedType>),
    /// An entry of a map or storage below one, or it may be.
    Entry,
}

impl<'unit> TypeContext<'unit> {
    /// Whether a reference in `bindings` that is still valid may name an
    /// entry of a map or storage below one. A path whose steps are not all
    /// known, as after a loop that rebinds its reference, may, and so does one
    /// through the entries of a key set [SHARE-2].
    pub(super) fn names_map_entry(
        &self,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<bool, CheckStop> {
        let failed = Cell::new(None);
        let read = |reading: Result<EntryReading, CheckStop>| {
            reading.unwrap_or_else(|stop| {
                failed.set(Some(stop));
                EntryReading::Entry
            })
        };
        let found = bindings
            .values()
            .filter_map(|local| local.reference.as_ref())
            .filter(|reference| reference.is_valid())
            .any(|reference| {
                reference
                    .paths
                    .first_ending(
                        &|root| {
                            read(self.selected_at_root(root, bindings).map(|selected| {
                                selected
                                    .map_or(EntryReading::Entry, |ty| EntryReading::Above(Some(ty)))
                            }))
                        },
                        &|above, step| read(self.entry_below(above, step)),
                        &|reading| reading == EntryReading::Entry,
                    )
                    .is_some()
            });
        failed.into_inner().map_or(Ok(found), Err)
    }

    /// What one step below `above` is to [`Self::names_map_entry`].
    fn entry_below(&self, above: EntryReading, step: PlaceStep) -> Result<EntryReading, CheckStop> {
        let EntryReading::Above(selected) = above else {
            return Ok(above);
        };
        let entry = match step {
            PlaceStep::Descendant(_) | PlaceStep::Entries(_) => true,
            PlaceStep::Index(_) => match selected {
                None
                | Some(SelectedType {
                    ty: CheckedType::Entries { .. },
                    ..
                }) => true,
                Some(SelectedType {
                    ty: CheckedType::Nominal(base),
                    range: false,
                }) => matches!(
                    self.nominal(base)?.kind,
                    CheckedNominalKind::Shared {
                        shape: CheckedShared::Map { .. },
                        ..
                    }
                ),
                Some(_) => false,
            },
            _ => false,
        };
        if entry {
            return Ok(EntryReading::Entry);
        }
        Ok(EntryReading::Above(match selected {
            Some(selected) => self.selected_below(selected, step)?,
            None => None,
        }))
    }

    /// Whether forming `path` crosses a readonly member, and whether it
    /// crosses frozen content, which a cover of it keeps [REF-1]. A cover
    /// states what it has crossed, also where its root is not in scope and
    /// its members cannot be read.
    fn loop_reference_restrictions(
        &self,
        check_context: &CheckContext<'_>,
        path: &ResolvedPlace,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<(bool, bool), CheckStop> {
        let cover = path.cover_target();
        Ok((
            cover.is_some_and(|target| target.readonly)
                || self
                    .readonly_member_on_resolved_path(check_context, path, bindings)?
                    .is_some(),
            cover.is_some_and(|target| target.frozen_content)
                || self
                    .frozen_member_on_resolved_path(check_context, path, bindings)?
                    .is_some(),
        ))
    }

    /// [OP-10] outside its explicit removal and origin-shift invalidations,
    /// a window boundary write preserves a selected place exactly when its
    /// captured formation bound holds after the call. As with
    /// structural preservation, only a later use demands this question;
    /// copies and loop joins carry it through the existing validity lattice.
    pub(super) fn preserve_window_references(
        &self,
        asked: &EventSite<'_>,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        window: &Places,
    ) -> Result<(), CheckStop> {
        let mut pending = Vec::new();
        for (declaration, local) in bindings.iter_mut() {
            let Some(reference) = &mut local.reference else {
                continue;
            };
            if !reference.is_valid() {
                continue;
            }
            let met = window.ends(&reference.paths, &Comparison::WINDOW);
            let selects = |below| {
                met.iter()
                    .any(|meeting| meeting.may_be_prefix(false) && meeting.below() == below)
            };
            // Descendant covers do not supply a captured endpoint here.
            // Keep their prior conservative invalidation instead of proving
            // another bound for them.
            if selects(BelowWindow::Unbounded) {
                reference.invalidate(InvalidationEvent::WindowBoundaryMoved);
            } else if selects(BelowWindow::Bounded) {
                pending.push((*declaration, local.binding, reference.paths.clone()));
            }
        }
        for (declaration, holder, paths) in pending {
            let preservation = Rc::new(Preservation {
                site: asked.path.clone(),
                happened: asked.event.clone(),
                holder: CheckedReferenceHolder::Variable(holder),
                event: "a call left the reference's captured window bound unproved",
                repair: REF2_FORM_AGAIN,
                rule: PreservationRule::WindowBound,
                written: window.clone(),
                names: self.event_names([window, &paths], bindings),
                reference: paths,
                anchors: Places::default(),
            });
            if let Some(reference) = bindings
                .get_mut(&declaration)
                .and_then(|local| local.reference.as_mut())
            {
                reference.preserve(&preservation);
            }
        }
        Ok(())
    }

    /// [REF-1] the path set a spelled place root names, read through every
    /// reference variable in the chain.
    ///
    /// Resolving a place rooted at a reference variable replaces that root
    /// with the path that reference names, recursively, and every [OWN-7]
    /// judgment reads the result.
    pub(super) fn resolve_reference_root(
        &self,
        root: DeclarationId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<Places, CheckStop> {
        let Some(local) = bindings.get(&root) else {
            // A named const [CONST-2] is storage of its own.
            let constant = *self
                .constants
                .get(&root)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            return Ok(self.places.one(&ResolvedPlace {
                atomic_aliases: Vec::new(),
                root: PlaceRoot::Constant(constant),
                path: Vec::new(),
            }));
        };
        let Some(reference) = &local.reference else {
            return Ok(self.places.one(&ResolvedPlace::binding(local.binding)));
        };
        // A parameter's reference arrives carrying the caller's path by
        // substitution [EFF-5]; inside this body the parameter name *is* the
        // path, so its set anchors at itself and the recursion terminates
        // there. Every other reference's set was resolved when it was formed.
        Ok(reference.paths.clone())
    }
    /// [TYPE-7] whether this operand would be read through a reference or a
    /// cell to satisfy the position it stands in.
    ///
    /// There is no implicit read through a reference or through a cell, so a
    /// reference binding written where its referent type is expected needs
    /// `p^`; a Box instead exposes its ordinary `inner` field [TYPE-9].
    pub(super) fn reads_implicitly_through_holder(
        &self,
        holds_reference: bool,
        ty: CheckedType,
        required: RequiredReferent,
    ) -> Result<bool, CheckStop> {
        if holds_reference {
            return self.satisfies_referent_requirement(ty, required);
        }
        let CheckedType::Nominal(nominal) = ty else {
            return Ok(false);
        };
        let CheckedNominalKind::Box { content, .. } = self.nominal(nominal)?.kind else {
            return Ok(false);
        };
        self.satisfies_referent_requirement(content.read(), required)
    }
    /// [TYPE-5] Rejects a reference written at `node` that is no implicit
    /// read, where the position requires `expected`.
    pub(super) fn reject_reference<Checked>(
        &self,
        node: NodeId,
        value: &TypedExpression,
        expected: &str,
    ) -> Result<Checked, CheckStop> {
        self.declarations.issue_node(
            SemanticRule::Type5,
            node,
            SemanticIssueKind::type_mismatch(
                expected,
                self.checked_value_name(value.mode, value.expression.ty())?,
            ),
        )
    }
    pub(super) fn satisfies_referent_requirement(
        &self,
        ty: CheckedType,
        required: RequiredReferent,
    ) -> Result<bool, CheckStop> {
        Ok(match required {
            RequiredReferent::Exact(required) => ty == required,
            RequiredReferent::Enum => match ty {
                CheckedType::Bool => true,
                CheckedType::Nominal(nominal) => {
                    matches!(self.nominal(nominal)?.kind, CheckedNominalKind::Enum { .. })
                }
                _ => false,
            },
            // [OP-4, TYPE-9] a storage shape is an indexable base, so a shape
            // holder written where its referent is required is the same
            // [TYPE-7] missing `^`.
            RequiredReferent::IndexableStorage => matches!(
                ty,
                CheckedType::Array { .. }
                    | CheckedType::Buffer { .. }
                    | CheckedType::Window { .. }
                    | CheckedType::Entries { .. }
            ),
        })
    }
    /// [REF-2] applies one access's invalidation to every live reference in
    /// scope.
    ///
    /// The prefix question is [OWN-7]'s, asked conservatively: two indexed
    /// positions on one storage are taken to overlap unless the shared
    /// relation separates them. Writing the storage at a reference's own
    /// path, or below it, is a content write and invalidates nothing. Moving
    /// or releasing the path itself removes the named value and therefore
    /// invalidates it as well as its descendants.
    pub(super) fn invalidate_references(
        &self,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        written: &Places,
        event: &InvalidationEvent,
    ) -> Result<(), CheckStop> {
        self.invalidate_references_with_separation(bindings, written, event, None)
    }
    /// [REF-1, STATE-3] a captured offset stops naming its current source
    /// when any support member changes. A holder replacement reaches only
    /// that holder; an ordinary storage write resolves reference support.
    /// Neither operation changes the storage an existing reference captured.
    ///
    /// Gives each term that stopped with the place in `written`'s order of
    /// the first path that ended it.
    pub(super) fn supersede_reference_offsets(
        &self,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        written: &Places,
        holder_only: bool,
    ) -> Vec<(CapturedTerm, Vec<u32>)> {
        let mut spelled = HashSet::new();
        for places in bindings.values().flat_map(|local| {
            let references = local.reference.iter();
            references
                .flat_map(|reference| [&reference.paths, &reference.anchors])
                .chain(local.refinement_witnesses.iter().map(|one| &one.places))
        }) {
            spelled.extend(spelled_terms(places));
        }
        let superseded = spelled
            .into_iter()
            .filter_map(|term| {
                let first = self
                    .captured_places
                    .support(term)
                    .iter()
                    .flat_map(|read| {
                        // A holder replacement writes no referent storage.
                        let storage = if holder_only {
                            None
                        } else {
                            let root = ResolvedPlace {
                                path: Vec::new(),
                                ..read.clone()
                            };
                            let targets = match read.root {
                                PlaceRoot::Binding(binding) => bindings
                                    .values()
                                    .find(|local| local.binding == binding)
                                    .and_then(|local| local.reference.as_ref())
                                    .map(|reference| reference.paths.clone()),
                                PlaceRoot::Constant(_) => None,
                            }
                            .unwrap_or_else(|| self.places.one(&root))
                            .below(read.path.iter().copied());
                            written.first(
                                &targets,
                                &Comparison::of(Known::OneState),
                                Side::Left,
                                |_| true,
                            )
                        };
                        [written.whole(read.root), storage]
                    })
                    .flatten()
                    .min()?;
                Some((term, first))
            })
            .collect::<Vec<_>>();
        let terms = superseded
            .iter()
            .map(|(term, _)| (None, *term))
            .collect::<Vec<_>>();
        for witness in bindings
            .values_mut()
            .flat_map(|local| &mut local.refinement_witnesses)
        {
            witness.offsets_current &= !spelled_terms(&witness.places)
                .any(|spelled| superseded.iter().any(|(term, _)| *term == spelled));
        }
        for reference in bindings
            .values_mut()
            .flat_map(|local| local.reference.iter_mut())
        {
            reference.paths = reference.paths.superseding(&terms);
            reference.anchors = reference.anchors.superseding(&terms);
        }

        // [REF-1] a reference keeps the index value its formation read, so a
        // write of that binding leaves the reference valid but ends the
        // binding's spelling as a name for its index. [EFF-1] A parameter no
        // longer holds its call value once anything of it is written, and a
        // reference parameter once anything of its referent is.
        for root in written.roots() {
            let PlaceRoot::Binding(binding) = root else {
                continue;
            };
            for local in bindings
                .values_mut()
                .filter(|local| local.binding == binding)
            {
                local.call_value = false;
            }
        }
        superseded
    }

    /// The written places whose store may end a reference: each but a primitive
    /// leaf, whose store preserves pointers. Each place is judged by its own
    /// type, since one in a map entry has none here beside a leaf elsewhere.
    fn ending_places(
        &self,
        written: &Places,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<Places, CheckStop> {
        let failed = Cell::new(None);
        let read = |selected: Result<Option<SelectedType>, CheckStop>| {
            selected.unwrap_or_else(|stop| {
                failed.set(Some(stop));
                None
            })
        };
        let places = written.ending_in(
            &|root| read(self.selected_at_root(root, bindings)),
            &|above, step| read(above.map_or(Ok(None), |above| self.selected_below(above, step))),
            &|selected| !selected.is_some_and(SelectedType::is_leaf),
        );
        failed.into_inner().map_or(Ok(places), Err)
    }

    /// The event site fixes the proof context. Preserving a bystander is an
    /// optional question until a later use demands this validity fact.
    pub(super) fn invalidate_references_with_separation(
        &self,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        written: &Places,
        event: &InvalidationEvent,
        asked: Option<EventSite<'_>>,
    ) -> Result<(), CheckStop> {
        HandleWatch::observe(bindings, written);
        let before = bindings
            .iter()
            .filter_map(|(declaration, local)| {
                let reference = local.reference.as_ref()?;
                let followed = (reference.paths.clone(), reference.anchors.clone());
                Some((*declaration, followed))
            })
            .collect::<HashMap<_, _>>();
        let superseded = self.supersede_reference_offsets(bindings, written, false);
        let include_equal = matches!(
            event,
            InvalidationEvent::PrefixMoved
                | InvalidationEvent::TargetTaken
                | InvalidationEvent::PrefixReleased
        );
        let ending_places = if include_equal {
            written.clone()
        } else {
            self.ending_places(written, bindings)?
        };
        let comparison = Comparison::prefix(Known::OneState);
        // A preserved bystander records its question once the walk is over:
        // naming its places reads the same bindings this walk updates.
        let mut preserved = Vec::new();
        for (declaration, local) in bindings.iter_mut() {
            // [STATE-2, STATE-3] the enum's whole storage supports its
            // variant fact, so any overlapping write ends that occurrence.
            // An already captured payload reference follows REF-2 separately.
            for witness in &mut local.refinement_witnesses {
                witness.valid &=
                    !written.overlaps(&witness.places, &Comparison::of(Known::OneState));
            }
            let Some(reference) = &mut local.reference else {
                continue;
            };
            if ending_places.is_empty() || !reference.is_valid() {
                continue;
            }
            // [SHARE-2] a key set the reference depends on ends it as a path
            // does, and is told apart from the write as a path is.
            let above = |meeting: Meeting| meeting.may_be_prefix(include_equal);
            let ending =
                |meeting: Meeting| above(meeting) && (asked.is_none() || !meeting.admitted());
            let sets = ending_places.ends(&reference.anchors, &comparison);
            let paths = ending_places.ends(&reference.paths, &comparison);
            let set_ends = sets.iter().any(|meeting| ending(*meeting));
            let path_ends = paths.iter().any(|meeting| ending(*meeting));
            if set_ends || path_ends {
                // The first written place that ends the reference names the
                // event, by a key set before a path.
                let first = |followed: &Places| {
                    ending_places.first(followed, &comparison, Side::Left, ending)
                };
                let by_set = set_ends
                    && (!path_ends || first(&reference.anchors) <= first(&reference.paths));
                reference.invalidate(if by_set {
                    InvalidationEvent::KeySetEnded
                } else {
                    event.clone()
                });
            } else if sets.into_iter().chain(paths).any(above) {
                preserved.push((*declaration, local.binding));
            }
        }
        for (declaration, holder) in preserved {
            let (Some(asked), Some((reference, anchors))) = (&asked, before.get(&declaration))
            else {
                continue;
            };
            let preservation = Rc::new(Preservation {
                site: asked.path.clone(),
                happened: asked.event.clone(),
                holder: CheckedReferenceHolder::Variable(holder),
                event: event.phrase(),
                repair: event.repair(),
                rule: PreservationRule::Prefix {
                    include_equal,
                    superseded: superseded.clone(),
                    event: written.clone(),
                },
                written: ending_places.clone(),
                reference: reference.clone(),
                anchors: anchors.clone(),
                names: self.event_names([written, reference, anchors], bindings),
            });
            if let Some(reference) = bindings
                .get_mut(&declaration)
                .and_then(|local| local.reference.as_mut())
            {
                reference.preserve(&preservation);
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::super::{AnalysisState, TreeView};
    use super::*;
    use crate::semantic::model::CheckedStatePath;
    use crate::semantic::places::{CaptureId, PlaceSets};
    use std::sync::Arc;

    /// [REF-1] Identical selectors do not identify independent choices.
    #[test]
    fn all_keeps_the_origin_of_a_selected_target() {
        let selected = |loop_id, formation| {
            let bound = |id| CapturedValue::new(CaptureId::source(id), CapturedTerm::Opaque);
            ReferenceSelection::Choice {
                origin: ReferenceSelectionOrigin::Loop(LoopReferenceToken {
                    loop_id: CheckedLoopId(loop_id),
                    owner: BindingId(3),
                }),
                suffix: vec![PlaceStep::Range(CapturedRange {
                    start: bound(formation),
                    end: bound(formation + 1),
                    all: true,
                })],
            }
        };
        let first = selected(1, 1);
        for current in [false, true] {
            assert!(!first.same_target_while(&selected(2, 3), current));
            assert!(first.same_target_while(&selected(1, 3), current));
        }
    }

    /// The former effect-root classification, including find/any's absence rules.
    fn scanned_effect_classification(
        resolved: &crate::ResolvedSyntaxUnit,
        id: DeclarationId,
    ) -> (Option<DeclarationId>, bool, bool) {
        (
            resolved
                .declarations()
                .iter()
                .find(|record| record.id() == id && record.role() == DeclarationRole::Parameter)
                .map(|record| record.id()),
            resolved
                .declarations()
                .iter()
                .any(|record| record.id() == id && record.role() == DeclarationRole::AtomicBinder),
            resolved.declarations().iter().any(|record| {
                record.id() == id
                    && matches!(
                        record.role(),
                        DeclarationRole::Parameter | DeclarationRole::AtomicBinder
                    )
            }),
        )
    }

    #[test]
    fn direct_effect_classification_matches_scan_for_every_role_and_absence() {
        crate::resolution::with_each_declaration_role(|resolved| {
            let declarations = DeclarationInventory {
                resolved,
                ledger_line_starts: Default::default(),
                target_ledger_sources: Default::default(),
                no_heap: false,
                tree: TreeView::new(resolved.syntax()).unwrap(),
            };
            let mut types = TypeContext::new(&declarations, crate::VerdictScope::Bundle);
            let mut body = BodyChecker::default();
            let mut analysis = AnalysisState::default();
            let checker = Checker::new(&mut types, &mut body, &mut analysis, true, None);
            for index in (0..=resolved.declarations().len()).chain([u32::MAX as usize]) {
                let id = DeclarationId::from_index(index).unwrap();
                let expected = scanned_effect_classification(resolved, id);
                let direct = resolved.declaration(id);
                let scanned = resolved
                    .declarations()
                    .iter()
                    .find(|record| record.id() == id);
                assert_eq!(direct, scanned);
                if let (Some(direct), Some(scanned)) = (direct, scanned) {
                    assert!(std::ptr::eq(direct, scanned), "return the very same record");
                }
                let local = LocalBinding {
                    binding: BindingId(0),
                    declaration: id,
                    mode: CheckedMode::Own,
                    ty: CheckedType::Integer(crate::semantic::model::IntegerType::U64),
                    live: true,
                    loop_depth: 0,
                    compiler_updated: false,
                    reference: None,
                    refinement_witnesses: Vec::new(),
                    handle_watch: None,
                    call_value: true,
                    read_only_state: false,
                };
                let mut bindings = HashMap::from([(id, local)]);
                let capture =
                    CapturedValue::new(CaptureId::source(0), CapturedTerm::Binding(BindingId(0)));
                let mut place = ResolvedPlace::binding(BindingId(0));
                place.path.push(PlaceStep::Field(2));
                assert_eq!(checker.captured_parameter(capture, &bindings), expected.0);
                assert_eq!(checker.is_atomic_binder(id), expected.1);
                // [EFF-1] an offset is a value parameter, while an effect
                // root is a reference parameter: exercise each in its mode.
                bindings.get_mut(&id).unwrap().mode = CheckedMode::Reference;
                assert_eq!(checker.captured_parameter(capture, &bindings), None);
                let effects = &checker.types.effect_graph;
                let nodes = checker
                    .growing_effect_paths(&checker.types.places.one(&place), &bindings)
                    .iter()
                    .filter_map(|paths| effects.node(paths))
                    .collect();
                let paths = effects.list(&nodes, Listing::Rejection);
                let expected_paths = if expected.2 {
                    vec![CheckedStatePath {
                        root: id,
                        steps: vec![CheckedEffectStep::Field(2)],
                    }]
                } else {
                    vec![]
                };
                assert_eq!(paths, expected_paths);
                bindings.get_mut(&id).unwrap().mode = CheckedMode::Own;
                assert!(
                    checker
                        .effect_paths_for_place(&checker.types.places.one(&place), &bindings,)
                        .is_empty()
                );
                bindings.get_mut(&id).unwrap().call_value = false;
                assert_eq!(checker.captured_parameter(capture, &bindings), None);
                checker.body.call_value_captures.insert(capture.capture);
                let superseded =
                    CapturedValue::new(capture.capture, CapturedTerm::Superseded(BindingId(0)));
                assert_eq!(
                    checker.captured_parameter(superseded, &bindings),
                    expected.0
                );
                // Recorded call-value captures do not turn a reference
                // parameter into an admitted value-parameter offset.
                for mode in [CheckedMode::Reference, CheckedMode::Range, CheckedMode::Run] {
                    bindings.get_mut(&id).unwrap().mode = mode;
                    assert_eq!(checker.captured_parameter(capture, &bindings), None);
                    assert_eq!(checker.captured_parameter(superseded, &bindings), None);
                }
                bindings.get_mut(&id).unwrap().mode = CheckedMode::Own;
                checker.body.call_value_captures.clear();
                bindings.clear();
                assert_eq!(checker.captured_parameter(capture, &bindings), None);
                assert!(
                    checker
                        .effect_paths_for_place(&checker.types.places.one(&place), &bindings,)
                        .is_empty()
                );
            }
        });
    }

    /// This module is the only place [REF-2]'s validity lattice can be read
    /// directly: `ReferenceInfo` is `pub(super)` inside
    /// `crate::semantic::check`, so `crate::semantic::tests` cannot name it.
    /// The source-level half of the same judgment — which programs the
    /// invalidation events actually reject — is in
    /// `crate::semantic::tests::references`.
    fn reference(sets: &Arc<PlaceSets>, binding: u32) -> ReferenceInfo {
        ReferenceInfo::formed(
            ReferenceKind::Single,
            sets.one(&ResolvedPlace::binding(BindingId(binding))),
            None,
        )
    }

    /// [OP-10, STATE-1, REF-2] ending an element-selection bound preserves
    /// descriptor storage, while an origin shift retains its stated broad
    /// invalidation and a nested element's measure follows that element.
    #[test]
    fn boundary_invalidation_preserves_direct_descriptor_references() {
        let sets = Arc::<PlaceSets>::default();
        let root = ResolvedPlace::binding(BindingId(0)).root;
        let window = sets.one(&ResolvedPlace::binding(BindingId(0)));
        let declaration = DeclarationId::from_index(0).unwrap();
        let local = |path: Vec<PlaceStep>| LocalBinding {
            binding: BindingId(1),
            declaration,
            mode: CheckedMode::Reference,
            ty: CheckedType::Integer(crate::semantic::model::IntegerType::U64),
            live: true,
            loop_depth: 0,
            compiler_updated: false,
            reference: Some(ReferenceInfo::formed(
                ReferenceKind::Single,
                sets.one(&ResolvedPlace {
                    atomic_aliases: Vec::new(),
                    root,
                    path,
                }),
                None,
            )),
            refinement_witnesses: Vec::new(),
            handle_watch: None,
            call_value: false,
            read_only_state: false,
        };
        for measure in [
            CheckedMeasure::Length,
            CheckedMeasure::Capacity,
            CheckedMeasure::Head,
        ] {
            let mut bindings =
                HashMap::from([(declaration, local(vec![PlaceStep::Measure(measure)]))]);
            Checker::invalidate_window_references(&mut bindings, &window, false);
            assert!(
                bindings[&declaration]
                    .reference
                    .as_ref()
                    .unwrap()
                    .is_valid()
            );
            Checker::invalidate_window_references(&mut bindings, &window, true);
            assert!(
                !bindings[&declaration]
                    .reference
                    .as_ref()
                    .unwrap()
                    .is_valid()
            );
        }
        let mut bindings = HashMap::from([(
            declaration,
            local(vec![
                PlaceStep::Index(CapturedValue::unknown()),
                PlaceStep::Measure(CheckedMeasure::Length),
            ]),
        )]);
        Checker::invalidate_window_references(&mut bindings, &window, false);
        assert!(
            !bindings[&declaration]
                .reference
                .as_ref()
                .unwrap()
                .is_valid()
        );
    }

    /// [REF-2] a freshly formed reference is valid, and validity is
    /// re-established only by forming the reference again: a second
    /// invalidating event does not overwrite the first, because the
    /// diagnostic names the event that made the reference invalid.
    #[test]
    fn invalidation_is_sticky_and_keeps_the_first_event() {
        let mut info = reference(&Arc::default(), 0);
        assert!(info.is_valid());
        info.invalidate(InvalidationEvent::PrefixWritten);
        assert_eq!(
            info.validity,
            ReferenceValidity::Invalid(InvalidationEvent::PrefixWritten)
        );
        info.invalidate(InvalidationEvent::RootScopeEnded);
        assert_eq!(
            info.validity,
            ReferenceValidity::Invalid(InvalidationEvent::PrefixWritten),
            "a second event must not relabel an already invalid reference"
        );
    }

    /// [REF-2] every remaining observable invalidating event, and no other, carries
    /// its own phrase into the diagnostic. The phrases are distinct, so a
    /// rejection names which event happened.
    #[test]
    fn every_invalidation_event_has_its_own_phrase() {
        let events = [
            InvalidationEvent::PrefixWritten,
            InvalidationEvent::PrefixMoved,
            InvalidationEvent::PrefixReleased,
            InvalidationEvent::CallWrite,
            InvalidationEvent::RootScopeEnded,
            InvalidationEvent::WindowBoundaryMoved,
        ];
        let mut phrases: Vec<&'static str> = events.iter().map(InvalidationEvent::phrase).collect();
        let written = phrases.len();
        phrases.sort_unstable();
        phrases.dedup();
        assert_eq!(phrases.len(), written, "two events share one phrase");
    }

    /// [REF-1] A projection of another holder's cover must lose the
    /// sender's identity before the first traversal using the new root.
    #[test]
    fn a_new_root_cover_belongs_to_the_receiving_header_holder() {
        let entry = ResolvedPlace::binding(BindingId(0));
        let sender = DescendantTarget {
            loop_id: CheckedLoopId(1),
            holder: BindingId(2),
            ty: CheckedType::Nominal(crate::semantic::model::NominalId(0)),
            range: true,
            readonly: false,
            frozen_content: false,
        };
        let receiver = DescendantTarget {
            loop_id: CheckedLoopId(2),
            holder: BindingId(3),
            ty: CheckedType::Bool,
            range: false,
            readonly: true,
            frozen_content: true,
        };
        let mut anchor = ResolvedPlace::fields(BindingId(1), vec![2]);
        anchor.atomic_aliases.push(BindingId(4));
        let mut incoming = anchor.clone();
        incoming.path.push(PlaceStep::Descendant(sender));
        incoming.push_subscript(CapturedValue::new(
            CaptureId::source(0),
            CapturedTerm::Literal(1),
        ));
        incoming.path.push(PlaceStep::Field(0));
        let incoming = incoming
            .loop_carried(
                receiver.loop_id,
                receiver.holder,
                &mut HeaderPositions::default(),
            )
            .expect("one captured index");
        anchor.path.push(PlaceStep::Descendant(receiver));
        let mut summary = LoopReferenceSummary::default();
        summary.enter(vec![LoopReferenceLocation {
            path: entry.clone(),
            target: receiver,
        }]);
        let expected = [entry, anchor];
        for changed in [true, false] {
            let location = LoopReferenceLocation {
                path: incoming.clone(),
                target: receiver,
            };
            assert_eq!(summary.add(location), changed);
            assert_eq!(summary.paths(), expected);
        }
    }

    /// [REF-1] what enters a header gives each root one description: its
    /// static shapes, or, where one of its locations is a cover, one cover at
    /// their common prefix, in either order. A second visit with the same
    /// entering locations gives the same description, also after a rebinding
    /// has added a root whose binding is no longer in scope.
    #[test]
    fn entering_locations_give_each_root_one_description_in_every_visit() {
        let target = |holder| DescendantTarget {
            loop_id: CheckedLoopId(1),
            holder: BindingId(holder),
            ty: CheckedType::Bool,
            range: false,
            readonly: false,
            frozen_content: false,
        };
        let own = target(3);
        let shape = |fields: &[u32]| ResolvedPlace::fields(BindingId(0), fields.to_vec());
        let cover = |fields: &[u32], target| {
            let mut path = shape(fields);
            path.path.push(PlaceStep::Descendant(target));
            path
        };
        let at = |path: &ResolvedPlace, target| LoopReferenceLocation {
            path: path.clone(),
            target,
        };
        let described = |entering: &[ResolvedPlace]| {
            let mut summary = LoopReferenceSummary::default();
            let visit = |summary: &mut LoopReferenceSummary| {
                summary.enter(entering.iter().map(|path| at(path, own)).collect());
                summary.paths()
            };
            let first = visit(&mut summary);
            assert_eq!(visit(&mut summary), first);

            let ended = ResolvedPlace::binding(BindingId(9));
            assert!(summary.add(at(&ended, own)));
            let mut with_ended = first.clone();
            with_ended.push(ended);
            assert_eq!(visit(&mut summary), with_ended);
            first
        };
        assert_eq!(
            described(&[shape(&[1, 0]), shape(&[2]), shape(&[1, 0])]),
            [shape(&[1, 0]), shape(&[2])]
        );
        assert_eq!(described(&[cover(&[1], target(4))]), [cover(&[1], own)]);
        for (left, right, prefix) in [
            (cover(&[1], target(4)), cover(&[2], target(5)), vec![]),
            (shape(&[1, 0]), cover(&[1, 2], target(4)), vec![1]),
        ] {
            let joined = [cover(&prefix, own)];
            assert_eq!(described(&[left.clone(), right.clone()]), joined);
            assert_eq!(described(&[right, left]), joined);
        }
    }

    /// [REF-1, PRE-1] the places a header lists are one for each root, for the key sets a holder
    /// follows as for its paths: the one shape of places that differ in captured values alone, or a
    /// cover that keeps a step whose values differ and every restriction one of the places crosses.
    /// The conformance cases show the verdicts of the paths and not how many places are listed.
    #[test]
    fn a_header_lists_one_place_for_each_root_() {
        use crate::semantic::places::sets::counted;
        let token = LoopReferenceToken {
            loop_id: CheckedLoopId(1),
            owner: BindingId(3),
        };
        let sets = Arc::<PlaceSets>::default();
        let at = |root, element: u64, field| {
            let mut path = ResolvedPlace::fields(BindingId(root), vec![2]);
            path.push_subscript(CapturedValue::new(
                CaptureId::source(u32::try_from(element).expect("a small number")),
                CapturedTerm::Literal(element),
            ));
            path.path.push(PlaceStep::Field(field));
            path
        };
        let mut positions = HeaderPositions::default();
        let mut described = |places: &Places| {
            counted::take();
            // Field 1 is the readonly one.
            let Ok(locations) = loop_header_locations(places, token, &mut positions, |path| {
                Ok(DescendantTarget {
                    readonly: path.path.last() == Some(&PlaceStep::Field(1)),
                    ..key_set_target(token)
                })
            }) else {
                panic!("no place fails");
            };
            let mut summary = LoopHolderSummary::default();
            summary.anchors.enter(locations);
            (counted::take().header, summary.anchors.description)
        };
        let one = sets.all(&[at(0, 0, 0), at(0, 1, 0), at(5, 0, 0)]);
        let (listed, shapes) = described(&one);
        assert_eq!(listed, 2, "one for each root");
        assert_eq!(
            shapes
                .iter()
                .map(|location| location.path.root)
                .collect::<Vec<_>>(),
            [0, 5].map(|root| PlaceRoot::Binding(BindingId(root)))
        );
        assert!(
            shapes
                .iter()
                .all(|location| !location.path.has_descendant()),
            "{shapes:?}"
        );

        let parted = sets.all(&[at(0, 0, 0), at(0, 1, 1), at(0, 2, 0)]);
        let (listed, cover) = described(&parted);
        assert_eq!(listed, 1);
        let [cover] = cover.as_slice() else {
            panic!("one cover: {cover:?}");
        };
        assert!(
            matches!(
                cover.path.path.as_slice(),
                [PlaceStep::Field(2), PlaceStep::Index(_), PlaceStep::Descendant(target)] if target.readonly
            ),
            "{cover:?}"
        );

        // A choice of two roots, and below it a choice of a readonly field:
        // both roots' places cross it, through one step they share.
        let roots = [0, 5].map(|root| sets.one(&ResolvedPlace::binding(BindingId(root))));
        let above = Places::join(roots).below([PlaceStep::Field(2)]);
        let chosen = Places::join([0, 1].map(|field| above.below([PlaceStep::Field(field)])));
        let (listed, covers) = described(&chosen);
        assert_eq!(listed, 2);
        assert_eq!(covers.len(), 2, "{covers:?}");
        assert!(
            covers.iter().all(|cover| matches!(
                cover.path.path.as_slice(),
                [PlaceStep::Field(2), PlaceStep::Descendant(target)] if target.readonly
            )),
            "each root keeps the restriction: {covers:?}"
        );
    }

    /// [REF-1] a cover keeps every restriction one of its locations crossed,
    /// in whichever order they came, and later visits of the header keep it,
    /// so the same rebindings change the description no further.
    #[test]
    fn a_cover_keeps_its_restrictions_in_every_visit() {
        let target = |readonly| DescendantTarget {
            loop_id: CheckedLoopId(1),
            holder: BindingId(3),
            ty: CheckedType::Bool,
            range: false,
            readonly,
            frozen_content: false,
        };
        let at = |field, readonly| LoopReferenceLocation {
            path: ResolvedPlace::fields(BindingId(0), vec![field]),
            target: target(readonly),
        };
        let mut cover = ResolvedPlace::binding(BindingId(0));
        cover.path.push(PlaceStep::Descendant(target(true)));
        for (entering, added) in [
            (at(0, false), at(1, true)),
            (at(1, true), at(0, false)),
            // What entered the header a second time lost its restriction.
            (at(1, false), at(1, true)),
        ] {
            let mut summary = LoopReferenceSummary::default();
            summary.enter(vec![entering.clone()]);
            assert!(summary.add(added.clone()));
            for _ in 0..2 {
                summary.enter(vec![entering.clone()]);
                assert!(!summary.add(added.clone()));
            }
            summary.add(at(2, false));
            assert_eq!(summary.paths(), [cover.clone()]);
        }
    }

    /// [REF-1] the join of two incoming edges is the union of the path sets
    /// and the meet of the validity facts, because every check on the binding
    /// must hold on every incoming edge.
    #[test]
    fn a_join_unions_the_paths_and_meets_the_validity() {
        let sets = Arc::default();
        let mut left = reference(&sets, 0);
        let right = reference(&sets, 1);
        left.join(&right);
        assert_eq!(
            left.paths.list(Listing::Rejection).len(),
            2,
            "the join is the union of the path sets"
        );
        assert!(left.is_valid(), "two valid edges join to a valid reference");

        let mut valid = reference(&sets, 0);
        let mut invalid = reference(&sets, 1);
        invalid.invalidate(InvalidationEvent::CallWrite);
        valid.join(&invalid);
        assert_eq!(
            valid.validity,
            ReferenceValidity::Invalid(InvalidationEvent::CallWrite),
            "one invalid edge makes the joined reference invalid"
        );
    }

    /// [REF-1] a join does not duplicate a path both edges already name.
    #[test]
    fn a_join_keeps_one_copy_of_a_shared_path() {
        let sets = Arc::default();
        let mut left = reference(&sets, 0);
        let right = reference(&sets, 0);
        left.join(&right);
        assert_eq!(left.paths.list(Listing::Rejection).len(), 1);
    }

    /// [REF-1] an index one edge wrote the binding of after the formation is
    /// superseded after the join: both edges still hold the one capture, so
    /// the joined reference keeps one member, and the binding's spelling no
    /// longer names its index. Another capture from the same binding keeps
    /// its spelling.
    #[test]
    fn a_join_supersedes_an_index_one_edge_wrote() {
        use crate::semantic::places::{CaptureId, CapturedTerm, CapturedValue};
        let sets = Arc::<PlaceSets>::default();
        let indexed = |capture: u32| {
            let mut place = ResolvedPlace::binding(BindingId(0));
            place.push_subscript(CapturedValue::new(
                CaptureId::source(capture),
                CapturedTerm::Binding(BindingId(1)),
            ));
            ReferenceInfo::formed(ReferenceKind::Single, sets.one(&place), None)
        };
        let mut unwritten = indexed(0);
        let mut written = indexed(0);
        written.paths = written
            .paths
            .superseding(&[(None, CapturedTerm::Binding(BindingId(1)))]);
        unwritten.join(&written);
        assert_eq!(unwritten.paths, written.paths);

        // A key set selected by the same index follows the same rule, here
        // where no path of the reference holds the index.
        let over_set = |anchor: &ReferenceInfo| {
            let map = ResolvedPlace::binding(BindingId(2));
            let mut entries = ReferenceInfo::formed(ReferenceKind::Single, sets.one(&map), None);
            entries.anchors.clone_from(&anchor.paths);
            entries
        };
        let mut entries = over_set(&indexed(0));
        entries.join(&over_set(&written));
        assert_eq!(entries.anchors, written.paths);

        let mut other_formation = indexed(1);
        other_formation.join(&written);
        let joined = other_formation.paths.list(Listing::Rejection);
        assert_eq!(joined.len(), 2);
        assert_eq!(
            joined[0]
                .path
                .iter()
                .filter_map(|step| step.spelled_index())
                .collect::<Vec<_>>(),
            [(CaptureId::source(1), CapturedTerm::Binding(BindingId(1)))]
        );
    }

    /// [REF-1, STATE-3] a reference to selected payload storage captures its
    /// projected offset: a write of the offset's support ends that offset's
    /// spelling there. A holder-only replacement and a write of another
    /// field leave it current.
    #[test]
    fn a_support_write_supersedes_a_projected_offset_in_a_payload_reference() {
        use crate::semantic::places::{CaptureId, CapturedTerm, CapturedValue};
        crate::resolution::with_each_declaration_role(|resolved| {
            let declarations = DeclarationInventory {
                resolved,
                ledger_line_starts: Default::default(),
                target_ledger_sources: Default::default(),
                no_heap: false,
                tree: TreeView::new(resolved.syntax()).unwrap(),
            };
            let types = TypeContext::new(&declarations, crate::VerdictScope::Bundle);
            // `let r = &t[s.k].Some.value;`: t is BindingId(0), s BindingId(1).
            let field = |ordinal: u32| {
                let mut place = ResolvedPlace::binding(BindingId(1));
                place.path.push(PlaceStep::Field(ordinal));
                place
            };
            let id = types.captured_places.intern(field(0));
            let mut target = ResolvedPlace::binding(BindingId(0));
            target.push_subscript(CapturedValue::new(
                CaptureId::source(0),
                CapturedTerm::Place(id),
            ));
            target.path.push(PlaceStep::Payload {
                variant: 0,
                field: 0,
            });
            let declaration = DeclarationId::from_index(0).unwrap();
            let fresh = || {
                HashMap::from([(
                    declaration,
                    LocalBinding {
                        binding: BindingId(0),
                        declaration,
                        mode: CheckedMode::Own,
                        ty: CheckedType::Integer(crate::semantic::model::IntegerType::U64),
                        live: true,
                        loop_depth: 0,
                        compiler_updated: false,
                        reference: Some(ReferenceInfo::formed(
                            ReferenceKind::Single,
                            types.places.one(&target),
                            None,
                        )),
                        refinement_witnesses: Vec::new(),
                        handle_watch: None,
                        call_value: false,
                        read_only_state: false,
                    },
                )])
            };
            let offset_term = |bindings: &HashMap<DeclarationId, LocalBinding>| {
                let target = bindings[&declaration].reference.as_ref().unwrap();
                assert!(target.is_valid(), "superseding writes no referent storage");
                let place = target.paths.single().expect("one referent");
                let [PlaceStep::Index(value), PlaceStep::Payload { .. }] = place.path.as_slice()
                else {
                    panic!("the target keeps its subscript and payload steps");
                };
                value.term
            };

            let mut bindings = fresh();
            types.supersede_reference_offsets(&mut bindings, &types.places.one(&field(1)), false);
            assert_eq!(offset_term(&bindings), CapturedTerm::Place(id));
            types.supersede_reference_offsets(&mut bindings, &types.places.one(&field(0)), true);
            assert_eq!(offset_term(&bindings), CapturedTerm::Place(id));
            types.supersede_reference_offsets(&mut bindings, &types.places.one(&field(0)), false);
            assert_eq!(offset_term(&bindings), CapturedTerm::SupersededPlace(id));
        });
    }

    /// [REF-1] classify when a contribution retains its entering shape and
    /// when it needs a descendant summary instead.
    #[test]
    fn shape_classification_ignores_indices_but_distinguishes_descent() {
        let sets = Arc::<PlaceSets>::default();
        let indexed = |capture: u32, value: u64| {
            let mut place = ResolvedPlace::binding(BindingId(0));
            place.push_subscript(crate::semantic::places::CapturedValue::new(
                crate::semantic::places::CaptureId::source(capture),
                crate::semantic::places::CapturedTerm::Literal(value),
            ));
            ReferenceInfo::formed(ReferenceKind::Single, sets.one(&place), None)
        };
        let first = indexed(0, 1);
        let moved = indexed(1, 2);
        assert!(
            first.shape_agrees_with(&moved),
            "a rebinding may move the captured index value"
        );

        let mut longer = ResolvedPlace::binding(BindingId(0));
        longer.push_subscript(crate::semantic::places::CapturedValue::new(
            crate::semantic::places::CaptureId::source(2),
            crate::semantic::places::CapturedTerm::Literal(1),
        ));
        longer.path.push(PlaceStep::Field(0));
        let extended = ReferenceInfo::formed(ReferenceKind::Single, sets.one(&longer), None);
        assert!(
            !first.shape_agrees_with(&extended),
            "descent leaves the entering static shape and needs a cover"
        );
    }
}
