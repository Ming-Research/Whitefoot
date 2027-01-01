//! What a statement borrows and what it releases, as ends of storage
//! lifetimes, and which of them two overlapped statements may not both hold.
//!
//! A callee may release storage that a call beside it still borrows without
//! an access that [PAR-1] compares: its row need not read a reference it
//! ignores. So a group of overlapped calls ends before a statement whose
//! ends meet an earlier member's. The ends are formed here, once, from the
//! checked tree; a checker answers only whether two of them are apart
//! ([`EndsApart`]), and an end that is unknown, or a pair nothing answers
//! for, counts as meeting.

use std::collections::HashSet;

use super::recognize::{
    call_projection, conditional_call, container_steps, field_steps, named_binding,
};
use super::{ProgramOverlap, Site, added};
use crate::NodePath;
use crate::semantic::model::{
    CheckedExpression, CheckedMode, CheckedPlaceStep, CheckedSetTarget, CheckedStatePath,
    CheckedStatement, CheckedType, expression_children,
};
use crate::semantic::places::{
    Listing, PlaceMap, PlaceRoot, PlaceStep, ResolvedPlace, SeparationOracle, named_place,
    places_overlap,
};

/// The declared effect row of one concrete function, as a caller
/// reads it: the callable boundary only, with no fact of its body.
#[derive(Clone, Debug, Default)]
pub(crate) struct CalleeBoundary {
    pub(crate) name: String,
    pub(crate) parameter_declarations: Vec<crate::DeclarationId>,
    pub(crate) parameter_modes: Vec<CheckedMode>,
    /// Whether consuming each owned parameter, or writing through each
    /// reference parameter (including view elements), can release storage.
    /// Used only by the lowering boundary, never by the permission verdict.
    pub(crate) parameter_releases: Vec<bool>,
    pub(crate) writes: Vec<CheckedStatePath>,
}

/// Which of two statements, earlier first.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PairSide {
    First,
    Second,
}

/// Storage lifetime effects beyond the reads and writes [PAR-1] separates.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct CallStorageEffects {
    pub(crate) borrowed: Vec<StoragePlace>,
    pub(crate) released: Vec<StoragePlace>,
}

/// A resolved lifetime boundary and the actual that supplied it. A loaded
/// owner slot or argument cleanup covers the owner of the cited selection.
/// `None` is a place whose root is unknown and overlaps every place; `end`
/// says which storage of the statement it is all the same.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct StoragePlace {
    pub(crate) place: Option<ResolvedPlace>,
    pub(crate) source: NodePath,
    pub(crate) owner: bool,
    pub(crate) end: End,
}

/// Which storage of its statement an end is, for a checker that finds it in
/// a form of its own.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct End {
    /// The node of the call, the formation, the move or the `set`.
    pub(crate) node: NodePath,
    pub(crate) kind: EndKind,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum EndKind {
    /// What the call's argument at this position names, or is moved from.
    Argument(usize),
    /// The place a reference is formed to.
    Formation,
    /// The owner slot the formation loads to go through a `Box`, by how many
    /// it goes through before.
    OwnerSlot(usize),
    /// The map in which a formation selects an entry to write.
    EnteredMap,
    /// The whole owner a move out of a part of it cleans up.
    MovedOwner,
    /// The place whose old owner a `set` displaces.
    Displaced,
    /// A statement form with no ends described.
    Unknown,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CallStorageConflict {
    pub(crate) releasing: PairSide,
    pub(crate) released: ConflictEnd,
    pub(crate) borrowed: ConflictEnd,
}

/// One end of a conflict, as the report names it: a [`StoragePlace`] with
/// only whether its place is known.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ConflictEnd {
    pub(crate) known: bool,
    pub(crate) source: NodePath,
    pub(crate) owner: bool,
    pub(crate) end: End,
}

impl From<&StoragePlace> for ConflictEnd {
    fn from(end: &StoragePlace) -> Self {
        let StoragePlace {
            place,
            source,
            owner,
            end,
        } = end;
        Self {
            known: place.is_some(),
            source: source.clone(),
            owner: *owner,
            end: end.clone(),
        }
    }
}

/// The answer a checker gives: whether the storage of an end that one of two
/// statements releases and that of an end the other borrows are proved
/// apart. Neither place is unknown. A checker with no proof says no.
pub(crate) trait EndsApart {
    /// `releasing` is the statement whose end is `released`; the other one's
    /// is `borrowed`.
    fn apart(&self, releasing: PairSide, released: &StoragePlace, borrowed: &StoragePlace) -> bool;
}

/// [OWN-7]'s relation on the resolved places, with what the oracle proves.
impl<Oracle: SeparationOracle> EndsApart for Oracle {
    fn apart(
        &self,
        _releasing: PairSide,
        released: &StoragePlace,
        borrowed: &StoragePlace,
    ) -> bool {
        match (&released.place, &borrowed.place) {
            (Some(released), Some(borrowed)) => !places_overlap(self, released, borrowed),
            _ => false,
        }
    }
}

impl CallStorageEffects {
    /// The ends of a statement form this does not describe: one unknown end
    /// of each kind, which meets every other.
    fn unknown(source: &NodePath) -> Self {
        let unknown = StoragePlace {
            place: None,
            source: source.clone(),
            owner: false,
            end: End {
                node: source.clone(),
                kind: EndKind::Unknown,
            },
        };
        Self {
            borrowed: vec![unknown.clone()],
            released: vec![unknown],
        }
    }

    fn absorb(&mut self, other: Self) {
        self.borrowed.extend(other.borrowed);
        self.released.extend(other.released);
    }

    /// The first two ends, one released and one borrowed, of this earlier
    /// statement and the later `other` that `answers` does not say are apart.
    pub(crate) fn conflict(
        &self,
        answers: &dyn EndsApart,
        other: &Self,
    ) -> Option<CallStorageConflict> {
        for (releasing, released, borrowed) in [
            (PairSide::First, &self.released, &other.borrowed),
            (PairSide::Second, &other.released, &self.borrowed),
        ] {
            for release in released {
                for borrow in borrowed {
                    let meet = match (&release.place, &borrow.place) {
                        // A loaded owner slot is not storage of any place
                        // below it: those lie in the block it points to, and a
                        // release frees and writes only its own subtree. Path
                        // length alone is not ancestry (a range step and an
                        // index name one slot at different depths); the full
                        // formation borrow recorded beside every slot still
                        // meets such a release.
                        (Some(released), Some(slot)) if borrow.owner => {
                            released.path.len() <= slot.path.len()
                                && !answers.apart(releasing, release, borrow)
                        }
                        (Some(_), Some(_)) => !answers.apart(releasing, release, borrow),
                        _ => true,
                    };
                    if meet {
                        return Some(CallStorageConflict {
                            releasing,
                            released: release.into(),
                            borrowed: borrow.into(),
                        });
                    }
                }
            }
        }
        None
    }
}

/// The lifetime boundary of a call and a later statement of its block. The
/// text is prepared while source spellings exist, and emitted only if this
/// conflict actually ends an overlap group.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CallStoragePair {
    pub(crate) first: NodePath,
    pub(crate) second: NodePath,
    pub(crate) first_name: String,
    pub(crate) second_name: String,
    pub(crate) conflict: Option<CallStorageConflict>,
    pub(crate) ledger: String,
}

/// The boundary of each call among `sites`, the statements of one block in
/// order, and every later one, by `conflict` of their two positions. The
/// calls of a group need not be adjacent: a statement that is no call runs on
/// the owning thread inside the window and may form borrowed arguments.
pub(in crate::semantic) fn storage_pairs(
    sites: &[Site],
    mut conflict: impl FnMut(usize, usize) -> Option<CallStorageConflict>,
) -> Vec<CallStoragePair> {
    let mut pairs = Vec::new();
    for (index, first) in sites.iter().enumerate() {
        if first.call.is_none() {
            continue;
        }
        for (later, second) in sites.iter().enumerate().skip(index + 1) {
            pairs.push(CallStoragePair {
                first: first.statement.clone(),
                second: second.statement.clone(),
                first_name: first.callee_name.clone(),
                second_name: second.callee_name.clone(),
                conflict: conflict(index, later),
                ledger: String::new(),
            });
        }
    }
    pairs
}

/// The source facts one ledger line needs, supplied by the checker because
/// only the checker still holds the syntax tree and the source bundle.
pub(crate) trait LedgerSource {
    /// Why a node path could not be resolved.
    type Error;

    /// The name a reader is shown for one node's source, and its one-based
    /// line. That is the host path the driver read the bytes from, not the
    /// bundle's own portable key, because every consumer of this pair prints
    /// it for a person to open.
    fn location(&self, path: &NodePath) -> Result<(String, u64), Self::Error>;

    /// The exact canonical source spelling of one node.
    fn spelling(&self, path: &NodePath) -> Result<String, Self::Error>;
}

/// Prepares the text of each conflict between two statements that a group may
/// hold, while the source it cites is at hand.
pub(crate) fn prepare_storage_ledger<Source: LedgerSource>(
    overlap: &mut ProgramOverlap,
    source: &Source,
) -> Result<(), Source::Error> {
    for function in &mut overlap.functions {
        let grouped = function
            .runs
            .iter()
            .flatten()
            .chain(function.pairs.iter().flatten())
            .map(|site| &site.statement)
            .collect::<HashSet<_>>();
        for counted in &mut function.loops {
            for refusal in &mut counted.added {
                refusal.ledger = added::ledger(refusal, source)?;
            }
        }
        for pair in &mut function.added {
            if !grouped.contains(&pair.first) || !grouped.contains(&pair.second) {
                continue;
            }
            let (path, line) = source.location(&pair.first)?;
            let (_, second_line) = source.location(&pair.second)?;
            pair.refusal.ledger = format!(
                "PAR actualization  {path}:{line}  pair through line {second_line}  narrowed: {}",
                added::ledger(&pair.refusal, source)?
            );
        }
        for pair in &mut function.storage {
            let Some(conflict) = &pair.conflict else {
                continue;
            };
            if !grouped.contains(&pair.first) || !grouped.contains(&pair.second) {
                continue;
            }
            let (path, line) = source.location(&pair.first)?;
            let (_, second_line) = source.location(&pair.second)?;
            let (releasing, borrowing) = match conflict.releasing {
                PairSide::First => ("s1", "s2"),
                PairSide::Second => ("s2", "s1"),
            };
            pair.ledger = format!(
                "PAR actualization  {path}:{line}  pair({}, {}) through line {second_line}  narrowed: release/borrow conflict; {releasing} releases {} overlapping {} borrowed by {borrowing}",
                pair.first_name,
                pair.second_name,
                storage_place(&conflict.released, source)?,
                storage_place(&conflict.borrowed, source)?,
            );
        }
    }
    Ok(())
}

fn storage_place<Source: LedgerSource>(
    place: &ConflictEnd,
    source: &Source,
) -> Result<String, Source::Error> {
    let spelling = source.spelling(&place.source)?;
    Ok(if !place.known {
        format!("unknown storage at {spelling}")
    } else if place.owner {
        format!("owner storage at {spelling}")
    } else {
        format!("storage at {spelling}")
    })
}

/// What `statement` borrows and releases, with everything a match rooted in
/// a call does in its arms.
///
/// The match is exhaustive on purpose: a statement form with no ends given
/// here would let a group free what an earlier call still borrows. The forms
/// not described give unknown ends. What the end of an arm releases needs
/// none: a group's calls have joined before the match dispatches.
pub(in crate::semantic) fn statement_storage(
    places: &PlaceMap,
    boundaries: &[CalleeBoundary],
    statement: &CheckedStatement,
) -> CallStorageEffects {
    let value =
        |value: &CheckedExpression, node: &NodePath| value_storage(places, boundaries, value, node);
    match statement {
        // A source proof is erased before lowering.
        CheckedStatement::Proof(_) => CallStorageEffects::default(),
        CheckedStatement::Let {
            node_path,
            value: written,
            ..
        }
        | CheckedStatement::Evaluate {
            node_path,
            value: written,
        }
        | CheckedStatement::DropExpression {
            node_path,
            value: written,
            ..
        } => value(written, node_path),
        CheckedStatement::Set {
            node_path,
            target,
            value: written,
            releases_displaced_storage,
            ..
        } => {
            let mut effects = value(written, node_path);
            if *releases_displaced_storage {
                // Replacing an owner releases its old storage even when the
                // right-hand side contains no call.
                let displaced = target_places(places, target);
                let displaced = if displaced.is_empty() {
                    vec![None]
                } else {
                    displaced.into_iter().map(Some).collect()
                };
                effects
                    .released
                    .extend(displaced.into_iter().map(|place| StoragePlace {
                        place,
                        source: node_path.clone(),
                        owner: false,
                        end: End {
                            node: node_path.clone(),
                            kind: EndKind::Displaced,
                        },
                    }));
            }
            effects
        }
        CheckedStatement::Match {
            scrutinee: scrutinee @ CheckedExpression::UserCall { call, .. },
            arms,
            ..
        } => {
            let mut effects = value(scrutinee, call);
            for child in arms.iter().flat_map(|arm| &arm.body) {
                effects.absorb(statement_storage(places, boundaries, child));
            }
            effects
        }
        CheckedStatement::Match { node_path, .. } => match conditional_call(statement) {
            Some(conditional) => {
                let mut effects = value(conditional.scrutinee, conditional.site);
                effects.absorb(statement_storage(places, boundaries, conditional.statement));
                effects
            }
            None => CallStorageEffects::unknown(node_path),
        },
        // A loop here ends the group before it: the length and the pointers
        // its split would read first are compared with no earlier member's
        // writes. Ends described for a loop need that comparison too.
        CheckedStatement::DestructuringLet { node_path, .. }
        | CheckedStatement::PropagateLet { node_path, .. }
        | CheckedStatement::ValueMatchLet { node_path, .. }
        | CheckedStatement::Loop { node_path, .. }
        | CheckedStatement::CountedRange { node_path, .. }
        | CheckedStatement::Atomic { node_path, .. }
        | CheckedStatement::Return { node_path, .. }
        | CheckedStatement::Give { node_path, .. }
        | CheckedStatement::Break { node_path, .. }
        | CheckedStatement::Continue { node_path, .. } => CallStorageEffects::unknown(node_path),
    }
}

/// The places a `set` of `target` writes; empty where they are not resolved.
pub(in crate::semantic) fn target_places(
    places: &PlaceMap,
    target: &CheckedSetTarget,
) -> Vec<ResolvedPlace> {
    match target {
        CheckedSetTarget::Place(target) => places.resolve(
            PlaceRoot::Binding(target.binding),
            &field_steps(&target.fields),
        ),
        // [REF-4] a range reference names one path, so the element a
        // subscript through it writes is that path extended by the index.
        CheckedSetTarget::RangeIndex(target) => places.resolve(
            PlaceRoot::Binding(target.root.binding),
            &target.place_path(),
        ),
        CheckedSetTarget::Storage(target) => places.resolve(target.root, &container_steps(target)),
    }
}

/// What evaluating `expression`, of the node `source`, borrows and releases:
/// each call's reference actuals and the storage it may release, each
/// reference formed with the owner slots its formation loads, and the owner a
/// move out of a part cleans up.
fn value_storage(
    places: &PlaceMap,
    boundaries: &[CalleeBoundary],
    expression: &CheckedExpression,
    source: &NodePath,
) -> CallStorageEffects {
    let mut effects = CallStorageEffects::default();
    let mut pending = vec![(expression, source)];
    while let Some((expression, source)) = pending.pop() {
        if let Some(call) = call_projection(expression) {
            if let Some(signature) = boundaries.get(call.target.0 as usize) {
                let writes = call
                    .formal_effects
                    .map_or(&signature.writes, |row| &row.writes);
                for (index, mode) in signature.parameter_modes.iter().enumerate() {
                    let argument = call.arguments.get(index);
                    let source = call.argument_nodes.get(index).unwrap_or(call.call);
                    let end = End {
                        node: call.call.clone(),
                        kind: EndKind::Argument(index),
                    };
                    if mode.is_reference() {
                        extend_storage_places(
                            &mut effects.borrowed,
                            places,
                            argument,
                            source,
                            &end,
                        );
                    }
                    // A range parameter's type is its element type. A
                    // write anywhere below a reference formal may release
                    // an owning part of its referent.
                    let written =
                        signature
                            .parameter_declarations
                            .get(index)
                            .is_none_or(|declaration| {
                                writes.iter().any(|path| path.root == *declaration)
                            });
                    if (*mode == CheckedMode::Own || written)
                        && signature
                            .parameter_releases
                            .get(index)
                            .copied()
                            .unwrap_or(true)
                    {
                        extend_storage_places(
                            &mut effects.released,
                            places,
                            argument,
                            source,
                            &end,
                        );
                    }
                }
            } else {
                effects.absorb(CallStorageEffects::unknown(source));
            }
        }
        let end = |kind| End {
            node: expression.carrier().unwrap_or(source).clone(),
            kind,
        };
        match expression {
            CheckedExpression::Project {
                binding,
                residual_drops,
                ..
            } if !residual_drops.is_empty() => {
                // Moving a selected field also cleans up its siblings:
                // the consumed aggregate, not the selected argument, is
                // the lifetime boundary [WIN-3, STOR-3].
                effects.released.extend(
                    storage_places_at(places, PlaceRoot::Binding(*binding), &[])
                        .into_iter()
                        .map(|place| StoragePlace {
                            place,
                            source: source.clone(),
                            owner: true,
                            end: end(EndKind::MovedOwner),
                        }),
                );
            }
            CheckedExpression::BoxTake {
                binding, cleanup, ..
            } if !cleanup.is_empty() => {
                effects.released.extend(
                    storage_places_at(places, PlaceRoot::Binding(*binding), &[])
                        .into_iter()
                        .map(|place| StoragePlace {
                            place,
                            source: source.clone(),
                            owner: true,
                            end: end(EndKind::MovedOwner),
                        }),
                );
            }
            CheckedExpression::BorrowAddressed { .. }
            | CheckedExpression::BorrowRangeIndex { .. }
            | CheckedExpression::BorrowSegment { .. }
            | CheckedExpression::RangeOf { .. } => {
                extend_storage_places(
                    &mut effects.borrowed,
                    places,
                    Some(expression),
                    source,
                    &end(EndKind::Formation),
                );
                // Selecting an entry to write may free another, so it
                // stays apart from every use of the map [SHARE-2].
                effects
                    .released
                    .extend(
                        entered_maps(expression)
                            .into_iter()
                            .map(|map| StoragePlace {
                                place: Some(map),
                                source: source.clone(),
                                owner: false,
                                end: end(EndKind::EnteredMap),
                            }),
                    );
                if let Some(named) = named_place(expression) {
                    let (mut prefix, mut loaded) = (Vec::new(), 0);
                    for step in named.steps.iter().chain(&named.suffix) {
                        if *step == PlaceStep::Deref {
                            // Only the written formation loads this Box
                            // slot. Forwarding a reference to a subtree
                            // does not reload its resolved ancestors.
                            effects.borrowed.extend(
                                storage_places_at(places, named.root, &prefix)
                                    .into_iter()
                                    .map(|place| StoragePlace {
                                        place,
                                        source: source.clone(),
                                        owner: true,
                                        end: end(EndKind::OwnerSlot(loaded)),
                                    }),
                            );
                            loaded += 1;
                        }
                        prefix.push(*step);
                    }
                }
            }
            _ => {}
        }
        if let Some(call) = call_projection(expression) {
            pending.extend(call.arguments.iter().enumerate().map(|(index, argument)| {
                (
                    argument,
                    call.argument_nodes.get(index).unwrap_or(call.call),
                )
            }));
        } else {
            pending.extend(
                expression_children(expression)
                    .into_iter()
                    .map(|child| (child, source)),
            );
        }
    }
    effects
}

/// Resolve storage for the lowering boundary. An empty reference inventory
/// leaves even the referent's root unknown: the holder is not that root.
fn storage_places_at(
    places: &PlaceMap,
    root: PlaceRoot,
    path: &[PlaceStep],
) -> Vec<Option<ResolvedPlace>> {
    let resolved = places.resolve(root, path);
    if resolved.is_empty() {
        vec![None]
    } else {
        resolved.into_iter().map(Some).collect()
    }
}

fn extend_storage_places(
    into: &mut Vec<StoragePlace>,
    places: &PlaceMap,
    expression: Option<&CheckedExpression>,
    source: &NodePath,
    end: &End,
) {
    let mut resolved = Vec::new();
    resolve_storage_places(&mut resolved, places, expression);
    into.extend(resolved.into_iter().map(|place| StoragePlace {
        place,
        source: source.clone(),
        owner: false,
        end: end.clone(),
    }));
}

fn resolve_storage_places(
    into: &mut Vec<Option<ResolvedPlace>>,
    places: &PlaceMap,
    expression: Option<&CheckedExpression>,
) {
    if let Some(named) = expression.and_then(named_place) {
        let path = named
            .steps
            .iter()
            .chain(&named.suffix)
            .copied()
            .collect::<Vec<_>>();
        into.extend(storage_places_at(places, named.root, &path));
    } else if let Some(binding) = expression.and_then(named_binding) {
        // A known root with no classified selection covers all of that
        // root's storage. Resolve reference holders before widening it.
        into.extend(
            storage_places_at(places, PlaceRoot::Binding(binding), &[])
                .into_iter()
                .map(|place| {
                    place.map(|mut place| {
                        place.path.clear();
                        place
                    })
                }),
        );
    } else {
        into.push(None);
    }
}

/// The maps in which forming the reference `expression`, which may be written
/// through, may add an entry and free an emptied one: no other access of such
/// a map may run beside it. A path selects entries of a map only by its last
/// subscript [OP-4].
pub(in crate::semantic) fn entered_maps(expression: &CheckedExpression) -> Vec<ResolvedPlace> {
    let (last, entries) = match expression {
        CheckedExpression::BorrowAddressed {
            root,
            writable: true,
            write_places,
            ..
        } => (root.path.last(), write_places),
        CheckedExpression::BorrowRangeIndex {
            place,
            writable: true,
            write_places,
            ..
        } => (place.path.last(), write_places),
        _ => return Vec::new(),
    };
    // Of the bases a subscript has, only a map is a nominal type.
    if !matches!(last, Some(CheckedPlaceStep::Subscript(index)) if matches!(index.base_type, CheckedType::Nominal(_)))
    {
        return Vec::new();
    }
    entries
        .above_last(|step| matches!(step, PlaceStep::Index(_) | PlaceStep::Entries(_)))
        .list(Listing::HandOver)
}

#[cfg(test)]
mod storage_tests {
    use super::*;
    use crate::semantic::model::BindingId;
    use crate::semantic::places::{
        CaptureId, CapturedRange, CapturedTerm, CapturedValue, UnprovedSeparations,
    };

    /// The storage boundary must ask its caller's oracle for index proofs,
    /// just as it does for the range proofs exercised through lowering.
    struct DistinctIndices(CapturedValue, CapturedValue);

    impl SeparationOracle for DistinctIndices {
        fn indices_distinct(&self, left: CapturedValue, right: CapturedValue) -> bool {
            (left == self.0 && right == self.1) || (left == self.1 && right == self.0)
        }
        fn ranges_disjoint(&self, _left: CapturedRange, _right: CapturedRange) -> bool {
            false
        }
        fn index_is_live(&self, _window: &ResolvedPlace, _index: CapturedValue) -> bool {
            false
        }
        fn index_outside_range(&self, _index: CapturedValue, _range: CapturedRange) -> bool {
            false
        }
        fn range_within_length(&self, _window: &ResolvedPlace, _range: CapturedRange) -> bool {
            false
        }
        fn window_length_is_shared(&self, _window: &ResolvedPlace) -> bool {
            false
        }
    }

    /// One answer for every two ends.
    struct Always(bool);

    impl EndsApart for Always {
        fn apart(&self, _: PairSide, _: &StoragePlace, _: &StoragePlace) -> bool {
            self.0
        }
    }

    /// A loaded owner slot meets a release of its own subtree or one above
    /// it, never one strictly below it, which frees nothing of the slot. Any
    /// other end meets the same release.
    #[test]
    fn an_owner_slot_meets_no_release_below_it() {
        let end = |path: Vec<PlaceStep>, owner| StoragePlace {
            place: Some(ResolvedPlace {
                root: PlaceRoot::Binding(BindingId(0)),
                path,
            }),
            source: NodePath {
                components: vec![0],
            },
            owner,
            end: End {
                node: NodePath {
                    components: vec![0],
                },
                kind: if owner {
                    EndKind::OwnerSlot(0)
                } else {
                    EndKind::Formation
                },
            },
        };
        let slot = || vec![PlaceStep::Field(0)];
        let below = || vec![PlaceStep::Field(0), PlaceStep::Deref];
        for (released, owner, meets) in [
            (vec![], true, true),
            (slot(), true, true),
            (below(), true, false),
            (below(), false, true),
        ] {
            let release = CallStorageEffects {
                released: vec![end(released, false)],
                borrowed: Vec::new(),
            };
            let borrow = CallStorageEffects {
                released: Vec::new(),
                borrowed: vec![end(slot(), owner)],
            };
            assert_eq!(release.conflict(&Always(false), &borrow).is_some(), meets);
            assert_eq!(borrow.conflict(&Always(false), &release).is_some(), meets);
            assert!(release.conflict(&Always(true), &borrow).is_none());
        }
    }

    #[test]
    fn storage_conflicts_consume_index_proofs_but_never_separate_unknown_roots() {
        let left = CapturedValue::new(CaptureId::source(1), CapturedTerm::Binding(BindingId(1)));
        let right = CapturedValue::new(CaptureId::source(2), CapturedTerm::Binding(BindingId(2)));
        let oracle = DistinctIndices(left, right);
        let place = |index| StoragePlace {
            place: Some(ResolvedPlace {
                root: PlaceRoot::Binding(BindingId(0)),
                path: vec![PlaceStep::Index(index)],
            }),
            source: NodePath {
                components: vec![0],
            },
            owner: false,
            end: End {
                node: NodePath {
                    components: vec![0],
                },
                kind: EndKind::Formation,
            },
        };
        let mut release = CallStorageEffects {
            released: vec![place(left)],
            borrowed: Vec::new(),
        };
        let mut borrow = CallStorageEffects {
            released: Vec::new(),
            borrowed: vec![place(right)],
        };
        assert!(release.conflict(&UnprovedSeparations, &borrow).is_some());
        assert!(release.conflict(&oracle, &borrow).is_none());
        assert!(borrow.conflict(&oracle, &release).is_none());
        borrow.borrowed[0].place = None;
        assert!(release.conflict(&oracle, &borrow).is_some());
        assert!(borrow.conflict(&oracle, &release).is_some());
        borrow.borrowed[0] = place(right);
        release.released[0].place = None;
        assert!(release.conflict(&oracle, &borrow).is_some());
        assert!(borrow.conflict(&oracle, &release).is_some());
        release.released[0] = place(left);
        borrow.borrowed[0] = place(left);
        assert!(
            release.conflict(&oracle, &borrow).is_some(),
            "equal indices still overlap"
        );
        borrow.borrowed[0].place.as_mut().unwrap().path.clear();
        assert!(
            release.conflict(&oracle, &borrow).is_some(),
            "a prefix still overlaps"
        );
    }
}
