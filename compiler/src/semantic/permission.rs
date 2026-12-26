//! The permission judgment [PAR-1]: whether two adjacent statements of one
//! block may be executed with their evaluations overlapped, and which runs of
//! adjacent statements may all overlap.
//!
//! P is a compiler-internal legality judgment. It refuses nothing, changes no
//! acceptance, and grants no lowering by itself; it records, per analyzed
//! block, which adjacent pairs may overlap and which runs the checked program
//! hands the backend as overlap groups.
//!
//! # The judgment
//!
//! [PAR-1] admits an overlap of two *adjacent* statements "exactly when the
//! first's write paths are disjoint from the second's read and write paths
//! and the second's write paths are disjoint from the first's, using the same
//! path-overlap and index/range-disjointness judgment as [EFF-5] and
//! [OWN-7]". Read/read overlap is admitted. There is no window of interposed
//! statements: two calls separated by a third statement are not adjacent, and
//! the run rule below is what lets all three overlap together.
//!
//! One statement's footprint has three halves:
//!
//! - **writes** — the places a call's declared `writes` row reaches through
//!   its actuals after [EFF-5] substitution, the place every by-value
//!   consumption empties ("a by-value consumption counts as a write of the
//!   argument's place"), the place a `set` names, and the binding a `let`
//!   defines ("a `let`'s defined binding is a write path"). That last clause
//!   is what makes ordinary dataflow a footprint conflict rather than a
//!   condition of its own: where the second statement reads what the first
//!   defines, the first's write path and the second's read path are one
//!   place.
//! - **reads** — the places a call's declared `reads` row reaches through the
//!   same substitution.
//! - **operand reads** — the storage the statement's own argument
//!   expressions touch on the calling thread. "Evaluating a statement's own
//!   argument expressions is part of that statement, so each statement's
//!   write paths must also be disjoint from the places the other statement's
//!   argument expressions read." Both directions are required, because which
//!   statement's operand evaluation an overlap moves is the implementation's
//!   choice of lane.
//!
//! Allocation and release contribute no path [STOR-8], so an allocating call
//! adds nothing here and never denies an adjacency on that ground.
//!
//! A footprint element whose caller place this analysis does not resolve
//! overlaps every place and denies permission, and a statement form whose
//! footprint this analysis does not compute denies for the same reason: a
//! missing element would *widen* permission, which is the one direction the
//! judgment must never fail in.
//!
//! # Runs
//!
//! "Permission composes: any run of adjacent statements that pairwise may
//! overlap may all overlap, and 'pairwise' means every ordered pair in the
//! run." A statement therefore joins the current run only after an exact
//! comparison with every earlier member. The pair identity matters: range
//! separation is proved in the flow state before that pair's first statement,
//! so an origin-free union could incorrectly reuse another pair's branch or
//! later fact. A greedy partition can lose an opportunity and can never
//! change a verdict, because permission is never an obligation.
//!
//! A run's members that are not calls carry no hand-out and leave the
//! parallel lowering's clone set untouched, as
//! `compiler/parallel-lowering/two-worlds` decides: only a handed-out call
//! has a lowering that differs between the two worlds, so a permitted
//! adjacency among ordinary statements is scheduling and alias metadata
//! rather than a new hand-out site.
//!
//! # Exit edges
//!
//! [PAR-1] v0.60 states no condition about exit edges, where v0.59 required
//! that "every normal continuation of s1 reaches s2". A statement whose
//! continuation may leave the block cannot be overlapped with the statement
//! written after it, because that statement may not execute at all and the
//! rule still promises that "bindings and every Whitefoot state place equal
//! the source-order result". This judgment therefore refuses an exit-bearing
//! statement, which is the fail-closed reading of a sentence the rule no
//! longer carries.
//!
//! # Shared handles
//!
//! Releasing or closing a handle of a shared object ends it, and the last
//! handle to end decides which context's close receives the object's state
//! [SHARE-1]. Another context can see that order, and a release contributes
//! no path [STOR-8], so no comparison of paths would keep it. A statement
//! that writes or consumes a place outside the storage it creates whose type
//! is or holds a `Shared` or `SharedRead` handle therefore has no permission
//! [PAR-1]. The condition reads the place's type alone: whether that write
//! ends a handle is not asked.
//!
//! # Proof statements
//!
//! Every source proof statement has already been checked against its
//! control-flow facts before permission metadata is built, and is erased
//! before lowering: it has no runtime evaluation, effect, exit edge, or
//! scheduler-visible event. A failed proof rejects the program instead of
//! creating a runtime fallback. The judgment therefore neither rechecks
//! proofs nor models a proof failure path, and a proof statement carries an
//! empty footprint.
//!
//! # Proofs that rest on an earlier member
//!
//! A member's obligations, and a pair's separation, are proved in the state
//! the flow reaches at that member, which holds every fact the members
//! before it established. Overlapped, a member may run before an earlier one
//! completes, or while it never completes [HOST-1], so neither may rest on a
//! fact a member before it in the run establishes [PAR-1]. The flow records,
//! from the derivations it retains, the latest earlier statement each
//! statement's proofs and each planned separation's proof rest on; this
//! judgment reads only that record, through [`BlockReliance`].
//!
//! # Layers that lie in one another
//!
//! The same holds across layers: where a loop overlaps its iterations, or a
//! run its members, what lies inside may run before an earlier iteration or
//! member completes. So the loops are judged first, then the blocks from the
//! outermost in. A pair inside a permitted loop or a member of a run is not
//! separated by a proof that rests on another iteration of that loop or on an
//! earlier member of that run. The other way round, a permitted loop's
//! certificate may need what a layer inside it establishes: the certificate
//! is judged again without those facts, and the layer inside that it needs
//! keeps its source order ([`layers`]).
//!
//! **Invariant.** This judgment consults typing, declared effect rows,
//! resolved places [REF-1, OWN-7], statement-graph exit edges, and what the
//! range judgment answers for a certificate. It cannot
//! turn an accepted program into a rejected one or move a required check.

use std::collections::{BTreeMap, HashMap};

use super::entailment::Reliance;
use super::loop_permission::{LoopPermission, encloses};
use super::model::{
    BindingId, CheckedArrayRoot, CheckedEffects, CheckedExpression, CheckedFunction,
    CheckedMeasure, CheckedMode, CheckedPlaceStep, CheckedRangeSource, CheckedSegmentSource,
    CheckedSetTarget, CheckedStatePath, CheckedStatement, CheckedType, FunctionId,
    expression_children,
};
use super::places::{
    CaptureId, CapturedRange, CapturedValue, Listing, NamingForm, PlaceMap, PlaceRoot, PlaceStep,
    ResolvedPlace, SeparationOracle, UnprovedSeparations, named_place, places_overlap,
    range_separation_candidate,
};
use crate::NodePath;

mod layers;
#[cfg(test)]
pub(crate) mod own_footprints;

pub(crate) use layers::AskCertificates;
#[cfg(test)]
pub(crate) use layers::JUDGMENTS;
use layers::{Layers, OverlappedRun};

/// The declared effect row of one concrete function, as P reads it. This is
/// the callable boundary only: no body fact enters.
#[derive(Clone, Debug, Default)]
pub(crate) struct PermissionSignature {
    pub(crate) name: String,
    /// [SHARE-3] a signature that may observe or decide an independent cell.
    pub(crate) decision_cell: bool,
    pub(crate) parameter_declarations: Vec<crate::DeclarationId>,
    pub(crate) parameter_modes: Vec<CheckedMode>,
    /// Whether consuming each owned parameter, or writing through each
    /// reference parameter (including view elements), can release storage.
    /// Used only by the lowering boundary, never by the permission verdict.
    pub(crate) parameter_releases: Vec<bool>,
    pub(crate) reads: Vec<CheckedStatePath>,
    pub(crate) writes: Vec<CheckedStatePath>,
}

/// One bounded [PAR-1] range question, interpreted in the flow state before
/// `first` executes and consumed only by this exact ordered statement pair.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PermissionSeparationQuery {
    pub(crate) first: NodePath,
    pub(crate) second: NodePath,
    pub(crate) left: CapturedRange,
    pub(crate) right: CapturedRange,
    /// Those of `left` and `right` that one of the pair's two calls forms as
    /// an actual. Such a range has no image in the state before `first`,
    /// because its formation runs with its call, so the flow evaluates these
    /// endpoints in that state and judges the range exactly as it judges one
    /// bound immediately before `first` [PAR-1, REF-4].
    pub(crate) formations: Vec<PermissionRangeFormation>,
}

/// A range one statement forms as an actual of its own call [REF-4]: the
/// captured pair its footprint's range step carries and the two endpoint
/// atoms that formation evaluates when its call's actuals are evaluated.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PermissionRangeFormation {
    /// The formation node, which a range image names as its source.
    pub(crate) carrier: NodePath,
    pub(crate) captured: CapturedRange,
    pub(crate) start: CheckedExpression,
    pub(crate) end: CheckedExpression,
}

/// The retained optional proof of one pair-scoped range question.
///
/// A false result is a permission denial, never a source rejection. Every
/// successful visit has its own retained root; a query reached more than once
/// is discharged only when every visit proves it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PermissionSeparationProof {
    pub(crate) query: PermissionSeparationQuery,
    pub(crate) discharged: bool,
    pub(crate) derivations: Vec<super::entailment::DerivationId>,
}

/// Which statement of an analyzed adjacency a denial cites.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PairSide {
    First,
    Second,
}

/// One exit edge of a statement that does not reach the statement's ordinary
/// successor.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ExitKind {
    /// A `propagate` right-hand side's `Err` edge to the function-return
    /// sink [ERR-3].
    PropagateError,
    /// A `return`, `give`, or `break` edge, which leaves the enclosing block
    /// or function without reaching the next statement.
    BlockExit,
}

/// One footprint element: a resolved caller place and the source node that
/// cites it.
///
/// There is no second shape. An arena region was v0.59's one footprint
/// element with no place of its own; [STOR-8] gives allocation and release no
/// effect entry and [PAR-1] states that they "contribute no path", so the
/// whole allocation half of the footprint is gone rather than retargeted.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Access {
    pub(crate) place: ResolvedPlace,
    /// The actual or statement node the element is cited at.
    pub(crate) argument: NodePath,
}

/// One half of a statement's [PAR-1] footprint.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum FootprintHalf {
    Write,
    Read,
    OperandRead,
}

impl FootprintHalf {
    const fn name(self) -> &'static str {
        match self {
            Self::Write => "write",
            Self::Read => "read",
            Self::OperandRead => "operand read",
        }
    }
}

/// Which two footprint halves a conflict joins, named from the earlier and
/// the later statement, so a denial states the access it actually found.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ConflictKind {
    pub(crate) earlier: FootprintHalf,
    pub(crate) later: FootprintHalf,
}

impl ConflictKind {
    const fn new(earlier: FootprintHalf, later: FootprintHalf) -> Self {
        Self { earlier, later }
    }

    /// The two footprint halves this conflict joins, earlier first, as the
    /// ledger names them.
    pub(crate) const fn halves(self) -> (&'static str, &'static str) {
        (self.earlier.name(), self.later.name())
    }
}

/// Why P does not hold for one analyzed adjacency.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Denial {
    /// Two accesses of the two footprints overlap under [OWN-7].
    Footprint {
        kind: ConflictKind,
        left: Access,
        right: Access,
        /// The two statements the accesses belong to, earlier first.
        sides: (PairSide, PairSide),
    },
    /// Fail-closed: a footprint element whose caller place this analysis does
    /// not resolve overlaps every place [PAR-1].
    UnresolvedFootprint { side: PairSide, argument: NodePath },
    /// Fail-closed: a statement form whose footprint this analysis does not
    /// compute. Such a statement would otherwise contribute nothing and widen
    /// permission.
    UnclassifiedForm {
        side: PairSide,
        /// The form, as the ledger names it to the writer.
        form: &'static str,
    },
    /// A statement whose continuation may leave the block, so the statement
    /// written after it need not execute at all.
    SkippingExit { side: PairSide, kind: ExitKind },
    /// A statement that contains a waiting call [WAIT-1], which has no
    /// overlap permission with any statement [PAR-1].
    WaitingCall { side: PairSide, call: NodePath },
    /// A call can observe or decide an independently ordered cell [SHARE-3].
    DecisionCell { side: PairSide, call: NodePath },
    /// A statement writes or consumes an outside place whose type holds a
    /// shared handle, so it may end one [PAR-1, SHARE-1].
    SharedHandle { side: PairSide, write: HandleWrite },
    /// A proof the second statement needs rests on a fact the first
    /// establishes, which holds only once the first has completed [PAR-1].
    RestsOnFirst {
        /// The obligation's node, inside the second statement.
        obligation: NodePath,
        /// The node inside the first statement that establishes the fact,
        /// where the flow names one.
        fact: Option<NodePath>,
    },
    /// The ranges the two statements access are separated only by a proof
    /// that uses a fact another iteration of a permitted loop around them
    /// establishes [PAR-1].
    SeparationRestsOnIteration {
        /// The second statement.
        obligation: NodePath,
        /// The node stating the fact, where the flow names one.
        fact: Option<NodePath>,
    },
    /// The ranges are separated only by a proof that uses a fact of a
    /// statement the one around the pair may overlap with [PAR-1].
    SeparationRestsOnMember {
        /// The second statement.
        obligation: NodePath,
        /// The statement whose fact it is, or the node inside it that
        /// establishes the fact, where the flow names one.
        fact: NodePath,
    },
    /// The certificate of a permitted loop around the pair uses, or may use,
    /// what a call before the second statement ensures. Both cannot overlap,
    /// and the loop does [PAR-1].
    SeparatesOuterIterations {
        /// The loop's `apart` clause.
        certificate: NodePath,
        /// Whether a judgment showed that it uses it.
        judged: bool,
    },
}

impl Denial {
    /// The judgment clause this denial cites. The permission ledger prints it
    /// and the judgment tests assert it; acceptance never reads it.
    pub(crate) const fn condition(&self) -> u8 {
        match self {
            Self::Footprint { .. }
            | Self::UnresolvedFootprint { .. }
            | Self::UnclassifiedForm { .. } => 1,
            Self::SkippingExit { .. } => 2,
            Self::WaitingCall { .. } | Self::DecisionCell { .. } | Self::SharedHandle { .. } => 3,
            Self::RestsOnFirst { .. }
            | Self::SeparationRestsOnIteration { .. }
            | Self::SeparationRestsOnMember { .. }
            | Self::SeparatesOuterIterations { .. } => 4,
        }
    }
}

/// The judgment's outcome for one analyzed adjacency.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum PermissionVerdict {
    /// P holds, so the two statements may be overlapped.
    PermittedEligible,
    Denied(Denial),
}

impl PermissionVerdict {
    pub(crate) const fn is_eligible(&self) -> bool {
        matches!(self, Self::PermittedEligible)
    }

    /// The cited clause of a denial, or `None` for a permitted verdict.
    #[allow(dead_code)]
    pub(crate) const fn denied_condition(&self) -> Option<u8> {
        match self {
            Self::Denied(denial) => Some(denial.condition()),
            Self::PermittedEligible => None,
        }
    }
}

/// One analyzed statement.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PermissionSite {
    /// The statement node.
    pub(crate) statement: NodePath,
    /// The binding the statement defines, or `None` where it defines none.
    pub(crate) binding: Option<BindingId>,
    /// The named-function call this statement's right-hand side is, where it
    /// is one. Only a call-rooted member adds a hand-out; an ordinary
    /// statement is a member of the overlap group and carries none
    /// [parallel-lowering/two-worlds].
    pub(crate) call: Option<NodePath>,
    /// The callee's name for a call member, or the statement's form for any
    /// other member. The ledger prints it.
    pub(crate) callee_name: String,
    /// Call-entry and argument-formation storage, resolved by the checker.
    /// This narrows actualization only; PAR-1 never reads it.
    pub(crate) storage_effects: CallStorageEffects,
}

/// Storage lifetime effects beyond the reads and writes PAR-1 separates.
/// `None` is a place whose root is unknown and overlaps every place.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct CallStorageEffects {
    borrowed: Vec<StoragePlace>,
    released: Vec<StoragePlace>,
}

/// A resolved lifetime boundary and the actual that supplied it. A loaded
/// owner slot or argument cleanup covers the owner of the cited selection.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct StoragePlace {
    pub(crate) place: Option<ResolvedPlace>,
    pub(crate) source: NodePath,
    pub(crate) owner: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CallStorageConflict {
    pub(crate) releasing: PairSide,
    pub(crate) released: StoragePlace,
    pub(crate) borrowed: StoragePlace,
}

impl CallStorageEffects {
    /// Whether reference formation here loads an owner slot.
    #[cfg(test)]
    pub(crate) fn has_owner_slot_borrow(&self) -> bool {
        self.borrowed.iter().any(|place| place.owner)
    }

    pub(crate) fn conflict(
        &self,
        oracle: &dyn SeparationOracle,
        other: &Self,
    ) -> Option<CallStorageConflict> {
        for (releasing, released, borrowed) in [
            (PairSide::First, &self.released, &other.borrowed),
            (PairSide::Second, &other.released, &self.borrowed),
        ] {
            for release in released {
                for borrow in borrowed {
                    let overlaps = match (&release.place, &borrow.place) {
                        // A loaded owner slot is not storage of any place
                        // below it: those lie in the block it points to, and a
                        // release frees and writes only its own subtree. Path
                        // length alone is not ancestry (a range step and an
                        // index name one slot at different depths); the full
                        // formation borrow recorded beside every slot still
                        // meets such a release.
                        (Some(release), Some(slot)) if borrow.owner => {
                            release.path.len() <= slot.path.len()
                                && places_overlap(oracle, release, slot)
                        }
                        (Some(release), Some(borrow)) => places_overlap(oracle, release, borrow),
                        _ => true,
                    };
                    if overlaps {
                        return Some(CallStorageConflict {
                            releasing,
                            released: release.clone(),
                            borrowed: borrow.clone(),
                        });
                    }
                }
            }
        }
        None
    }
}

/// The lifetime boundary answered with this ordered pair's PAR-1 oracle,
/// including every intervening statement's writes. Lowering never substitutes
/// another pair's proof. The text is prepared while source spellings exist,
/// and emitted only if this conflict actually ends an overlap group.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CallStoragePair {
    pub(crate) first: NodePath,
    pub(crate) second: NodePath,
    pub(crate) first_name: String,
    pub(crate) second_name: String,
    pub(crate) conflict: Option<CallStorageConflict>,
    pub(crate) ledger: String,
}

/// One ordered pair of adjacent statements and its verdict.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PermissionPair {
    pub(crate) first: PermissionSite,
    pub(crate) second: PermissionSite,
    pub(crate) verdict: PermissionVerdict,
}

/// A maximal run of at least two adjacent statements that may all overlap.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PermissionRun {
    pub(crate) sites: Vec<PermissionSite>,
}

/// Every analyzed pair and run of one concrete function, in source order.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct FunctionPermissions {
    pub(crate) function: String,
    pub(crate) pairs: Vec<PermissionPair>,
    pub(crate) runs: Vec<PermissionRun>,
    pub(crate) storage_pairs: Vec<CallStoragePair>,
    /// The [PAR-2] verdict of every counted loop of this function, in source
    /// order.
    pub(crate) loops: Vec<LoopPermission>,
    /// The verdicts that `pairs` leaves out, by the pair's first statement,
    /// where a test records permissions.
    #[cfg(test)]
    pub(crate) unreported: Vec<(NodePath, PermissionVerdict)>,
}

/// The whole-program permission table, dense by [`FunctionId`].
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct PermissionMetadata {
    pub(crate) functions: Vec<FunctionPermissions>,
}

impl PermissionMetadata {
    /// The table of one concrete function by its dense identity.
    pub(crate) fn of(&self, function: FunctionId) -> Option<&FunctionPermissions> {
        self.functions.get(function.0 as usize)
    }

    /// The table of one concrete function by its source name. Ledger and test
    /// convenience; the dense index is the identity.
    #[allow(dead_code)]
    pub(crate) fn named(&self, name: &str) -> Option<&FunctionPermissions> {
        self.functions
            .iter()
            .find(|entry| entry.function.as_str() == name)
    }
}

/// What the permission asks of the program's types [PAR-1].
pub(crate) trait SharedHandles {
    /// The part of a value that is a `Shared` or `SharedRead` handle, by its
    /// path from the type's name, for the value at `path` below storage of
    /// type `root`; `None` where the value holds none. A type or a step that
    /// is not known is answered for the last type that is, whose value the
    /// place lies in.
    fn handle_at(&self, root: CheckedType, path: &[PlaceStep]) -> Option<String>;
}

/// Answers that no type holds a handle, for a caller that plans questions or
/// reads footprints and takes no verdict.
pub(crate) struct NoHandles;

impl SharedHandles for NoHandles {
    fn handle_at(&self, _root: CheckedType, _path: &[PlaceStep]) -> Option<String> {
        None
    }
}

/// Runs P over every concrete function of one checked program. `ask` judges a
/// function's certificates again with facts withheld; it can only take
/// permission away.
pub(crate) fn analyze_permission(
    functions: &[CheckedFunction],
    signatures: &[PermissionSignature],
    handles: &dyn SharedHandles,
    selected: &[bool],
    ask: AskCertificates<'_>,
) -> PermissionMetadata {
    let program = Program::new(functions, signatures, handles);
    PermissionMetadata {
        functions: functions
            .iter()
            .enumerate()
            .map(|(index, function)| {
                if selected[index] {
                    program.analyze_function(function, ask)
                } else {
                    FunctionPermissions::default()
                }
            })
            .collect(),
    }
}

/// Plans the finite proof-carrying range comparisons before entailment walks
/// the function. The planner uses the same classified footprints as the final
/// permission judgment and preserves every resolved alternative. It merely
/// identifies questions; absence of a later proof remains ordinary overlap.
pub(crate) fn plan_permission_separations(
    function: &CheckedFunction,
    signatures: &[PermissionSignature],
) -> Vec<PermissionSeparationQuery> {
    let program = Program::new(&[], signatures, &NoHandles);
    program.plan_function_separations(function)
}

pub(super) struct Program<'check> {
    pub(super) indexed_summaries: super::loop_permission::IndexedSummaries<'check>,
    functions: &'check [CheckedFunction],
    signatures: &'check [PermissionSignature],
    handles: &'check dyn SharedHandles,
}

/// One call occurrence, reduced to what the [EFF-5] substitution reads.
pub(super) struct CallProjection<'check> {
    pub(super) formal_effects: Option<&'check CheckedEffects>,
    pub(super) call: &'check NodePath,
    pub(super) target: FunctionId,
    pub(super) arguments: &'check [CheckedExpression],
    pub(super) argument_nodes: &'check [NodePath],
}

/// The call one expression is, or `None` for every other expression form.
pub(super) fn call_projection(value: &CheckedExpression) -> Option<CallProjection<'_>> {
    match value {
        CheckedExpression::UserCall {
            function,
            call,
            argument_nodes,
            arguments,
            formal_effects,
            ..
        } => Some(CallProjection {
            formal_effects: formal_effects.as_deref(),
            call,
            target: *function,
            arguments,
            argument_nodes,
        }),
        _ => None,
    }
}

/// A Bool dispatch whose only action can be transported as one guarded call.
/// Permission and lowering share this shape test so argument speculation has
/// exactly the same boundary in both consumers.
pub(crate) struct ConditionalCall<'check> {
    pub(crate) scrutinee: &'check CheckedExpression,
    pub(crate) statement: &'check CheckedStatement,
    pub(crate) site: &'check NodePath,
    pub(crate) tag: u32,
}

pub(crate) fn conditional_call(statement: &CheckedStatement) -> Option<ConditionalCall<'_>> {
    let CheckedStatement::Match {
        scrutinee,
        match_type: super::model::CheckedMatchType::Enum(super::model::CheckedEnumType::Bool),
        arms,
        ..
    } = statement
    else {
        return None;
    };
    if matches!(scrutinee, CheckedExpression::UserCall { .. }) {
        return None;
    }
    let mut found = None;
    for arm in arms {
        if !arm.binders.is_empty() || !arm.covered.is_empty() || !arm.fallthrough_drops.is_empty() {
            return None;
        }
        if arm.body.is_empty() {
            continue;
        }
        let [
            statement @ CheckedStatement::Evaluate {
                value: CheckedExpression::UserCall {
                    call, arguments, ..
                },
                ..
            },
        ] = arm.body.as_slice()
        else {
            return None;
        };
        if found.is_some() || !arguments.iter().all(unconditional_argument) {
            return None;
        }
        found = Some(ConditionalCall {
            scrutinee,
            statement,
            site: call,
            tag: match arm.selection {
                super::model::CheckedMatchSelection::Variant(tag) => tag,
                _ => return None,
            },
        });
    }
    found
}

/// Only total place reads, references to those places, and constants may move
/// outside the arm. Checked own-place reads carry their copy/consume judgment;
/// reference holders do not consume, and non-copy takes of `Box` content or enum
/// payloads have another form.
/// Reject operators and every subscript even when its proof holds in the arm.
fn unconditional_argument(value: &CheckedExpression) -> bool {
    match value {
        CheckedExpression::Constant(_)
        | CheckedExpression::NamedConstant { .. }
        | CheckedExpression::Binding {
            consume_root: false,
            ..
        }
        | CheckedExpression::DerefAddressed { .. } => true,
        CheckedExpression::Project {
            consume_root: false,
            residual_drops,
            ..
        } => residual_drops.is_empty(),
        CheckedExpression::ProjectValue { value, .. }
        | CheckedExpression::BoxDeref { value, .. } => unconditional_argument(value),
        CheckedExpression::ReadStorage { root, .. }
        | CheckedExpression::BorrowAddressed { root, .. } => root.path.iter().all(|step| {
            matches!(
                step,
                super::model::CheckedPlaceStep::Field(_)
                    | super::model::CheckedPlaceStep::Payload { .. }
                    | super::model::CheckedPlaceStep::BoxReferent(_)
                    | super::model::CheckedPlaceStep::Measure(_)
            )
        }),
        _ => false,
    }
}

/// One statement of a block, classified once for every adjacency it takes
/// part in.
///
/// Call-rooted and conditional matches use their call's node as their site.
/// Refused conditional calls use an inner statement only to report the refusal; other
/// statements without a node of their own remain unreported run boundaries.
struct Classified {
    site: Option<PermissionSite>,
    footprint: Result<Footprint, Refusal>,
}

/// Why one statement cannot take part in an overlap as written.
#[derive(Clone)]
enum Refusal {
    /// It carries an exit edge.
    Exit(ExitKind),
    /// Its footprint is not computed for this form.
    Form(&'static str),
    /// It contains this waiting call [WAIT-1].
    Waits(NodePath),
}

impl<'check> Program<'check> {
    pub(super) fn new(
        functions: &'check [CheckedFunction],
        signatures: &'check [PermissionSignature],
        handles: &'check dyn SharedHandles,
    ) -> Self {
        Self {
            functions,
            signatures,
            handles,
            indexed_summaries: super::loop_permission::IndexedSummaries::new(functions),
        }
    }

    fn plan_function_separations(
        &self,
        function: &'check CheckedFunction,
    ) -> Vec<PermissionSeparationQuery> {
        let places = PlaceMap::for_function(function);
        let mut queries = Vec::new();
        let mut blocks = vec![function.body.as_deref().unwrap_or_default()];
        while let Some(block) = blocks.pop() {
            let classified = block
                .iter()
                .map(|statement| self.classify(&places, statement))
                .collect::<Vec<_>>();
            let formations = block.iter().map(call_range_formations).collect::<Vec<_>>();
            for (first_index, first) in classified.iter().enumerate() {
                let (Some(first_site), Ok(first_footprint)) = (&first.site, &first.footprint)
                else {
                    continue;
                };
                if first_footprint.unresolved.is_some() {
                    continue;
                }
                for (second_index, second) in classified.iter().enumerate().skip(first_index + 1) {
                    let (Some(second_site), Ok(second_footprint)) =
                        (&second.site, &second.footprint)
                    else {
                        // A form that carries no complete straight-line
                        // footprint ends every run through it.
                        break;
                    };
                    if second_footprint.unresolved.is_some() {
                        break;
                    }
                    let evaluable = formations_before_first(
                        &places,
                        &classified[first_index..second_index],
                        &formations[first_index],
                        &formations[second_index],
                    );
                    collect_footprint_range_queries(
                        (first_site, first_footprint),
                        (second_site, second_footprint),
                        &evaluable,
                        &mut queries,
                    );
                    // An ignored reference can still borrow released storage
                    // without contributing an effect-row read. Ask its range
                    // questions in the same pair-local flow state as PAR-1.
                    for (released, borrowed) in [
                        (
                            &first_site.storage_effects.released,
                            &second_site.storage_effects.borrowed,
                        ),
                        (
                            &second_site.storage_effects.released,
                            &first_site.storage_effects.borrowed,
                        ),
                    ] {
                        for release in released {
                            for borrow in borrowed {
                                if let (Some(release), Some(borrow)) =
                                    (&release.place, &borrow.place)
                                {
                                    push_range_query(
                                        (first_site, second_site),
                                        (release, borrow),
                                        &evaluable,
                                        &mut queries,
                                    );
                                }
                            }
                        }
                    }
                }
            }
            for statement in block {
                push_nested_blocks(statement, &mut blocks);
            }
        }
        queries.sort_by(|left, right| {
            left.first
                .components()
                .cmp(right.first.components())
                .then(left.second.components().cmp(right.second.components()))
                .then(left.left.cmp(&right.left))
                .then(left.right.cmp(&right.right))
        });
        queries.dedup();
        queries
    }

    fn analyze_function(
        &self,
        function: &'check CheckedFunction,
        ask: AskCertificates<'_>,
    ) -> FunctionPermissions {
        let places = PlaceMap::for_function(function);
        // The loops are settled first: what separates two statements of a
        // body, and which of its layers a certificate holds beside, depend on
        // which loops overlap.
        let mut loops = super::loop_permission::judge_loops(self, &places, function);
        let mut layers = Layers::settle_loops(function, ask, &mut loops);
        let mut permissions = loop {
            let (permissions, runs) = self.analyze_blocks(&places, function, &loops, &layers);
            // A statement that begins a run of its own may take in later ones
            // no run held before, so the runs are asked about until none is
            // new to its certificates.
            if !layers.settle_runs(&runs) {
                break permissions;
            }
        };
        let eligible = permissions
            .pairs
            .iter()
            .filter(|pair| pair.verdict.is_eligible())
            .map(|pair| pair.first.statement.clone())
            .collect::<Vec<_>>();
        super::loop_permission::withdraw_split_advice(&mut loops, &eligible);
        permissions.loops = loops;
        permissions
    }

    /// Judges the pairs and runs of every block, given the loops that overlap
    /// and what their certificates hold beside.
    fn analyze_blocks(
        &self,
        places: &PlaceMap,
        function: &'check CheckedFunction,
        loops: &[LoopPermission],
        layers: &Layers<'_>,
    ) -> (FunctionPermissions, Vec<OverlappedRun>) {
        let mut permissions = FunctionPermissions {
            function: function.name.clone(),
            pairs: Vec::new(),
            runs: Vec::new(),
            storage_pairs: Vec::new(),
            loops: Vec::new(),
            #[cfg(test)]
            unreported: Vec::new(),
        };
        // [PAR-1] the planned pair range separations the analysis proved,
        // each with what its proof rests on.
        let evidence = &function.entailment.permission_evidence;
        let mut proved = function
            .permission_separation_queries
            .iter()
            .zip(&evidence.separations)
            .enumerate()
            .filter(|(_, (_, proved))| **proved)
            .map(|(index, (query, _))| {
                let iterations = evidence.separation_iterations.get(index);
                let barred = iterations.into_iter().flatten().find_map(|(node, rests)| {
                    loops
                        .iter()
                        .any(|judged| judged.verdict.is_permitted() && judged.statement == *node)
                        .then(|| Denial::SeparationRestsOnIteration {
                            obligation: rests.obligation.clone(),
                            fact: rests.fact.clone(),
                        })
                });
                ProvedSeparation {
                    query,
                    rests_on: match evidence.separation_reliance.get(index) {
                        Some(Some(reliance)) => Rests::On(reliance),
                        Some(None) => Rests::Nothing,
                        None => Rests::Unknown,
                    },
                    around: evidence
                        .separation_enclosing
                        .get(index)
                        .map_or(&[][..], Vec::as_slice),
                    barred,
                }
            })
            .collect::<Vec<_>>();
        let mut runs = Vec::new();
        let mut blocks = vec![function.body.as_deref().unwrap_or_default()];
        while let Some(block) = blocks.pop() {
            let before = runs.len();
            self.analyze_block(
                places,
                &function.waiting.calls,
                block,
                &evidence.members,
                &proved,
                layers,
                &mut permissions,
                &mut runs,
            );
            // The blocks inside a member are judged after the run it is in.
            for proof in proved.iter_mut().filter(|proof| proof.barred.is_none()) {
                proof.barred = proof
                    .around
                    .iter()
                    .find(|reliance| {
                        runs[before..].iter().any(|run: &OverlappedRun| {
                            run.members.contains(&reliance.statement)
                                && run
                                    .members
                                    .iter()
                                    .any(|member| encloses(member, &proof.query.first))
                        })
                    })
                    .map(|reliance| Denial::SeparationRestsOnMember {
                        obligation: reliance.obligation.clone(),
                        fact: reliance
                            .fact
                            .clone()
                            .unwrap_or_else(|| reliance.statement.clone()),
                    });
            }
            for statement in block {
                push_nested_blocks(statement, &mut blocks);
            }
        }
        permissions.pairs.sort_by(|left, right| {
            left.first
                .statement
                .components()
                .cmp(right.first.statement.components())
        });
        permissions.runs.sort_by(|left, right| {
            left.sites[0]
                .statement
                .components()
                .cmp(right.sites[0].statement.components())
        });
        (permissions, runs)
    }

    /// Whether a call in `statement` tells what it ensures.
    fn ensures(&self, statement: &CheckedStatement) -> bool {
        super::range_judgment::ensures_something(statement, |callee| {
            self.functions.get(callee.0 as usize)
        })
    }

    /// Judges every adjacent pair of one block and collects its runs.
    ///
    /// Every statement is classified and every footprint projected a single
    /// time per block, because a block of n statements is read n-1 times as
    /// an adjacency and once more by the run walk.
    #[allow(clippy::too_many_arguments)]
    fn analyze_block(
        &self,
        places: &PlaceMap,
        waiting: &[NodePath],
        block: &'check [CheckedStatement],
        members: &BTreeMap<NodePath, Reliance>,
        proved: &[ProvedSeparation<'_>],
        layers: &Layers<'_>,
        permissions: &mut FunctionPermissions,
        overlapped: &mut Vec<OverlappedRun>,
    ) {
        if block.len() < 2 {
            return;
        }
        let classified = block
            .iter()
            .map(|statement| self.classify_waiting(places, waiting, statement))
            .collect::<Vec<_>>();
        let reliance = BlockReliance::of(block, &classified, members);
        let mut paired = Vec::new();
        for (index, window) in classified.windows(2).enumerate() {
            let [first, second] = window else {
                continue;
            };
            #[cfg(test)]
            if super::kernel::permission::recording::active()
                && !matches!((&first.site, &second.site), (Some(one), Some(two)) if one.call.is_some() || two.call.is_some())
            {
                let verdict = self.judge(&reliance, index, first, second, proved, layers);
                permissions.unreported.push((block[index].statement_path().clone(), verdict));
            }
            // The ledger reports adjacencies a writer can act on. A pair of
            // two statements neither of which holds a call has no hand-out to
            // gain and would bury the lines that do, so it is judged for the
            // run walk below and not reported.
            let (Some(first_site), Some(second_site)) = (&first.site, &second.site) else {
                continue;
            };
            if first_site.call.is_none() && second_site.call.is_none() {
                continue;
            }
            let verdict = self.judge(&reliance, index, first, second, proved, layers);
            if verdict.is_eligible() {
                paired.push(index);
            }
            permissions.pairs.push(PermissionPair {
                first: first_site.clone(),
                second: second_site.clone(),
                verdict,
            });
        }
        let starts = self.collect_runs(
            &reliance,
            &classified,
            proved,
            layers,
            permissions,
            overlapped,
        );
        // Lowering also groups a permitted pair that lies across the boundary
        // of two runs, so it is a layer as a run is.
        for index in paired {
            if starts[index] != starts[index + 1] {
                overlapped.push(OverlappedRun {
                    members: block[index..=index + 1]
                        .iter()
                        .map(|member| member.statement_path().clone())
                        .collect(),
                    ensures: self.ensures(&block[index]),
                    pair: true,
                });
            }
        }
        // Group calls need not be adjacent. Retain an answer for each call
        // and every later statement: non-call statements run on the owning
        // thread inside the window and can also form borrowed arguments.
        // Missing optional proofs remain ordinary overlap.
        for (index, first) in classified.iter().enumerate() {
            let Some(first_site) = &first.site else {
                continue;
            };
            if first_site.call.is_none() {
                continue;
            }
            for (later, second) in classified.iter().enumerate().skip(index + 1) {
                let Some(second_site) = &second.site else {
                    continue;
                };
                let before_second = classified[index..later]
                    .iter()
                    .map(|member| member.footprint.as_ref().ok())
                    .collect::<Option<Vec<_>>>();
                // Lowering groups two calls only inside one run, whose
                // separations rest on nothing from the run's start on.
                let start = if starts[later] == starts[index] {
                    starts[index]
                } else {
                    index
                };
                let conflict = if let Some(before_second) = before_second {
                    let oracle = PairSeparationOracle {
                        first: &first_site.statement,
                        second: &second_site.statement,
                        proved,
                        reliance: &reliance,
                        start,
                        before_second,
                        barred: false,
                    };
                    first_site
                        .storage_effects
                        .conflict(&oracle, &second_site.storage_effects)
                } else {
                    first_site
                        .storage_effects
                        .conflict(&UnprovedSeparations, &second_site.storage_effects)
                };
                permissions.storage_pairs.push(CallStoragePair {
                    first: first_site.statement.clone(),
                    second: second_site.statement.clone(),
                    first_name: first_site.callee_name.clone(),
                    second_name: second_site.callee_name.clone(),
                    conflict,
                    ledger: String::new(),
                });
            }
        }
    }

    /// The verdict of the adjacency of the statements at `index` and
    /// `index + 1`.
    fn judge(
        &self,
        reliance: &BlockReliance<'_>,
        index: usize,
        first: &Classified,
        second: &Classified,
        proved: &[ProvedSeparation<'_>],
        layers: &Layers<'_>,
    ) -> PermissionVerdict {
        for (side, classified) in [(PairSide::First, first), (PairSide::Second, second)] {
            match &classified.footprint {
                Err(Refusal::Exit(kind)) => {
                    return PermissionVerdict::Denied(Denial::SkippingExit { side, kind: *kind });
                }
                Err(Refusal::Form(form)) => {
                    return PermissionVerdict::Denied(Denial::UnclassifiedForm { side, form });
                }
                Err(Refusal::Waits(call)) => {
                    return PermissionVerdict::Denied(Denial::WaitingCall {
                        side,
                        call: call.clone(),
                    });
                }
                Ok(footprint) => {
                    if let Some(call) = &footprint.decision_cell {
                        return PermissionVerdict::Denied(Denial::DecisionCell {
                            side,
                            call: call.clone(),
                        });
                    }
                    if let Some(write) = footprint.handles.first() {
                        return PermissionVerdict::Denied(Denial::SharedHandle {
                            side,
                            write: write.clone(),
                        });
                    }
                    if let Some(argument) = &footprint.unresolved {
                        return PermissionVerdict::Denied(Denial::UnresolvedFootprint {
                            side,
                            argument: argument.clone(),
                        });
                    }
                }
            }
        }
        let (left, right) = match (&first.footprint, &second.footprint) {
            (Ok(left), Ok(right)) => (left, right),
            // Every refusal already returned a denial above. This arm keeps
            // the match total without a panic in a judgment that is allowed
            // to deny and never allowed to fail.
            _ => {
                return PermissionVerdict::Denied(Denial::UnclassifiedForm {
                    side: PairSide::First,
                    form: "a statement form this judgment does not compute",
                });
            }
        };
        let (Some(first_site), Some(second_site)) = (&first.site, &second.site) else {
            return PermissionVerdict::Denied(Denial::UnclassifiedForm {
                side: PairSide::First,
                form: "a statement form this judgment does not compute",
            });
        };
        let mut oracle = PairSeparationOracle {
            first: &first_site.statement,
            second: &second_site.statement,
            proved,
            reliance,
            start: index,
            before_second: vec![left],
            barred: false,
        };
        if let Some(denial) = footprint_conflict(&oracle, left, right) {
            // Where a layer around the pair is all that keeps a proved
            // separation from holding, the denial says so.
            oracle.barred = true;
            let barred = footprint_conflict(&oracle, left, right)
                .is_none()
                .then(|| oracle.barred_by())
                .flatten();
            return PermissionVerdict::Denied(barred.unwrap_or(denial));
        }
        match reliance.member(index + 1, index) {
            Some(rests) => PermissionVerdict::Denied(Denial::RestsOnFirst {
                obligation: rests.obligation.clone(),
                fact: rests.fact.clone(),
            }),
            None => match reliance.block.get(index..=index + 1) {
                Some(both @ [earlier, later]) => layers
                    .begins(&both[..1], later.statement_path(), || self.ensures(earlier))
                    .map_or(PermissionVerdict::PermittedEligible, |needed| {
                        PermissionVerdict::Denied(Denial::SeparatesOuterIterations {
                            certificate: needed.certificate,
                            judged: needed.judged,
                        })
                    }),
                _ => PermissionVerdict::PermittedEligible,
            },
        }
    }

    /// Grows maximal runs by checking every source-ordered member pair.
    ///
    /// A statement joins the current run only when its pair-local oracle
    /// separates it from every earlier member. This is the literal [PAR-1]
    /// composition rule and preserves the first-statement proof context that
    /// an origin-free union would erase.
    ///
    /// A statement whose proofs rest on a fact a member of the run
    /// establishes does not join it, and a separation joins a pair only when
    /// its proof rests on no member of the run [PAR-1]. The answer is, for
    /// each statement, the index of the first member of its run.
    ///
    /// Nor does one that a certificate around it needs the facts of an earlier
    /// member for [`Layers::begins`].
    fn collect_runs(
        &self,
        reliance: &BlockReliance<'_>,
        classified: &[Classified],
        proved: &[ProvedSeparation<'_>],
        layers: &Layers<'_>,
        permissions: &mut FunctionPermissions,
        overlapped: &mut Vec<OverlappedRun>,
    ) -> Vec<usize> {
        let mut starts = (0..classified.len()).collect::<Vec<_>>();
        let mut run: Vec<usize> = Vec::new();
        let mut flush = |run: &mut Vec<usize>| {
            let sites = run
                .iter()
                .filter_map(|index| classified[*index].site.clone())
                .collect::<Vec<_>>();
            // Every form that is given a footprint carries a node of its own,
            // so the filter above removes nothing; the length is read after
            // it so that a form which later loses its node cannot shorten a
            // run behind the judgment's back.
            if sites.len() >= 2 && sites.len() == run.len() {
                let statements = &reliance.block[run[0]..=run[run.len() - 1]];
                overlapped.push(OverlappedRun {
                    members: statements
                        .iter()
                        .map(|member| member.statement_path().clone())
                        .collect(),
                    ensures: statements[..statements.len() - 1]
                        .iter()
                        .any(|member| self.ensures(member)),
                    pair: false,
                });
                permissions.runs.push(PermissionRun { sites });
            }
            run.clear();
        };
        for (index, statement) in classified.iter().enumerate() {
            let Ok(footprint) = &statement.footprint else {
                // An exit-bearing or unclassified statement joins no run and
                // ends the one before it: the statements after it are not
                // reached from the same straight-line edge.
                flush(&mut run);
                continue;
            };
            if footprint.unresolved.is_some() || !footprint.handles.is_empty() {
                flush(&mut run);
                continue;
            }
            if run.is_empty() {
                run.push(index);
                continue;
            }
            let start = run[0];
            let earlier = &reliance.block[start..index];
            let node = reliance.block[index].statement_path();
            let begins = layers.begins(earlier, node, || {
                earlier.iter().any(|member| self.ensures(member))
            });
            let conflicts = begins.is_some()
                || layers.keeps_run(earlier, node)
                || reliance.member(index, start).is_some()
                || run.iter().any(|earlier| {
                    let first = &classified[*earlier];
                    let (Some(first_site), Some(second_site), Ok(first_footprint)) =
                        (&first.site, &statement.site, &first.footprint)
                    else {
                        return true;
                    };
                    // A run is contiguous, so the statements between this pair
                    // are the run members between them, each with a footprint.
                    let oracle = PairSeparationOracle {
                        first: &first_site.statement,
                        second: &second_site.statement,
                        proved,
                        reliance,
                        start,
                        before_second: classified[*earlier..index]
                            .iter()
                            .filter_map(|member| member.footprint.as_ref().ok())
                            .collect(),
                        barred: false,
                    };
                    footprint_conflict(&oracle, first_footprint, footprint).is_some()
                });
            if conflicts {
                flush(&mut run);
            } else {
                starts[index] = start;
            }
            run.push(index);
        }
        flush(&mut run);
        starts
    }

    /// [PAR-1] one statement as [`Self::classify`] reduces it, refused
    /// outright when it contains a waiting call [WAIT-1].
    fn classify_waiting(
        &self,
        places: &PlaceMap,
        waiting: &[NodePath],
        statement: &'check CheckedStatement,
    ) -> Classified {
        let mut classified = self.classify(places, statement);
        if let Some(call) = waiting_call(waiting, statement) {
            classified.footprint = Err(Refusal::Waits(call));
        }
        classified
    }

    /// One statement, reduced to what [PAR-1] judges, or the reason it cannot
    /// be.
    ///
    /// The match is exhaustive on purpose: a statement form this analysis did
    /// not classify would contribute an empty footprint and *widen*
    /// permission. Every form is either given a footprint here or refused
    /// here.
    fn classify(&self, places: &PlaceMap, statement: &'check CheckedStatement) -> Classified {
        let conditional = conditional_call(statement);
        let mut storage_effects = CallStorageEffects::default();
        let (node, binding, call, label, footprint) = match statement {
            // A source proof is checked before permission and erased before
            // lowering: no runtime evaluation, effect, exit edge, or
            // scheduler-visible event, so its footprint is empty and it joins
            // a run without changing it.
            CheckedStatement::Proof(proof) => (
                Some(&proof.node_path),
                None,
                None,
                "a proof statement",
                Ok(Footprint::default()),
            ),
            CheckedStatement::Let {
                node_path,
                binding,
                value,
            } => {
                let (footprint, effects) = self.member_effects(places, value, node_path, []);
                storage_effects = effects;
                // "a `let`'s defined binding is a write path" [PAR-1]. This
                // is what makes reading what an earlier statement defines a
                // footprint conflict rather than a rule of its own.
                let footprint = footprint.map(|mut footprint| {
                    footprint.writes.push(Access {
                        place: ResolvedPlace::binding(*binding),
                        argument: node_path.clone(),
                    });
                    footprint
                });
                let projection = call_projection(value);
                let label = projection
                    .as_ref()
                    .map_or("a let statement", |_| "a call statement");
                let call = projection.map(|projection| projection.call.clone());
                (Some(node_path), Some(*binding), call, label, footprint)
            }
            CheckedStatement::Set {
                node_path,
                target,
                value,
                releases_displaced_storage,
                ..
            } => {
                let (footprint, effects) = self.member_effects(places, value, node_path, []);
                storage_effects = effects;
                let footprint = footprint.map(|mut footprint| {
                    let target_start = footprint.writes.len();
                    self.set_target(places, target, node_path, &mut footprint);
                    if *releases_displaced_storage {
                        // Replacing an owner releases its old storage even
                        // when the RHS contains no call. Keep that storage
                        // alive until earlier borrowed calls have joined.
                        storage_effects.released.extend(
                            footprint.writes[target_start..]
                                .iter()
                                .map(|access| StoragePlace {
                                    place: Some(access.place.clone()),
                                    source: node_path.clone(),
                                    owner: false,
                                }),
                        );
                    }
                    footprint
                });
                (Some(node_path), None, None, "a set statement", footprint)
            }
            // Exit-bearing forms.
            CheckedStatement::PropagateLet { node_path, .. } => (
                Some(node_path),
                None,
                None,
                "a propagate statement",
                Err(Refusal::Exit(ExitKind::PropagateError)),
            ),
            CheckedStatement::Return { node_path, .. } => (
                Some(node_path),
                None,
                None,
                "a return statement",
                Err(Refusal::Exit(ExitKind::BlockExit)),
            ),
            CheckedStatement::Give { node_path, .. } => (
                Some(node_path),
                None,
                None,
                "a give statement",
                Err(Refusal::Exit(ExitKind::BlockExit)),
            ),
            CheckedStatement::Break { .. } | CheckedStatement::Continue { .. } => (
                None,
                None,
                None,
                "a loop transfer",
                Err(Refusal::Exit(ExitKind::BlockExit)),
            ),
            // A call-rooted match can be the last actualized member: its
            // call joins before dispatch. PAR-1 still judges the complete
            // statement, so include every arm's footprint, not only the
            // condition's call. An unclassified or exiting arm fails closed.
            CheckedStatement::Match {
                scrutinee: value @ CheckedExpression::UserCall { call, .. },
                arms,
                ..
            } => {
                let (footprint, effects) =
                    self.match_effects(places, value, call, arms.iter().flat_map(|arm| &arm.body));
                storage_effects = effects;
                // What an arm binds is storage this statement creates.
                let footprint = footprint.map(|mut footprint| {
                    if !footprint.handles.is_empty() {
                        let mut own = Vec::new();
                        super::loop_permission::collect_introduced(
                            std::slice::from_ref(statement),
                            &mut own,
                        );
                        footprint.handles.retain(|write| {
                            !matches!(write.place.root, PlaceRoot::Binding(root) if own.contains(&root))
                        });
                    }
                    footprint
                });
                (
                    Some(call),
                    None,
                    Some(call.clone()),
                    "a call-rooted match",
                    footprint,
                )
            }
            CheckedStatement::Match { .. } if conditional.is_some() => {
                let conditional = conditional.as_ref().expect("matched conditional call");
                let (footprint, effects) = self.match_effects(
                    places,
                    conditional.scrutinee,
                    conditional.site,
                    [conditional.statement],
                );
                storage_effects = effects;
                (
                    Some(conditional.site),
                    None,
                    Some(conditional.site.clone()),
                    "a conditional call",
                    footprint,
                )
            }
            CheckedStatement::Match {
                match_type, arms, ..
            } => (
                // Report a refused Bool conditional only when its sole acting
                // arm is one call statement, including a discarded result that
                // needs release. It gets a diagnostic site, not a call member.
                // Multi-statement arms, multiple acting arms and other matches
                // keep their existing unreported boundary.
                matches!(
                    match_type,
                    super::model::CheckedMatchType::Enum(super::model::CheckedEnumType::Bool)
                )
                .then(|| {
                    let mut acting = arms.iter().filter(|arm| !arm.body.is_empty());
                    let arm = acting.next()?;
                    if acting.next().is_some() {
                        return None;
                    }
                    match arm.body.as_slice() {
                        [
                            CheckedStatement::Evaluate {
                                node_path,
                                value: CheckedExpression::UserCall { .. },
                            }
                            | CheckedStatement::DropExpression {
                                node_path,
                                value: CheckedExpression::UserCall { .. },
                                ..
                            },
                        ] => Some(node_path),
                        _ => None,
                    }
                })
                .flatten(),
                None,
                None,
                "a match statement",
                Err(Refusal::Form("a match statement")),
            ),
            CheckedStatement::ValueMatchLet { node_path, .. } => (
                Some(node_path),
                None,
                None,
                "a value match or value if",
                Err(Refusal::Form("a value match or value if")),
            ),
            CheckedStatement::Loop { .. } => {
                (None, None, None, "a loop", Err(Refusal::Form("a loop")))
            }
            // [SHARE-2] an atomic statement counts as a waiting call, which
            // `classify_waiting` refuses by its node; the join plan looks
            // into it instead [WAIT-3].
            CheckedStatement::Atomic { node_path, .. } => (
                Some(node_path),
                None,
                None,
                "an atomic statement",
                Err(Refusal::Form("an atomic statement")),
            ),
            CheckedStatement::CountedRange { node_path, .. } => (
                Some(node_path),
                None,
                None,
                "a for loop",
                Err(Refusal::Form("a for loop")),
            ),
            // [CALL-4] a binder list defines more than one place in one
            // statement, and this judgment describes one definition per
            // statement.
            CheckedStatement::DestructuringLet { node_path, .. } => (
                Some(node_path),
                None,
                None,
                "a statement that binds an ordered result list",
                Err(Refusal::Form(
                    "a statement that binds an ordered result list",
                )),
            ),
            // [GRAM-4] an expression statement is one call whose result is
            // discarded. Its footprint is that call's, formed exactly as a
            // `let` right-hand side's is: the substituted row [EFF-5], its
            // operand reads, and its by-value consumptions. It defines no
            // binding, so it has no binding write path, and the release a
            // discarded affine result runs contributes no path [STOR-8].
            CheckedStatement::Evaluate { node_path, value }
            | CheckedStatement::DropExpression {
                node_path, value, ..
            } => {
                let (footprint, effects) = self.member_effects(places, value, node_path, []);
                storage_effects = effects;
                let projection = call_projection(value);
                let label = projection
                    .as_ref()
                    .map_or("an expression statement", |_| "a call statement");
                let call = projection.map(|projection| projection.call.clone());
                (Some(node_path), None, call, label, footprint)
            }
        };
        let callee_name = statement_value(statement)
            .and_then(call_projection)
            .and_then(|projection| {
                self.signatures
                    .get(projection.target.0 as usize)
                    .map(|signature| signature.name.clone())
            })
            .unwrap_or_else(|| label.to_owned());
        Classified {
            site: node.cloned().map(|statement| PermissionSite {
                statement,
                binding,
                call,
                callee_name,
                storage_effects,
            }),
            footprint,
        }
    }

    /// Dispatch observes a borrowed scrutinee's tag separately from forming
    /// its reference [EFF-2, OWN-13, PAR-1].
    fn match_effects(
        &self,
        places: &PlaceMap,
        value: &CheckedExpression,
        node: &NodePath,
        children: impl IntoIterator<Item = &'check CheckedStatement>,
    ) -> (Result<Footprint, Refusal>, CallStorageEffects) {
        let (footprint, effects) = self.member_effects(places, value, node, children);
        let footprint = footprint.map(|mut footprint| {
            collect_match_dispatch_reads(places, value, node, &mut footprint);
            footprint
        });
        (footprint, effects)
    }

    /// Collect both boundaries from the same value and absorbed statements.
    /// In particular, a match member includes its scrutinee and every acting
    /// arm, even though only its root or guarded call can be handed out.
    fn member_effects(
        &self,
        places: &PlaceMap,
        value: &CheckedExpression,
        node: &NodePath,
        children: impl IntoIterator<Item = &'check CheckedStatement>,
    ) -> (Result<Footprint, Refusal>, CallStorageEffects) {
        let mut footprint = self.value_footprint(places, value, node);
        let mut storage_effects = self.call_storage_effects(places, value, node);
        let mut result = Ok(());
        for statement in children {
            let child = self.classify(places, statement);
            match child.footprint {
                Ok(child) => footprint.absorb(&child),
                Err(refusal) => result = Err(refusal),
            }
            if let Some(site) = child.site {
                storage_effects
                    .borrowed
                    .extend(site.storage_effects.borrowed);
                storage_effects
                    .released
                    .extend(site.storage_effects.released);
            }
        }
        (result.map(|()| footprint), storage_effects)
    }

    /// Resolve the call's lifetime boundary while the checker's reference
    /// inventories are available. Neither these sets nor their conflicts
    /// change source permission or its diagnostics. Their optional range
    /// questions use the same pair-local proof planner as permission.
    fn call_storage_effects(
        &self,
        places: &PlaceMap,
        expression: &CheckedExpression,
        source: &NodePath,
    ) -> CallStorageEffects {
        let mut effects = CallStorageEffects::default();
        let mut pending = vec![(expression, source)];
        while let Some((expression, source)) = pending.pop() {
            if let Some(call) = call_projection(expression) {
                if let Some(signature) = self.signatures.get(call.target.0 as usize) {
                    let writes = call
                        .formal_effects
                        .map_or(&signature.writes, |row| &row.writes);
                    for (index, mode) in signature.parameter_modes.iter().enumerate() {
                        let argument = call.arguments.get(index);
                        let source = call.argument_nodes.get(index).unwrap_or(call.call);
                        if mode.is_reference() {
                            extend_storage_places(&mut effects.borrowed, places, argument, source);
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
                            extend_storage_places(&mut effects.released, places, argument, source);
                        }
                    }
                } else {
                    let unknown = StoragePlace {
                        place: None,
                        source: source.clone(),
                        owner: false,
                    };
                    effects.borrowed.push(unknown.clone());
                    effects.released.push(unknown);
                }
            }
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
                            }),
                    );
                }
                CheckedExpression::BorrowAddressed { .. }
                | CheckedExpression::BorrowRangeIndex { .. }
                | CheckedExpression::BorrowSegment { .. }
                | CheckedExpression::RangeOf { .. } => {
                    extend_storage_places(&mut effects.borrowed, places, Some(expression), source);
                    // Selecting an entry to write may free another, so it
                    // stays apart from every use of the map [SHARE-2].
                    effects
                        .released
                        .extend(entered_maps(expression).into_iter().map(|map| StoragePlace {
                            place: Some(map),
                            source: source.clone(),
                            owner: false,
                        }));
                    if let Some(named) = named_place(expression) {
                        let mut prefix = Vec::new();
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
                                        }),
                                );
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

    /// The footprint of one statement's right-hand side: its own operand
    /// reads, the places its by-value consumptions empty, and, where the
    /// value is a call, that call's substituted row.
    fn value_footprint(
        &self,
        places: &PlaceMap,
        value: &CheckedExpression,
        node: &NodePath,
    ) -> Footprint {
        let mut footprint = Footprint::default();
        if let Some(projection) = call_projection(value) {
            self.call_footprint(places, &projection, &mut footprint);
            return footprint;
        }
        self.consumed(places, value, node, &mut footprint);
        collect_operand_reads(places, value, node, &mut footprint);
        footprint
    }

    /// The places one expression consumes [`collect_consumed_places`], with
    /// each that holds a shared handle.
    pub(super) fn consumed(
        &self,
        places: &PlaceMap,
        expression: &CheckedExpression,
        node: &NodePath,
        footprint: &mut Footprint,
    ) {
        collect_consumed_places(places, expression, node, footprint);
        let mut pending = vec![expression];
        while let Some(expression) = pending.pop() {
            self.consumed_handle(places, expression, node, footprint);
            pending.extend(expression_children(expression));
        }
    }

    /// The place one `set` writes [`set_target_place`], with its shared
    /// handle where it holds one. A reference variable that is rebound stores
    /// a path and no value of its referent's type [REF-1], and a `set` that
    /// declares its binding creates the storage it writes.
    pub(super) fn set_target(
        &self,
        places: &PlaceMap,
        target: &CheckedSetTarget,
        node: &NodePath,
        footprint: &mut Footprint,
    ) {
        let first = footprint.writes.len();
        set_target_place(places, target, node, footprint);
        if matches!(target, CheckedSetTarget::Place(target)
            if target.fields.is_empty() && (target.declares || places.is_reference(target.binding)))
        {
            return;
        }
        for index in first..footprint.writes.len() {
            let place = footprint.writes[index].place.clone();
            self.handle_write(places, place, node, footprint);
        }
    }

    /// The shared handle of the owner `expression` consumes, where it
    /// consumes one. A move out of a field consumes the whole owner and
    /// releases what it leaves [WIN-3], so the owner is asked about and not
    /// the part moved.
    fn consumed_handle(
        &self,
        places: &PlaceMap,
        expression: &CheckedExpression,
        node: &NodePath,
        footprint: &mut Footprint,
    ) {
        if !consumes_root(expression) {
            return;
        }
        let Some(binding) = named_binding(expression) else {
            return;
        };
        for place in places.resolve(PlaceRoot::Binding(binding), &[]) {
            self.handle_write(places, place, node, footprint);
        }
    }

    /// Records a write or consumption of `place` where its type is or holds
    /// a shared handle [PAR-1].
    fn handle_write(
        &self,
        places: &PlaceMap,
        place: ResolvedPlace,
        node: &NodePath,
        footprint: &mut Footprint,
    ) {
        // Nothing writes a named const [CONST-2].
        let PlaceRoot::Binding(root) = place.root else {
            return;
        };
        let part = match places.summary(root).and_then(|summary| summary.ty) {
            Some(ty) => self.handles.handle_at(ty, &place.path),
            None => Some("a value of unknown type".to_owned()),
        };
        if let Some(part) = part {
            footprint.handles.push(HandleWrite {
                place,
                argument: node.clone(),
                part,
            });
        }
    }

    /// The written and read footprints of one call, by [EFF-5] substitution
    /// of the callee's declared row onto the actuals' resolved places.
    pub(super) fn footprint(&self, places: &PlaceMap, call: &CallProjection<'_>) -> Footprint {
        let mut footprint = Footprint::default();
        self.call_footprint(places, call, &mut footprint);
        footprint
    }

    fn call_footprint(
        &self,
        places: &PlaceMap,
        call: &CallProjection<'_>,
        footprint: &mut Footprint,
    ) {
        let Some(signature) = self.signatures.get(call.target.0 as usize) else {
            footprint.unresolved = Some(call.call.clone());
            return;
        };
        if signature.decision_cell {
            // A decision has its own shared-effect point. Its ordinary read
            // footprint on the handle cannot authorize moving that point.
            footprint.unresolved = Some(call.call.clone());
            footprint.decision_cell = Some(call.call.clone());
        }

        // "A by-value consumption counts as a write of the argument's place"
        // [PAR-1]. The affine discipline already forbids two consumers of one
        // place; the footprint states it rather than assuming it.
        for (index, mode) in signature.parameter_modes.iter().enumerate() {
            if !matches!(mode, CheckedMode::Own) {
                continue;
            }
            let Some(argument) = call.arguments.get(index) else {
                footprint.unresolved = Some(call.call.clone());
                return;
            };
            let node = call.argument_nodes.get(index).unwrap_or(call.call);
            if !consumes_root(argument) {
                continue;
            }
            self.consumed_handle(places, argument, node, footprint);
            match argument_places(places, argument) {
                Some(places) => footprint
                    .writes
                    .extend(places.into_iter().map(|place| Access {
                        place,
                        argument: node.clone(),
                    })),
                None => footprint.unresolved = Some(node.clone()),
            }
        }

        let effects = call.formal_effects;
        let reads = effects.map_or(&signature.reads, |effects| &effects.reads);
        let writes = effects.map_or(&signature.writes, |effects| &effects.writes);
        for (written, declared) in [(false, reads), (true, writes)] {
            for path in declared {
                let Some(index) = signature
                    .parameter_declarations
                    .iter()
                    .position(|declaration| *declaration == path.root)
                else {
                    footprint.unresolved = Some(call.call.clone());
                    continue;
                };
                let (Some(argument), Some(node)) =
                    (call.arguments.get(index), call.argument_nodes.get(index))
                else {
                    footprint.unresolved = Some(call.call.clone());
                    continue;
                };
                let Some(roots) = argument_places(places, argument) else {
                    footprint.unresolved = Some(node.clone());
                    continue;
                };
                for mut place in roots {
                    place.path.extend(substituted_steps(path));
                    let access = Access {
                        place,
                        argument: node.clone(),
                    };
                    if written {
                        self.handle_write(places, access.place.clone(), node, footprint);
                        footprint.writes.push(access);
                    } else {
                        footprint.reads.push(access);
                    }
                }
            }
        }

        // The caller-side half: what this statement's own operand evaluation
        // touches before the call.
        for (index, argument) in call.arguments.iter().enumerate() {
            let node = call.argument_nodes.get(index).unwrap_or(call.call);
            collect_operand_reads(places, argument, node, footprint);
        }
    }
}

/// The first waiting call [WAIT-1] a statement contains, at any depth.
///
/// Every call node lies inside the node of the statement holding it, so a
/// statement with a node of its own contains exactly the waiting calls below
/// that node. A match without one holds its scrutinee call and its arms.
fn waiting_call(waiting: &[NodePath], statement: &CheckedStatement) -> Option<NodePath> {
    if waiting.is_empty() {
        return None;
    }
    let below = |node: &NodePath| {
        waiting
            .iter()
            .find(|call| call.components().starts_with(node.components()))
            .cloned()
    };
    match statement {
        CheckedStatement::Let { node_path, .. }
        | CheckedStatement::DestructuringLet { node_path, .. }
        | CheckedStatement::PropagateLet { node_path, .. }
        | CheckedStatement::Set { node_path, .. }
        | CheckedStatement::Evaluate { node_path, .. }
        | CheckedStatement::DropExpression { node_path, .. }
        | CheckedStatement::Return { node_path, .. }
        | CheckedStatement::ValueMatchLet { node_path, .. }
        | CheckedStatement::Give { node_path, .. }
        | CheckedStatement::CountedRange { node_path, .. }
        | CheckedStatement::Atomic { node_path, .. } => below(node_path),
        CheckedStatement::Proof(proof) => below(&proof.node_path),
        CheckedStatement::Match {
            scrutinee, arms, ..
        } => call_projection(scrutinee)
            .and_then(|projection| below(projection.call))
            .or_else(|| {
                arms.iter()
                    .flat_map(|arm| &arm.body)
                    .find_map(|child| waiting_call(waiting, child))
            }),
        CheckedStatement::Loop { body, .. } => {
            body.iter().find_map(|child| waiting_call(waiting, child))
        }
        CheckedStatement::Break { .. } | CheckedStatement::Continue { .. } => None,
    }
}

/// The statement's right-hand side, for the one classification that needs to
/// read the callee's name back out of it.
fn statement_value(statement: &CheckedStatement) -> Option<&CheckedExpression> {
    match statement {
        CheckedStatement::Let { value, .. }
        | CheckedStatement::Evaluate { value, .. }
        | CheckedStatement::DropExpression { value, .. } => Some(value),
        CheckedStatement::Match { scrutinee, .. } => Some(scrutinee),
        _ => None,
    }
}

/// The resolved steps of one declared [EFF-1] path below its substituted root.
///
/// An index or range position of a signature names a value parameter of the
/// same callable, and [EFF-5] replaces it with the value that parameter's own
/// argument supplies. This analysis does not hold the call's argument values,
/// so such a position becomes an unknown captured value, which no admitted
/// family separates [checker-facts]. That is conservative in the direction
/// permission must fail in: an unknown index overlaps every index.
fn substituted_steps(path: &CheckedStatePath) -> Vec<PlaceStep> {
    path.steps
        .iter()
        .map(|step| match step {
            super::model::CheckedEffectStep::Field(field) => PlaceStep::Field(*field),
            super::model::CheckedEffectStep::Deref => PlaceStep::Deref,
            super::model::CheckedEffectStep::Payload { variant, field } => PlaceStep::Payload {
                variant: *variant,
                field: *field,
            },
            super::model::CheckedEffectStep::Index(_) => PlaceStep::Index(CapturedValue::unknown()),
            super::model::CheckedEffectStep::Page(_) => PlaceStep::Page(CapturedValue::unknown()),
            super::model::CheckedEffectStep::Range { .. } => PlaceStep::Range(CapturedRange {
                start: CapturedValue::unknown(),
                end: CapturedValue::unknown(),
                all: false,
            }),
            super::model::CheckedEffectStep::Part(part) => PlaceStep::Part(*part),
            super::model::CheckedEffectStep::Measure(measure) => PlaceStep::Measure(*measure),
        })
        .collect()
}

/// A write or consumption of a place whose type is or holds a shared handle
/// [PAR-1].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct HandleWrite {
    pub(crate) place: ResolvedPlace,
    /// The actual or statement node the write is cited at.
    pub(crate) argument: NodePath,
    /// The part that is the handle, by its path from the type's name.
    pub(crate) part: String,
}

#[derive(Clone, Debug, Default)]
pub(super) struct Footprint {
    pub(super) writes: Vec<Access>,
    pub(super) reads: Vec<Access>,
    /// Storage this statement's own operand expressions read on the calling
    /// thread, before the call. [PAR-1] judges this half in both directions,
    /// because which statement's operand evaluation an overlap moves is the
    /// implementation's choice of lane.
    pub(super) operand_reads: Vec<Access>,
    /// Set where a footprint element's caller place is not resolved. Every
    /// such statement denies [PAR-1].
    pub(super) unresolved: Option<NodePath>,
    /// Independently ordered effects also close consumers that only inspect
    /// unresolved footprints; this witness gives the precise denial reason.
    pub(super) decision_cell: Option<NodePath>,
    /// The writes and consumptions of places that hold a shared handle. Any
    /// of one the statement does not create denies [PAR-1].
    pub(super) handles: Vec<HandleWrite>,
}

impl Footprint {
    /// Adds one statement's halves to a running union [checker-facts].
    fn absorb(&mut self, other: &Self) {
        if let Some(call) = &other.decision_cell {
            self.decision_cell.get_or_insert_with(|| call.clone());
        }
        self.handles.extend(other.handles.iter().cloned());
        self.writes.extend(other.writes.iter().cloned());
        self.reads.extend(other.reads.iter().cloned());
        self.operand_reads
            .extend(other.operand_reads.iter().cloned());
        if let Some(unresolved) = &other.unresolved {
            self.unresolved.get_or_insert_with(|| unresolved.clone());
        }
    }

    /// Every place this footprint reads, in either half.
    fn read_halves(&self) -> impl Iterator<Item = (FootprintHalf, &Access)> {
        self.reads
            .iter()
            .map(|access| (FootprintHalf::Read, access))
            .chain(
                self.operand_reads
                    .iter()
                    .map(|access| (FootprintHalf::OperandRead, access)),
            )
    }
}

fn canonical_range_pair(
    left: CapturedRange,
    right: CapturedRange,
) -> (CapturedRange, CapturedRange) {
    if left <= right {
        (left, right)
    } else {
        (right, left)
    }
}

fn push_range_query(
    (first, second): (&PermissionSite, &PermissionSite),
    (left, right): (&ResolvedPlace, &ResolvedPlace),
    evaluable: &[&PermissionRangeFormation],
    queries: &mut Vec<PermissionSeparationQuery>,
) {
    if !places_overlap(&UnprovedSeparations, left, right) {
        return;
    }
    let Some((left, right)) = range_separation_candidate(left, right) else {
        return;
    };
    let (left, right) = canonical_range_pair(left, right);
    let formations = evaluable
        .iter()
        .filter(|formation| formation.captured == left || formation.captured == right)
        .map(|formation| (*formation).clone())
        .collect();
    queries.push(PermissionSeparationQuery {
        first: first.statement.clone(),
        second: second.statement.clone(),
        left,
        right,
        formations,
    });
}

/// Collects every proof-shaped conflict of one ordered statement pair. A
/// multi-target pair needs every such query: finding one separated access
/// never hides a later overlapping access.
fn collect_footprint_range_queries(
    (first, earlier): (&PermissionSite, &Footprint),
    (second, later): (&PermissionSite, &Footprint),
    evaluable: &[&PermissionRangeFormation],
    queries: &mut Vec<PermissionSeparationQuery>,
) {
    for write in &earlier.writes {
        for access in later
            .writes
            .iter()
            .chain(later.reads.iter())
            .chain(&later.operand_reads)
        {
            push_range_query(
                (first, second),
                (&write.place, &access.place),
                evaluable,
                queries,
            );
        }
    }
    for write in &later.writes {
        for access in earlier.reads.iter().chain(&earlier.operand_reads) {
            push_range_query(
                (first, second),
                (&write.place, &access.place),
                evaluable,
                queries,
            );
        }
    }
}

/// The ranges one statement forms as actuals of the call it evaluates on
/// entry [REF-4]: a `let`, `set` or expression statement's call, or a
/// call-rooted match's scrutinee call. A range formed inside a match arm is
/// formed after that statement's entry and is not one of them.
///
/// The flow's range images are named by the start endpoint's capture, and
/// every range endpoint carries the source occurrence that evaluated it, so
/// every formation is listed; the filter only keeps a capture that names no
/// single formation from ever reaching the flow [OWN-7].
fn call_range_formations(statement: &CheckedStatement) -> Vec<PermissionRangeFormation> {
    let value = match statement {
        CheckedStatement::Let { value, .. }
        | CheckedStatement::Set { value, .. }
        | CheckedStatement::Evaluate { value, .. }
        | CheckedStatement::DropExpression { value, .. }
        | CheckedStatement::Match {
            scrutinee: value, ..
        } => value,
        _ => return Vec::new(),
    };
    let Some(call) = call_projection(value) else {
        return Vec::new();
    };
    call.arguments
        .iter()
        .filter_map(|argument| match argument {
            CheckedExpression::RangeOf {
                carrier,
                start,
                end,
                captured,
                ..
            } if matches!(captured.start.capture, CaptureId::Source(_)) => {
                Some(PermissionRangeFormation {
                    carrier: carrier.clone(),
                    captured: *captured,
                    start: start.as_ref().clone(),
                    end: end.as_ref().clone(),
                })
            }
            _ => None,
        })
        .collect()
}

/// The pair's call formations whose endpoints hold, in the state before the
/// first statement, the values their formation reads [PAR-1].
///
/// "The paths of both statements are interpreted in the state before the
/// first statement." The first statement forms its ranges from that state.
/// The second forms its ranges only after `before_second` — the first
/// statement and every statement up to the second — has run, so its endpoint
/// values are the values of that earlier state only when none of those
/// statements writes what the endpoint expressions read. An endpoint that the
/// first statement defines, or any earlier write reaches, therefore has no
/// value there, and its formation is not evaluated before the first.
fn formations_before_first<'formation>(
    places: &PlaceMap,
    before_second: &[Classified],
    first: &'formation [PermissionRangeFormation],
    second: &'formation [PermissionRangeFormation],
) -> Vec<&'formation PermissionRangeFormation> {
    let unwritten = |formation: &PermissionRangeFormation| {
        let mut endpoints = Footprint::default();
        for endpoint in [&formation.start, &formation.end] {
            collect_operand_reads(places, endpoint, &formation.carrier, &mut endpoints);
        }
        endpoints.unresolved.is_none()
            && before_second
                .iter()
                .map(|statement| statement.footprint.as_ref().ok())
                .all(|footprint| {
                    footprint.is_some_and(|footprint| {
                        footprint.unresolved.is_none()
                            && footprint.writes.iter().all(|write| {
                                endpoints.operand_reads.iter().all(|read| {
                                    !places_overlap(&UnprovedSeparations, &write.place, &read.place)
                                })
                            })
                    })
                })
    };
    first
        .iter()
        .chain(second.iter().filter(|formation| unwritten(formation)))
        .collect()
}

/// What one proved separation's proof rests on before the pair's first
/// statement [PAR-1].
#[derive(Clone, Copy)]
enum Rests<'proof> {
    Nothing,
    On(&'proof Reliance),
    /// The evidence records nothing for this query: it may rest on any
    /// statement before the pair.
    Unknown,
}

/// One planned pair range separation the flow proved [PAR-1].
struct ProvedSeparation<'proof> {
    query: &'proof PermissionSeparationQuery,
    rests_on: Rests<'proof>,
    /// What it rests on in the blocks around the pair's: the latest statement
    /// before the one the pair lies in, for each.
    around: &'proof [Reliance],
    /// Why the pair may not use it: a layer around the pair that overlaps
    /// may run it before what it rests on holds [PAR-1].
    barred: Option<Denial>,
}

/// [PAR-1] where, in one block, the statements' proofs and the proved
/// separations rest: each statement's index by its node and by the site the
/// planned queries name it by.
struct BlockReliance<'block> {
    block: &'block [CheckedStatement],
    members: &'block BTreeMap<NodePath, Reliance>,
    statements: HashMap<&'block NodePath, usize>,
    sites: HashMap<&'block NodePath, usize>,
}

impl<'block> BlockReliance<'block> {
    fn of(
        block: &'block [CheckedStatement],
        classified: &'block [Classified],
        members: &'block BTreeMap<NodePath, Reliance>,
    ) -> Self {
        Self {
            block,
            members,
            statements: block
                .iter()
                .enumerate()
                .map(|(index, statement)| (statement.statement_path(), index))
                .collect(),
            sites: classified
                .iter()
                .enumerate()
                .filter_map(|(index, member)| Some((&member.site.as_ref()?.statement, index)))
                .collect(),
        }
    }

    /// What the proofs of the statement at `member` use that a statement at
    /// or after `start` establishes, so that it may not join a run that
    /// begins at `start`. The one function every pair and run asks.
    fn member(&self, member: usize, start: usize) -> Option<&'block Reliance> {
        let reliance = self.members.get(self.block.get(member)?.statement_path())?;
        let latest = member.checked_sub(1)?;
        let earlier = self
            .statements
            .get(&reliance.statement)
            .map_or(latest, |earlier| (*earlier).min(latest));
        (earlier >= start).then_some(reliance)
    }

    /// Whether `proof` may separate a pair inside a run that begins at
    /// `start`: its proof rests on no statement of the run.
    fn usable(&self, proof: &ProvedSeparation<'_>, start: usize) -> bool {
        let latest = || {
            self.sites
                .get(&proof.query.first)
                .and_then(|first| first.checked_sub(1))
        };
        let earlier = match proof.rests_on {
            Rests::Nothing => return true,
            Rests::On(reliance) => match self.statements.get(&reliance.statement) {
                Some(earlier) => Some(*earlier),
                None => latest(),
            },
            Rests::Unknown => latest(),
        };
        earlier.is_none_or(|earlier| earlier < start)
    }
}

struct PairSeparationOracle<'proof> {
    first: &'proof NodePath,
    second: &'proof NodePath,
    /// The pair range separations the flow proved [PAR-1].
    proved: &'proof [ProvedSeparation<'proof>],
    reliance: &'proof BlockReliance<'proof>,
    /// The index of the first member of the run the pair is judged in: a
    /// separation whose proof rests on a statement from there on does not
    /// separate the pair [PAR-1].
    start: usize,
    /// The footprints of the first statement and of every statement between
    /// the two: what runs from the state both paths are interpreted in up to
    /// the second statement's own entry [PAR-1].
    before_second: Vec<&'proof Footprint>,
    /// Whether a barred separation counts, to tell what barring it costs.
    barred: bool,
}

impl PairSeparationOracle<'_> {
    /// Why the first barred separation of the pair may not be used.
    fn barred_by(&self) -> Option<Denial> {
        self.proved
            .iter()
            .filter(|proof| proof.query.first == *self.first && proof.query.second == *self.second)
            .find_map(|proof| proof.barred.clone())
    }
}

impl SeparationOracle for PairSeparationOracle<'_> {
    /// "The paths of both statements are interpreted in the state before the
    /// first statement; the first statement's `ensures` maps the second's
    /// indices into that state, so an index that is live only after an append
    /// is not distinct from the append slot" [PAR-1, WIN-2]. This judgment
    /// performs no such mapping, so a window whose `r.len` any statement
    /// before the second writes has no length the two paths share.
    fn window_length_is_shared(&self, window: &ResolvedPlace) -> bool {
        let mut path = window.path.clone();
        path.push(PlaceStep::Measure(CheckedMeasure::Length));
        let length = ResolvedPlace {
            atomic_aliases: window.atomic_aliases.clone(),
            root: window.root,
            path,
        };
        !self
            .before_second
            .iter()
            .flat_map(|footprint| &footprint.writes)
            .any(|write| places_overlap(&UnprovedSeparations, &write.place, &length))
    }

    fn indices_distinct(&self, _left: CapturedValue, _right: CapturedValue) -> bool {
        false
    }

    fn ranges_disjoint(&self, left: CapturedRange, right: CapturedRange) -> bool {
        let (left, right) = canonical_range_pair(left, right);
        self.proved.iter().any(|proof| {
            let query = proof.query;
            query.first == *self.first
                && query.second == *self.second
                && query.left == left
                && query.right == right
                && (self.barred || proof.barred.is_none())
                && self.reliance.usable(proof, self.start)
        })
    }

    /// A subscript either statement forms is live in the state before the
    /// first [WIN-2]: the first's discharged [OP-4] there, and the second's
    /// discharged it against the same `r.len` wherever the guard above lets
    /// this question be asked. An index an effect row supplies is substituted
    /// as an unknown value here [EFF-5], as is an offset no captured value
    /// names, and no bound is read for either, so an unknown index is not
    /// live.
    fn index_is_live(&self, _window: &ResolvedPlace, index: CapturedValue) -> bool {
        index != CapturedValue::unknown()
    }

    /// No [PAR-1] query asks this family, so the pair overlaps, which
    /// selects the sequential lowering and is always sound.
    fn index_outside_range(&self, _index: CapturedValue, _range: CapturedRange) -> bool {
        false
    }

    /// A range either statement forms lies within the length of the state
    /// before the first, as a subscript either forms is live there [WIN-2]:
    /// its [REF-4] bound `hi <= r.len` was discharged against that length. An
    /// endpoint an effect row supplies is an unknown value here [EFF-5].
    fn range_within_length(&self, _window: &ResolvedPlace, range: CapturedRange) -> bool {
        range.start != CapturedValue::unknown() && range.end != CapturedValue::unknown()
    }
}

/// [PAR-1]'s disjointness clause over one ordered pair of footprints.
///
/// The earlier statement's writes are judged against every half of the later
/// one, and the later one's writes against every half of the earlier one.
/// Read/read overlap is admitted. The relation is [OWN-7]'s, asked of the
/// resolved paths through this exact statement pair's retained-proof oracle.
fn footprint_conflict(
    oracle: &dyn SeparationOracle,
    earlier: &Footprint,
    later: &Footprint,
) -> Option<Denial> {
    for write in &earlier.writes {
        for (half, access) in later
            .writes
            .iter()
            .map(|access| (FootprintHalf::Write, access))
            .chain(later.read_halves())
        {
            if places_overlap(oracle, &write.place, &access.place) {
                return Some(Denial::Footprint {
                    kind: ConflictKind::new(FootprintHalf::Write, half),
                    left: write.clone(),
                    right: access.clone(),
                    sides: (PairSide::First, PairSide::Second),
                });
            }
        }
    }
    for write in &later.writes {
        for (half, access) in earlier.read_halves() {
            if places_overlap(oracle, &write.place, &access.place) {
                return Some(Denial::Footprint {
                    kind: ConflictKind::new(half, FootprintHalf::Write),
                    left: access.clone(),
                    right: write.clone(),
                    sides: (PairSide::First, PairSide::Second),
                });
            }
        }
    }
    None
}

/// Records the storage a `set` names, and the operands its subscripts read.
pub(super) fn set_target_place(
    places: &PlaceMap,
    target: &CheckedSetTarget,
    node: &NodePath,
    footprint: &mut Footprint,
) {
    // A `set` whose whole target is a reference variable rebinds it and so
    // writes that variable [REF-1]; every other target through one reads it
    // to find the place it writes [PAR-1].
    let (holder, rebinding) = match target {
        CheckedSetTarget::Place(target) => (Some(target.binding), target.fields.is_empty()),
        CheckedSetTarget::RangeIndex(target) => (Some(target.root.binding), false),
        CheckedSetTarget::Storage(target) => (target.binding(), false),
    };
    if let Some(binding) = holder {
        if rebinding && let Some(place) = places.reference_holder(binding) {
            footprint.writes.push(Access {
                place,
                argument: node.clone(),
            });
        } else {
            push_reference_reads(places, binding, node, footprint);
        }
    }
    let resolved = match target {
        CheckedSetTarget::Place(target) => places.resolve(
            PlaceRoot::Binding(target.binding),
            &field_steps(&target.fields),
        ),
        // [REF-4] a range reference names one path, so the element a
        // subscript through it writes is that path extended by the index.
        CheckedSetTarget::RangeIndex(target) => {
            if let Some(formation) = target.root.formation.as_deref() {
                collect_operand_reads(places, formation, node, footprint);
            }
            collect_operand_reads(places, &target.offset, node, footprint);
            for step in &target.path {
                if let CheckedPlaceStep::Subscript(index) = step {
                    collect_operand_reads(places, &index.offset, node, footprint);
                }
            }
            places.resolve(
                PlaceRoot::Binding(target.root.binding),
                &target.place_path(),
            )
        }
        CheckedSetTarget::Storage(target) => {
            for offset in target.offsets() {
                collect_operand_reads(places, offset, node, footprint);
            }
            places.resolve(target.root, &container_steps(target))
        }
    };
    for offset in target_offsets(target) {
        collect_key_reads(places, offset, node, footprint);
    }
    if resolved.is_empty() {
        footprint.unresolved.get_or_insert(node.clone());
    }
    footprint
        .writes
        .extend(resolved.into_iter().map(|place| Access {
            place,
            argument: node.clone(),
        }));
}

pub(super) fn field_steps(fields: &[u32]) -> Vec<PlaceStep> {
    fields.iter().copied().map(PlaceStep::Field).collect()
}

/// A field-only projection of a binding reads the selected path, not the
/// aggregate used to spell it. Return the leaf as well so PAR-2 retains the
/// dereference carrier that RANGE-5 uses for a reference to an element.
/// These leaves have no evaluated children; every other base keeps its
/// ordinary walk, including element reads and their subscript operands.
pub(super) fn binding_read_projection(
    expression: &CheckedExpression,
) -> (&CheckedExpression, Vec<PlaceStep>) {
    let mut base = expression;
    let mut path = Vec::new();
    while let CheckedExpression::ProjectValue { value, field, .. } = base {
        path.push(PlaceStep::Field(*field));
        base = value;
    }
    if matches!(
        base,
        CheckedExpression::Binding { .. } | CheckedExpression::DerefAddressed { .. }
    ) {
        path.reverse();
        (base, path)
    } else {
        (expression, Vec::new())
    }
}

/// The resolved steps of one checked storage path.
pub(super) fn container_steps(root: &super::model::CheckedContainerRoot) -> Vec<PlaceStep> {
    root.path.iter().map(CheckedPlaceStep::place_step).collect()
}

/// Every caller place one expression transfers away by consuming an `own`
/// value, recorded as a write of the storage it empties [PAR-1].
pub(super) fn collect_consumed_places(
    places: &PlaceMap,
    expression: &CheckedExpression,
    node: &NodePath,
    footprint: &mut Footprint,
) {
    if consumes_root(expression)
        && let Some(resolved) = argument_places(places, expression)
    {
        footprint
            .writes
            .extend(resolved.into_iter().map(|place| Access {
                place,
                argument: node.clone(),
            }));
    }
    for child in expression_children(expression) {
        collect_consumed_places(places, child, node, footprint);
    }
}

/// Whether this expression consumes the place it names [OWN-1].
fn consumes_root(expression: &CheckedExpression) -> bool {
    matches!(
        expression,
        CheckedExpression::Binding {
            consume_root: true,
            ..
        } | CheckedExpression::Project {
            consume_root: true,
            ..
        } | CheckedExpression::BoxTake { .. }
    )
}

/// Every block nested inside one statement, for the whole-body walk.
fn push_nested_blocks<'check>(
    statement: &'check CheckedStatement,
    blocks: &mut Vec<&'check [CheckedStatement]>,
) {
    match statement {
        CheckedStatement::Match { arms, .. } | CheckedStatement::ValueMatchLet { arms, .. } => {
            for arm in arms {
                blocks.push(arm.body.as_slice());
            }
        }
        CheckedStatement::Loop { body, .. }
        | CheckedStatement::CountedRange { body, .. }
        | CheckedStatement::Atomic { body, .. } => blocks.push(body.as_slice()),
        CheckedStatement::Let { .. }
        | CheckedStatement::DestructuringLet { .. }
        | CheckedStatement::PropagateLet { .. }
        | CheckedStatement::Set { .. }
        | CheckedStatement::Proof(_)
        | CheckedStatement::DropExpression { .. }
        | CheckedStatement::Evaluate { .. }
        | CheckedStatement::Return { .. }
        | CheckedStatement::Give { .. }
        | CheckedStatement::Break { .. }
        | CheckedStatement::Continue { .. } => {}
    }
}

/// Every binding one expression tree mentions, for the counted judgment's
/// accumulator count.
///
/// A range formation's source is left out: neither consumer asks about a
/// binding a range is formed over.
pub(super) fn visit_read_bindings(
    expression: &CheckedExpression,
    note: &mut impl FnMut(BindingId),
) {
    if !matches!(expression, CheckedExpression::RangeOf { .. })
        && let Some(binding) = named_binding(expression)
    {
        note(binding);
    }
    for child in expression_children(expression) {
        visit_read_bindings(child, note);
    }
}

/// The binding one expression's own place is written at, leaving its child
/// expressions to the caller.
///
/// The match is exhaustive so that a new expression form decides whether it
/// names a binding.
pub(super) fn named_binding(expression: &CheckedExpression) -> Option<BindingId> {
    match expression {
        CheckedExpression::Binding { binding, .. }
        | CheckedExpression::Project { binding, .. }
        | CheckedExpression::BoxTake { binding, .. }
        | CheckedExpression::DerefAddressed { binding, .. } => Some(*binding),
        CheckedExpression::BorrowAddressed { root, .. }
        | CheckedExpression::ContainerMeasure { root, .. }
        | CheckedExpression::ReadStorage { root, .. } => root.binding(),
        CheckedExpression::BufferMeasure { root, .. }
        | CheckedExpression::BufferIndex { root, .. } => Some(root.binding),
        CheckedExpression::RangeMeasure { root, .. } => Some(root.binding),
        CheckedExpression::RangeElementMeasure { place, .. }
        | CheckedExpression::RangeIndex { place, .. }
        | CheckedExpression::BorrowRangeIndex { place, .. } => Some(place.root.binding),
        CheckedExpression::BorrowSegment { root, .. } => root.binding(),
        CheckedExpression::RangeOf { source, .. } => source.binding(),
        CheckedExpression::ArrayMeasure { root, .. }
        | CheckedExpression::ArrayIndex { root, .. } => match root {
            CheckedArrayRoot::Binding { binding, .. } => Some(*binding),
            CheckedArrayRoot::Constant(_) => None,
        },
        CheckedExpression::Constant(_)
        | CheckedExpression::NamedConstant { .. }
        | CheckedExpression::UserCall { .. }
        | CheckedExpression::IntegerOperation { .. }
        | CheckedExpression::FloatOperation { .. }
        | CheckedExpression::NumericConversion { .. }
        | CheckedExpression::Reinterpret { .. }
        | CheckedExpression::BooleanOperation { .. }
        | CheckedExpression::ValueEquality { .. }
        | CheckedExpression::BoxDeref { .. }
        | CheckedExpression::ConstructStruct { .. }
        | CheckedExpression::ConstructEnum { .. }
        | CheckedExpression::ProjectValue { .. } => None,
    }
}

/// [PAR-1] a `let`'s defined binding is a write path, and a statement that
/// uses a local reference variable reads that binding, which holds what the
/// reference's formation captured; the path the reference names is read or
/// written separately, as the use requires [REF-1]. It also reads each key
/// set the reference depends on, by which its entries are found [SHARE-2].
fn push_reference_reads(
    places: &PlaceMap,
    binding: BindingId,
    node: &NodePath,
    footprint: &mut Footprint,
) {
    if let Some(place) = places.reference_holder(binding) {
        footprint.operand_reads.push(Access {
            place,
            argument: node.clone(),
        });
    }
    footprint
        .operand_reads
        .extend(places.reference_key_sets(binding).iter().map(|place| Access {
            place: place.clone(),
            argument: node.clone(),
        }));
}

/// Every caller place one operand expression reads on the calling thread,
/// with an unresolved read failing closed.
///
/// This is the storage the *caller* touches while building an actual: a value
/// read out of a binding, a field, a `^` [TYPE-7], a subscript. Forming a
/// reference names a path and reads no content beyond its own index and
/// endpoint atoms [REF-1], except for the length that selecting a Paged page
/// or forming a reference to a segment or to `all` reads [REF-4]. Other
/// formation contributes nothing here — the
/// callee's declared row already covers whatever it reaches through that
/// reference. Naming a local reference variable, to pass it, read through
/// it or form a range from it, reads that variable's own binding as well,
/// which the `let` that formed it or a `set` that rebinds it writes, and the
/// key sets the reference depends on [PAR-1, SHARE-2].
///
/// The match is exhaustive on purpose. A future expression form that reads
/// caller storage must be classified here rather than silently contributing
/// nothing, because a missing operand read widens permission.
pub(super) fn collect_operand_reads(
    places: &PlaceMap,
    expression: &CheckedExpression,
    node: &NodePath,
    footprint: &mut Footprint,
) {
    let (expression, projection) = binding_read_projection(expression);
    let read = |footprint: &mut Footprint, resolved: Vec<ResolvedPlace>| {
        if resolved.is_empty() {
            footprint.unresolved.get_or_insert(node.clone());
            return;
        }
        footprint
            .operand_reads
            .extend(resolved.into_iter().map(|place| Access {
                place,
                argument: node.clone(),
            }));
    };
    if let Some(binding) = named_binding(expression) {
        push_reference_reads(places, binding, node, footprint);
    }
    match expression {
        // Reads no caller storage of its own.
        CheckedExpression::Constant(_)
        | CheckedExpression::NamedConstant { .. }
        | CheckedExpression::IntegerOperation { .. }
        | CheckedExpression::FloatOperation { .. }
        | CheckedExpression::NumericConversion { .. }
        | CheckedExpression::Reinterpret { .. }
        | CheckedExpression::BooleanOperation { .. }
        | CheckedExpression::ValueEquality { .. }
        | CheckedExpression::ConstructStruct { .. }
        | CheckedExpression::ConstructEnum { .. }
        | CheckedExpression::ProjectValue { .. } => {}
        // Naming a path reads no content: a reference formation evaluates its
        // index and endpoint atoms, which are this expression's own children
        // and are walked below [REF-1, REF-4].
        CheckedExpression::BorrowAddressed { .. } => {}
        CheckedExpression::BorrowSegment {
            root,
            segment,
            forms_reference,
            ..
        } => {
            if let Some(length) = segment.length_read(*forms_reference) {
                let (root, mut path) = root.place();
                path.extend(length);
                read(footprint, places.resolve(root, &path));
            }
        }
        CheckedExpression::Binding { binding, .. } => {
            read(
                footprint,
                places.resolve(PlaceRoot::Binding(*binding), &projection),
            );
        }
        CheckedExpression::Project {
            binding, fields, ..
        } => read(
            footprint,
            places.resolve(PlaceRoot::Binding(*binding), &field_steps(fields)),
        ),
        // `p^` is the path `p` names [TYPE-7, REF-1], which is what
        // resolving its root through the reference summary produces.
        CheckedExpression::DerefAddressed { binding, .. } => {
            read(
                footprint,
                places.resolve(PlaceRoot::Binding(*binding), &projection),
            );
        }
        CheckedExpression::ContainerMeasure { root, .. }
        | CheckedExpression::ReadStorage { root, .. } => {
            read(footprint, places.resolve(root.root, &container_steps(root)));
        }
        // [REF-4, MSR-2] a measure or element read through a range reference
        // reads the path the reference names; the subscript's own offset is
        // this expression's child and is walked below.
        CheckedExpression::RangeMeasure { root, .. } => {
            read(
                footprint,
                places.resolve(PlaceRoot::Binding(root.binding), &root.place_path()),
            );
        }
        CheckedExpression::RangeElementMeasure { place, .. }
        | CheckedExpression::RangeIndex { place, .. } => {
            read(
                footprint,
                places.resolve(PlaceRoot::Binding(place.root.binding), &place.place_path()),
            );
        }
        // Forming a range names a path and reads no content [REF-1, REF-4].
        CheckedExpression::RangeOf { .. } | CheckedExpression::BorrowRangeIndex { .. } => {}
        CheckedExpression::ArrayMeasure { root, .. }
        | CheckedExpression::ArrayIndex { root, .. } => match root {
            CheckedArrayRoot::Binding { binding, fields } => read(
                footprint,
                places.resolve(PlaceRoot::Binding(*binding), &field_steps(fields)),
            ),
            CheckedArrayRoot::Constant(id) => read(
                footprint,
                vec![ResolvedPlace {
                    atomic_aliases: Vec::new(),
                    root: PlaceRoot::Constant(*id),
                    path: Vec::new(),
                }],
            ),
        },
        // [GRAM-9] forbids a call in argument position; if one ever reaches
        // here its whole footprint is unaccounted for.
        CheckedExpression::UserCall { .. } => {
            footprint.unresolved = Some(node.clone());
        }
        CheckedExpression::BufferMeasure { .. }
        | CheckedExpression::BufferIndex { .. }
        | CheckedExpression::BoxDeref { .. } => {
            footprint.unresolved = Some(node.clone());
        }
        // [TYPE-9, WIN-3, PAR-1] an owned take of a `Box`'s content or an
        // enum's payload has a checked path of fields, enum payloads and
        // `Box` contents, with no subscript, and consumes its complete root.
        // That root write is recorded by `collect_consumed_places`; counting
        // the selected load separately would only turn a complete footprint
        // unresolved.
        CheckedExpression::BoxTake { .. } => {}
    }
    for child in expression_children(expression) {
        collect_operand_reads(places, child, node, footprint);
    }
    for offset in place_offsets(expression) {
        collect_key_reads(places, offset, node, footprint);
    }
}

/// The subscripts of the path `expression` forms or reads: every one a shared
/// map's key can stand at. The match is exhaustive, because a form left out
/// would leave a key's read out and widen permission.
pub(super) fn place_offsets(expression: &CheckedExpression) -> Vec<&CheckedExpression> {
    match expression {
        CheckedExpression::BorrowAddressed { root, .. }
        | CheckedExpression::ContainerMeasure { root, .. }
        | CheckedExpression::ReadStorage { root, .. }
        | CheckedExpression::BorrowSegment {
            root: CheckedSegmentSource::Storage(root),
            ..
        }
        | CheckedExpression::RangeOf {
            source: CheckedRangeSource::Storage(root),
            ..
        } => path_offsets(&root.path),
        CheckedExpression::BorrowSegment {
            root: CheckedSegmentSource::Element(place),
            ..
        }
        | CheckedExpression::RangeOf {
            source: CheckedRangeSource::Element(place),
            ..
        } => path_offsets(&place.path),
        CheckedExpression::RangeElementMeasure { place, .. }
        | CheckedExpression::RangeIndex { place, .. }
        | CheckedExpression::BorrowRangeIndex { place, .. } => path_offsets(&place.path),
        // A range's own path is formed where the range is, and these select
        // an element of an array or a run by an integer.
        CheckedExpression::RangeOf {
            source: CheckedRangeSource::Range(_),
            ..
        }
        | CheckedExpression::RangeMeasure { .. }
        | CheckedExpression::ArrayIndex { .. }
        | CheckedExpression::BufferIndex { .. } => Vec::new(),
        // These write no subscript of their own.
        CheckedExpression::Constant(_)
        | CheckedExpression::NamedConstant { .. }
        | CheckedExpression::Binding { .. }
        | CheckedExpression::DerefAddressed { .. }
        | CheckedExpression::Project { .. }
        | CheckedExpression::ProjectValue { .. }
        | CheckedExpression::ArrayMeasure { .. }
        | CheckedExpression::BufferMeasure { .. }
        | CheckedExpression::BoxDeref { .. }
        | CheckedExpression::BoxTake { .. }
        | CheckedExpression::UserCall { .. }
        | CheckedExpression::IntegerOperation { .. }
        | CheckedExpression::FloatOperation { .. }
        | CheckedExpression::NumericConversion { .. }
        | CheckedExpression::Reinterpret { .. }
        | CheckedExpression::BooleanOperation { .. }
        | CheckedExpression::ValueEquality { .. }
        | CheckedExpression::ConstructStruct { .. }
        | CheckedExpression::ConstructEnum { .. } => Vec::new(),
    }
}

/// The subscripts of the place `target` writes, as [`place_offsets`] gives
/// those of an expression.
pub(super) fn target_offsets(target: &CheckedSetTarget) -> Vec<&CheckedExpression> {
    match target {
        CheckedSetTarget::Place(_) => Vec::new(),
        CheckedSetTarget::RangeIndex(target) => path_offsets(&target.path),
        CheckedSetTarget::Storage(target) => path_offsets(&target.path),
    }
}

fn path_offsets(path: &[CheckedPlaceStep]) -> Vec<&CheckedExpression> {
    path.iter()
        .filter_map(|step| match step {
            CheckedPlaceStep::Subscript(index) => Some(&index.offset),
            CheckedPlaceStep::Field(_)
            | CheckedPlaceStep::Payload { .. }
            | CheckedPlaceStep::BoxReferent(_)
            | CheckedPlaceStep::Measure(_) => None,
        })
        .collect()
}

/// The bytes or the key set the subscript `offset` names, where it is a
/// reference; `None` for an integer. Only a shared map takes a reference, and
/// it finds its entries by reading what the reference names [OP-4], where
/// forming or naming a reference anywhere else reads no content [REF-1].
pub(super) fn key_places(places: &PlaceMap, offset: &CheckedExpression) -> Option<Vec<ResolvedPlace>> {
    let named = named_place(offset)?;
    match named.form {
        NamingForm::Borrow | NamingForm::Range => Some(named.resolve(places, false)),
        NamingForm::Binding(binding) if places.is_reference(binding) => Some(named.resolve(places, false)),
        _ => None,
    }
}

fn collect_key_reads(places: &PlaceMap, offset: &CheckedExpression, node: &NodePath, footprint: &mut Footprint) {
    let Some(named) = key_places(places, offset) else {
        return;
    };
    if named.is_empty() {
        footprint.unresolved.get_or_insert(node.clone());
    }
    footprint.operand_reads.extend(named.into_iter().map(|place| Access {
        place,
        argument: node.clone(),
    }));
}

/// The referents whose tags a borrowed dispatch observes [EFF-2, OWN-13].
/// `None` is a value dispatch; an empty set is an unresolved reference and
/// must deny permission. Keep reference formation itself free of this read.
pub(super) fn match_referents(
    places: &PlaceMap,
    scrutinee: &CheckedExpression,
) -> Option<Vec<ResolvedPlace>> {
    let named = named_place(scrutinee)?;
    match named.form {
        NamingForm::Borrow => Some(named.resolve(places, false)),
        NamingForm::Binding(binding) if places.is_reference(binding) => {
            Some(named.resolve(places, false))
        }
        _ => None,
    }
}

fn collect_match_dispatch_reads(
    places: &PlaceMap,
    scrutinee: &CheckedExpression,
    node: &NodePath,
    footprint: &mut Footprint,
) {
    let Some(referents) = match_referents(places, scrutinee) else {
        return;
    };
    if referents.is_empty() {
        footprint.unresolved.get_or_insert(node.clone());
    }
    footprint
        .operand_reads
        .extend(referents.into_iter().map(|place| Access {
            place,
            argument: node.clone(),
        }));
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
) {
    let mut resolved = Vec::new();
    resolve_storage_places(&mut resolved, places, expression);
    into.extend(resolved.into_iter().map(|place| StoragePlace {
        place,
        source: source.clone(),
        owner: false,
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
pub(super) fn entered_maps(expression: &CheckedExpression) -> Vec<ResolvedPlace> {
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
    if !matches!(last, Some(CheckedPlaceStep::Subscript(index)) if matches!(index.base_type, CheckedType::Nominal(_))) {
        return Vec::new();
    }
    entries
        .above_last(|step| matches!(step, PlaceStep::Index(_) | PlaceStep::Entries(_)))
        .list(Listing::HandOver)
}

/// The caller places one actual names [REF-1].
///
/// A reference argument names a path, so its actual resolves to the path the
/// reference names rather than to any storage of its own; at a join a
/// reference names a set, and every check on it must hold for every member.
pub(super) fn argument_places(
    places: &PlaceMap,
    argument: &CheckedExpression,
) -> Option<Vec<ResolvedPlace>> {
    let resolved = named_place(argument)?.resolve(places, false);
    (!resolved.is_empty()).then_some(resolved)
}

#[cfg(test)]
mod storage_tests {
    use super::*;
    use crate::semantic::places::CapturedTerm;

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

    #[test]
    fn storage_conflicts_consume_index_proofs_but_never_separate_unknown_roots() {
        let left = CapturedValue::new(CaptureId::source(1), CapturedTerm::Binding(BindingId(1)));
        let right = CapturedValue::new(CaptureId::source(2), CapturedTerm::Binding(BindingId(2)));
        let oracle = DistinctIndices(left, right);
        let place = |index| StoragePlace {
            place: Some(ResolvedPlace {
                root: PlaceRoot::Binding(BindingId(0)),
                path: vec![PlaceStep::Index(index)],
                atomic_aliases: Vec::new(),
            }),
            source: NodePath {
                components: vec![0],
            },
            owner: false,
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
