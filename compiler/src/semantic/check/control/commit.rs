//! [SET-1] the one `set` commit.
//!
//! `set_stmt := "set" place "=" expr ";"` [GRAM-4] writes exactly one place,
//! so this rule has one written form. The order is the rule's order — the
//! right-hand side, then the target resolved and evaluated in the state it
//! left, without reading or consuming the value stored there, with every
//! target premise judged there under [LIV-1], then the one commit.
//!
//! v0.59's multi-target commit is retired with [LIV-2]: the target list, the
//! ordinal types a call's result list supplied, the pairwise overlap
//! condition over two targets, the index-separation conflicts it deferred to
//! entailment, and the declaring `set` target that minted its own binding all
//! had more than one written place as their subject, and [GRAM-4] now writes
//! one. What survives is the read-out, which is a fact about *this* target
//! and its own right-hand side.

use crate::semantic::check::CheckContext;
use crate::semantic::check::FunctionContext;
use crate::semantic::check::{BodyChecker, DeclarationInventory};
use std::collections::HashMap;
use std::rc::Rc;

use crate::syntax::NodeId;
use crate::{DeclarationId, Production, SemanticCompilerFailure, SemanticIssueKind, SemanticRule};

use super::super::super::model::{
    CheckedCallAccess, CheckedMode, CheckedReferenceEvent, CheckedReferenceHolder,
    CheckedSetTarget, CheckedStatement, EventNames,
};
use super::super::super::places::compare::{Comparison, Known};
use super::super::super::places::{PlaceRoot, Places, ResolvedPlace};
use super::super::expressions::{MutationTarget, ResolvedPlaceSet, WIN3_LINEAR_TARGET};
use super::super::references::{InvalidationEvent, ReferenceValidity, RequiredReferent};
use super::super::repairs::REBIND_BEFORE_REUSE;
use super::super::separations::{EventSite, OpenPairs, OpenRule, Preservation, PreservationRule};
use super::super::{
    AccessRole, CheckStop, Checker, EffectSet, FunctionSignature, LocalBinding, PlaceAccess,
    TypedExpression, selected_places,
};
use super::{ControlScope, StatementResult};

/// [OP-12] the target of a commit whose direct-call right-hand side may read
/// its first actual out atomically.
pub(in crate::semantic::check) struct CommitReadOut {
    place: ResolvedPlaceSet,
    /// Whether the read-out owes the element-position judgment [MSR-2]. A
    /// measured place can itself carry a subscript [MSR-1], so `grid[0][1]`
    /// and `grid[1][1]` differ despite agreeing in their last offset; the
    /// flag never substitutes for that complete path.
    element: bool,
    /// The target's selected type, which [OP-12]'s result condition compares
    /// against the called row's declared result.
    ty: crate::semantic::model::CheckedType,
    /// The direct call that is the complete right-hand side. [OP-12] grants
    /// its read-out only to that call's first actual; an occurrence in any
    /// later actual follows ordinary [OWN-1].
    call: Option<crate::NodePath>,
    atomic_call: bool,
    argument_zero: bool,
    read_out_allowed: bool,
    failed_atomic_read_out: bool,
    read_out: bool,
    /// The first actual, where it copies the target place itself.
    copied: Option<NodeId>,
    /// The declaration the target is written from, a reference's where it is
    /// a path below one's `^`.
    base: DeclarationId,
    /// What the read-out means for the call's later arguments; set once it
    /// has happened.
    taken: Option<TakenTarget>,
}

/// [OP-12, REF-2] the references as the arguments after an update's first
/// find them. The target is taken when they are evaluated, so a reference to
/// it or into it is not valid there. The commit then fills the target again,
/// so the references themselves keep the state the whole update leaves them,
/// and this record ends with the call.
struct TakenTarget {
    /// The place the first argument took.
    place: Places,
    /// The references the take reaches: the event that ends one, or none
    /// where only a proof can tell, with the questions it left.
    reached: HashMap<DeclarationId, (Option<InvalidationEvent>, Vec<Rc<Preservation>>)>,
    /// The uses the later arguments made of them, in order.
    uses: Vec<(DeclarationId, NodeId)>,
    /// The values read since the last argument, each at its place.
    reads: Vec<(NodeId, Places)>,
    /// The places the later arguments named, in order.
    named: Vec<NamedPlaces>,
}

/// The places of a reference a later argument of an update names without a
/// variable, or of a value the offsets of a reference argument read.
struct NamedPlaces {
    holder: CheckedReferenceHolder,
    /// The argument, or where the value is read.
    node: NodeId,
    paths: Places,
    anchors: Places,
}

impl<'unit> Checker<'_, 'unit> {
    /// Where the first of `places` that a read-out of this statement spent
    /// stands in their order [OP-12].
    pub(in crate::semantic::check) fn first_spent(&self, places: &Places) -> Option<Vec<u32>> {
        let targets = self.body.commit_read_outs.iter();
        targets
            .filter(|target| target.read_out)
            .filter_map(|target| places.first_contained_by(&target.place.members))
            .min()
    }

    /// [OP-12] a read-out spends the target for the rest of the right-hand
    /// side, including later scalar reads or references of its descendants. A
    /// measure reads only its descriptor, so reading an enclosing run's
    /// descriptor does not read a spent element [MSR-2].
    pub(in crate::semantic::check) fn check_commit_places_live(
        &self,
        places: &Places,
        node: NodeId,
    ) -> Result<(), CheckStop> {
        let targets = &self.body.commit_read_outs;
        let spent = targets
            .iter()
            .any(|target| target.read_out && target.place.members.contains(places));
        // [REF-2] an argument that reaches the target through a reference the
        // take ended is refused by that reference's use.
        if spent && !self.body.used_a_reference_the_take_ended() {
            return self.types.declarations.issue_node(
                self.types.declarations.cited(SemanticRule::Own1, SemanticRule::Own17),
                node,
                SemanticIssueKind::UseAfterMove {
                    mechanical_fix: REBIND_BEFORE_REUSE,
                },
            );
        }
        Ok(())
    }

    /// [`Self::check_commit_places_live`] of a value read at `node`, which is
    /// kept while an update's target is taken: whether the value lies in the
    /// target may be a proof's question [OWN-7].
    pub(in crate::semantic::check) fn check_commit_read(
        &mut self,
        places: &Places,
        node: NodeId,
    ) -> Result<(), CheckStop> {
        self.check_commit_places_live(places, node)?;
        if let [
            CommitReadOut {
                taken: Some(taken), ..
            },
        ] = &mut self.body.commit_read_outs[..]
            && !taken.reads.iter().any(|(read, _)| *read == node)
        {
            taken.reads.push((node, places.clone()));
        }
        Ok(())
    }

    /// Selects the sole direct RHS call that already satisfies [OP-12]'s
    /// complete result condition. This runs before its actuals so only actual
    /// zero can receive the read-out spelling judgment.
    pub(in crate::semantic::check) fn prepare_atomic_update_call(
        &mut self,
        call: &crate::NodePath,
        signature: &FunctionSignature,
    ) -> Result<(), CheckStop> {
        let target_ty = {
            let targets = &self.body.commit_read_outs;
            let [target] = &targets[..] else {
                return Ok(());
            };
            if target.call.as_ref() != Some(call) {
                return Ok(());
            }
            target.ty
        };
        let selectors = self.postcondition_selectors_for_signature(signature)?;
        let routed = self
            .types
            .declarations
            .relation_postcondition_selectors(selectors)?
            .iter()
            .any(|selector| selector.variant.is_some());
        let targets = &mut self.body.commit_read_outs;
        let [target] = &mut targets[..] else {
            return Ok(());
        };
        target.atomic_call = signature.result_mode == CheckedMode::Own
            && signature.result == target_ty
            && signature
                .results
                .iter()
                .all(|result| result.mode == CheckedMode::Own && result.ty == target_ty)
            && !routed;
        Ok(())
    }

    /// Records, once the first argument of an update has taken the target,
    /// what that does to every reference while the later arguments are
    /// evaluated [OP-12, REF-2]. `accesses` are that argument's; the place it
    /// selects is the one moved out of.
    pub(in crate::semantic::check) fn note_update_take(
        &mut self,
        call: &crate::NodePath,
        accesses: &[PlaceAccess],
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<(), CheckStop> {
        let [target] = &self.body.commit_read_outs[..] else {
            return Ok(());
        };
        if !target.read_out || target.taken.is_some() || target.call.as_ref() != Some(call) {
            return Ok(());
        }
        let taken = selected_places(accesses);
        let mut after = bindings.clone();
        self.types.invalidate_references_with_separation(
            &mut after,
            &taken,
            &InvalidationEvent::TargetTaken,
            Some(EventSite {
                path: call,
                event: CheckedReferenceEvent::Call(CheckedCallAccess::Value { argument: 0 }),
            }),
        )?;
        let mut reached = HashMap::new();
        for (declaration, local) in bindings {
            let (Some(before), Some(after)) = (
                &local.reference,
                after
                    .get(declaration)
                    .and_then(|local| local.reference.as_ref()),
            ) else {
                continue;
            };
            let ended = match (&before.validity, &after.validity) {
                (ReferenceValidity::Valid, ReferenceValidity::Invalid(event)) => {
                    Some(event.clone())
                }
                _ => None,
            };
            let asked = after
                .preservations
                .iter()
                .filter(|asked| !before.preservations.contains(asked))
                .cloned()
                .collect::<Vec<_>>();
            if ended.is_some() || !asked.is_empty() {
                reached.insert(*declaration, (ended, asked));
            }
        }
        if let [target] = &mut self.body.commit_read_outs[..] {
            target.taken = Some(TakenTarget {
                place: taken,
                reached,
                uses: Vec::new(),
                reads: Vec::new(),
                named: Vec::new(),
            });
        }
        Ok(())
    }

    /// Records what the later argument at `position` of an update names
    /// without a reference variable: the reference it forms itself, and, where
    /// it is a reference, the keys of its map subscripts and the values its
    /// offsets read. [EFF-5] compares what a by-value argument reads.
    pub(in crate::semantic::check) fn note_update_formed_references(
        &mut self,
        position: u32,
        argument: NodeId,
        checked: &TypedExpression,
    ) -> Result<(), CheckStop> {
        let [
            CommitReadOut {
                taken: Some(taken), ..
            },
        ] = &mut self.body.commit_read_outs[..]
        else {
            return Ok(());
        };
        let reads = std::mem::take(&mut taken.reads);
        let Some(reference) = &checked.reference else {
            return Ok(());
        };
        let tree = &self.types.declarations.tree;
        if tree
            .first_child_with(argument, Production::BorrowExpr)?
            .is_some()
        {
            taken.named.push(NamedPlaces {
                holder: CheckedReferenceHolder::Argument(position),
                node: argument,
                paths: reference.paths.clone(),
                anchors: reference.anchors.clone(),
            });
        }
        let keys = Places::join(
            checked
                .accesses
                .iter()
                .filter(|access| access.role == AccessRole::KeyBytes)
                .map(|access| access.place.clone()),
        );
        if !keys.is_empty() {
            taken.named.push(NamedPlaces {
                holder: CheckedReferenceHolder::Key(position),
                node: argument,
                paths: keys,
                anchors: Places::default(),
            });
        }
        taken
            .named
            .extend(reads.into_iter().map(|(node, paths)| NamedPlaces {
                holder: CheckedReferenceHolder::Offsets(position),
                node,
                paths,
                anchors: Places::default(),
            }));
        Ok(())
    }

    /// [REF-2] judges the uses the later arguments of an update made of
    /// references its take reached, and the references they formed and the
    /// values their offsets read [OWN-1] where only a proof can tell the
    /// places from the target; a place known to lie in the target is refused
    /// where it is formed or read. The call asks this after its row
    /// is judged against the target [OP-12] and before its accesses are
    /// compared [EFF-5]. Gives the places of the references held by variables
    /// it asked a proof about: that question is the one [EFF-5] would ask of
    /// the take and the bytes a key among them names.
    pub(in crate::semantic::check) fn judge_update_reference_uses(
        &mut self,
        call: &crate::NodePath,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<Vec<Places>, CheckStop> {
        let taken = match &mut self.body.commit_read_outs[..] {
            [target] => target.taken.take(),
            _ => None,
        };
        let Some(TakenTarget {
            place,
            reached,
            uses,
            reads: _,
            named,
        }) = taken
        else {
            return Ok(Vec::new());
        };
        let tree = &self.types.declarations.tree;
        // A value read through a reference the take reached is judged by that
        // reference's use, which begins where the read does. A reference that
        // may also name a place above the target stays valid there, and the
        // read below it may still reach the target.
        let comparison = Comparison::prefix(Known::OneState);
        let mut read_through = Vec::new();
        for (declaration, node) in &uses {
            let above = bindings
                .get(declaration)
                .and_then(|local| local.reference.as_ref())
                .is_some_and(|reference| {
                    reference
                        .paths
                        .any(&place, &comparison, |meeting| meeting.may_be_prefix(false))
                });
            if !above {
                read_through.push(tree.coordinate(*node)?.start());
            }
        }
        let mut questioned = Vec::new();
        for (declaration, node) in uses {
            let Some((ended, asked)) = reached.get(&declaration) else {
                continue;
            };
            if let Some(event) = ended {
                return self.types.declarations.issue_node(
                    SemanticRule::Ref2,
                    node,
                    SemanticIssueKind::InvalidReferenceUse {
                        binder: self.types.declarations.declaration_spelling(declaration)?,
                        event: event.phrase(),
                        mechanical_fix: InvalidationEvent::TargetTaken.repair().to_owned(),
                    },
                );
            }
            self.demand_reference_preservations(node, declaration, asked)?;
            questioned.extend(
                bindings
                    .get(&declaration)
                    .and_then(|local| local.reference.as_ref())
                    .map(|reference| reference.paths.clone()),
            );
        }
        for named in named {
            let judged = if matches!(named.holder, CheckedReferenceHolder::Offsets(_)) {
                let start = self.types.declarations.tree.coordinate(named.node)?.start();
                read_through.contains(&start)
            } else {
                questioned.contains(&named.paths)
            };
            if !judged {
                self.judge_update_named_places(call, &place, named, bindings)?;
            }
        }
        Ok(questioned)
    }

    /// [REF-2] a reference formed after the take of `taken` names a place that
    /// exists only where it is told from `taken` [OWN-7], and so for a value
    /// read then [OWN-1].
    fn judge_update_named_places(
        &mut self,
        call: &crate::NodePath,
        taken: &Places,
        named: NamedPlaces,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<(), CheckStop> {
        let comparison = Comparison::prefix(Known::OneState);
        let met = [&named.anchors, &named.paths]
            .into_iter()
            .flat_map(|places| taken.ends(places, &comparison))
            .filter(|meeting| meeting.may_be_prefix(true))
            .collect::<Vec<_>>();
        if met.is_empty() {
            return Ok(());
        }
        let value = matches!(named.holder, CheckedReferenceHolder::Offsets(_));
        let event = InvalidationEvent::TargetTaken;
        let repair = if value { REBIND_BEFORE_REUSE } else { event.repair() };
        let binder = self
            .types
            .declarations
            .tree
            .source_spelling(named.node)?;
        if met.iter().any(|meeting| !meeting.admitted()) {
            let (rule, kind) = if value {
                (
                    self.types.declarations.cited(SemanticRule::Own1, SemanticRule::Own17),
                    SemanticIssueKind::UseAfterMove {
                        mechanical_fix: repair,
                    },
                )
            } else {
                (
                    SemanticRule::Ref2,
                    SemanticIssueKind::InvalidReferenceUse {
                        binder,
                        event: event.phrase(),
                        mechanical_fix: repair.to_owned(),
                    },
                )
            };
            return self.types.declarations.issue_node(rule, named.node, kind);
        }
        let names = self
            .types
            .event_names([taken, &named.paths, &named.anchors], bindings);
        let used = self.types.declarations.tree.path(named.node)?.clone();
        self.body.open_pairs.push(OpenPairs {
            site: call.clone(),
            rule: OpenRule::Preserved {
                preservation: Rc::new(Preservation {
                    site: call.clone(),
                    happened: CheckedReferenceEvent::Call(CheckedCallAccess::Value { argument: 0 }),
                    holder: named.holder,
                    event: event.phrase(),
                    repair,
                    rule: PreservationRule::Prefix {
                        include_equal: true,
                        superseded: Vec::new(),
                        event: taken.clone(),
                    },
                    written: taken.clone(),
                    reference: named.paths,
                    anchors: named.anchors,
                    names,
                }),
                used,
                binder,
            },
            names: EventNames::default(),
        });
        Ok(())
    }

    /// Completes [OP-12]'s failed-result diagnostic after ordinary ownership
    /// has checked the attempted first actual. This is false for later
    /// actuals, so an ordinary complete-binding move there remains [SET-1]'s
    /// normal post-RHS reinitialization.
    pub(in crate::semantic::check) fn reject_failed_atomic_update_argument(
        &self,
        node: NodeId,
    ) -> Result<(), CheckStop> {
        if !self
            .body
            .commit_read_outs
            .iter()
            .any(|target| target.failed_atomic_read_out)
        {
            return Ok(());
        }
        self.types.declarations.issue_node(
            self.types.declarations.cited(SemanticRule::Own1, SemanticRule::Own17),
            node,
            SemanticIssueKind::UseAfterMove {
                mechanical_fix: "return the target's type on every normal result without a routed failure, or move the old value in an ordinary statement before `set`",
            },
        )
    }

    /// [GRAM-4, SET-1] one `set` statement.
    pub(super) fn check_commit(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        _counters: &mut super::ControlCounters<'_>,
        scope: ControlScope<'_>,
    ) -> Result<StatementResult, CheckStop> {
        let FunctionContext { check_context, .. } = context;
        let [target_node] = self
            .types
            .declarations
            .tree
            .children_with(node, Production::Place)?[..]
        else {
            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
        };
        let [value_node] = self
            .types
            .declarations
            .tree
            .children_with(node, Production::Expr)?[..]
        else {
            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
        };

        // [REF-1] a `set` whose target is a reference variable and whose
        // right-hand side is a `borrow_expr` rebinds that name and writes no
        // storage, so [SET-1]'s value-target judgment does not apply to it.
        if let Some(result) =
            self.check_reference_rebinding(context, node, target_node, value_node, bindings, scope)?
        {
            return Ok(result);
        }

        // [SET-1] evaluates the right-hand side first, under ordinary
        // ownership. [OP-12] alone recognizes its direct call's first target
        // actual as an atomic read-out rather than a root-killing consume.
        let (value, atomic_read_out) =
            self.check_commit_value(context, target_node, value_node, bindings, scope.loops.len())?;
        // A complete binding dead where the target is evaluated is
        // reinitialized; an [OP-12] read-out is the update's own transfer, and
        // its commit writes the place it read [PAR-2].
        let revives = !atomic_read_out
            && self
                .types
                .declarations
                .commit_revives_binding(check_context, target_node, bindings)?;

        // [SET-1] target evaluation then resolves the target in the state the
        // right-hand side left, without reading or consuming the value stored
        // there, and every target judgment below is made in that state.
        let mut mutation =
            self.check_set_target(context, target_node, bindings, scope.loops.len())?;
        if revives {
            // A dead complete binding has no current owner whose state this
            // initialization could write [SET-1, EFF-2]. Its bare target
            // evaluates no offsets and no other expressions.
            mutation.effects = EffectSet::NONE;
        }
        let effects = value.effects.clone().union(mutation.effects.clone());

        // [TYPE-5] "the right-hand side of `set p = e;` must produce exactly
        // `own T` ... After the TYPE-7 implicit-read exclusivity below, a
        // different right-hand-side mode or type is a hard error citing
        // TYPE-5 at the complete `expr` child of the `set_stmt`, carrying
        // expected `own T` and the actual mode and type." The mode is part of
        // the judgment and part of the rendering: a holder written where the
        // target's value is required is refused here, not silently accepted
        // because its carried type agrees.
        let target_type = mutation.target.ty();
        if value.mode != CheckedMode::Own || target_type != value.expression.ty() {
            if !self.types.declarations.is_no_implicit_read(&value)
                && self.types.reads_implicitly_through_holder(
                    value.reference_value,
                    value.expression.ty(),
                    RequiredReferent::Exact(target_type),
                )?
            {
                return self.types.declarations.issue_node(
                    SemanticRule::Type7,
                    value_node,
                    SemanticIssueKind::MissingDereference {
                        mechanical_fix: "write `p^`".to_owned(),
                    },
                );
            }
            return self.types.declarations.issue_node(
                SemanticRule::Type5,
                value_node,
                SemanticIssueKind::type_mismatch(
                    self.types
                        .checked_value_name(CheckedMode::Own, target_type)?,
                    self.types
                        .checked_value_name(value.mode, value.expression.ty())?,
                ),
            );
        }
        let root_live_after_rhs = bindings
            .get(&mutation.declaration)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?
            .live;
        self.judge_commit_admission(
            check_context,
            &mutation,
            target_node,
            atomic_read_out,
            bindings,
        )?;
        // [WIN-3, STOR-3] "Assigning over a live owned place releases the old
        // value when it is affine." The commit may revive an
        // entry-dead binding, and a right-hand side that reads any target out
        // takes the value the write would otherwise displace. Both were
        // admitted just above, and neither is readable from the target's type
        // or path, so the judgment that settled them records its answer here
        // for lowering [SET-1, LIV-1, DIAG-2].
        let displaces_live_value = root_live_after_rhs && !atomic_read_out;
        let releases_displaced_storage = displaces_live_value
            && self
                .types
                .may_release_storage(target_type, CheckedMode::Own)?;
        // Every source rejection of this statement is judged above; a target
        // this compiler cannot lower stops here and nowhere earlier [DIAG-1].
        if let Some(feature) = mutation.unsupported {
            return self.types.declarations.unsupported(feature, target_node);
        }
        // [REF-2] the write invalidates every live reference whose path this
        // target is a proper prefix of. Writing the storage at the target's
        // own path, or below it, is a content write and invalidates nothing.
        let places = &mutation.place.members;
        if !mutation.admission.admits(places) {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        }
        self.body.note_atomic_write(node, places);
        self.types.invalidate_references_with_separation(
            bindings,
            places,
            &InvalidationEvent::PrefixWritten,
            Some(EventSite {
                path: self.types.declarations.tree.path(node)?,
                event: CheckedReferenceEvent::Target,
            }),
        )?;
        if Checker::commit_reinitializes_binding(&mutation) {
            bindings
                .get_mut(&mutation.declaration)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?
                .live = true;
        }

        Ok(Checker::continuing_statement(
            CheckedStatement::Set {
                node_path: self.types.declarations.tree.path(node)?.clone(),
                target: mutation.target,
                value: value.expression,
                displaces_live_value,
                releases_displaced_storage,
                atomic_read_out,
            },
            effects,
        ))
    }

    /// The right-hand side, checked under the possible atomic read-out context
    /// this commit installs for [OP-12].
    ///
    /// The context is removed before any rejection leaves this function, so
    /// no later statement of any function can read a stale target.
    fn check_commit_value(
        &mut self,
        context: FunctionContext<'_, '_>,
        target_node: NodeId,
        value_node: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
    ) -> Result<(super::super::TypedExpression, bool), CheckStop> {
        let call = match self.types.declarations.tree.children(value_node)? {
            [child] if self.types.declarations.tree.production(*child)? == Production::Call => {
                Some(self.types.declarations.tree.path(*child)?.clone())
            }
            _ => None,
        };
        // [OP-12] an atomic update locates its target at the call's first
        // argument, before the call's effects, and its row condition makes
        // that the place [SET-1]'s target evaluation names after the call.
        // So only a direct call needs the place now, and it is resolved on a
        // copy of the entry state purely to name it: a target this cannot
        // resolve offers no read-out, and its rejection, if any, is the one
        // target evaluation reports after the right-hand side.
        let mutation = match call {
            Some(_) => {
                let mut entry = bindings.clone();
                let noted = self.body.call_value_captures.clone();
                let mutation =
                    self.check_set_target(context, target_node, &mut entry, loop_depth).ok();
                // The probe reads the offsets' entry values; whether a capture
                // holds a parameter's call value is noted by target evaluation.
                self.body.call_value_captures = noted;
                mutation
            }
            None => None,
        };
        let Some(mutation) = mutation else {
            let value = self.check_expression(context, value_node, bindings, loop_depth)?;
            return Ok((value, false));
        };
        self.body.commit_read_outs = vec![CommitReadOut {
            // [REF-1, OP-12] exact read-out matching uses the unique member
            // where one exists and the holder identity for a true union.
            // After a read-out, liveness ranges over every storage member.
            base: mutation.declaration,
            place: mutation.place,
            element: mutation.element,
            ty: mutation.target.ty(),
            call,
            atomic_call: false,
            argument_zero: false,
            read_out_allowed: false,
            failed_atomic_read_out: false,
            read_out: false,
            copied: None,
            taken: None,
        }];
        let outcome = self.check_expression(context, value_node, bindings, loop_depth);
        let read_out = std::mem::take(&mut self.body.commit_read_outs)
            .into_iter()
            .any(|target| target.read_out);
        Ok((outcome?, read_out))
    }

    /// [SET-1] the target premises judged at target evaluation, after the
    /// right-hand side, under [LIV-1].
    fn judge_commit_admission(
        &mut self,
        check_context: &CheckContext<'_>,
        mutation: &MutationTarget,
        target_node: NodeId,
        atomic_read_out: bool,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<(), CheckStop> {
        // The root's liveness is judged after the right-hand side
        // [SET-1, LIV-1]. A complete binding this commit reinitializes is the
        // one dead root a commit revives — because it was already dead when
        // the statement resolved it, or because this statement's own read-out
        // took its value. Every projected, dereferenced or subscripted target
        // still demands a live root.
        let reinitializes = Checker::commit_reinitializes_binding(mutation);
        let root_live = bindings
            .get(&mutation.declaration)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?
            .live;
        if !reinitializes && !root_live {
            return self.types.declarations.issue_node(
                self.types.declarations.cited(SemanticRule::Own1, SemanticRule::Own17),
                target_node,
                SemanticIssueKind::UseAfterMove {
                    mechanical_fix: REBIND_BEFORE_REUSE,
                },
            );
        }
        self.revalidate_mutation_access(mutation.through_reference, bindings, target_node)?;
        let ty = mutation.target.ty();
        if self.types.is_copy_type(check_context, ty)? || atomic_read_out || !root_live {
            return Ok(());
        }
        // [WIN-3] assigning over a live owned place releases the old value when
        // it is affine. A linear one has no release, which the target-class
        // judgment already refused at formation, so what remains here is the
        // affine case, which this commit admits: the old value takes its
        // compiler-derived release [STOR-3].
        if !matches!(
            self.types.linearity_class(check_context, ty)?,
            super::super::linearity::LinearityClass::Linear
        ) {
            return Ok(());
        }
        self.types.declarations.issue_node(
            self.types.declarations.cited(SemanticRule::Win3, SemanticRule::Win4),
            target_node,
            SemanticIssueKind::LinearAssignmentTarget {
                target_type: self.types.checked_type_name(ty)?,
                mechanical_fix: WIN3_LINEAR_TARGET,
            },
        )
    }

    /// [REF-1] a `set` whose target is a reference variable and whose
    /// right-hand side is a `borrow_expr` rebinds that name.
    ///
    /// The rebinding writes no storage, so it exhibits no effect and takes no
    /// commit. A continuing loop rebinding contributes to [REF-1]'s finite
    /// header summaries before the settled structural walk is published.
    fn check_reference_rebinding(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        target_node: NodeId,
        value_node: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        scope: ControlScope<'_>,
    ) -> Result<Option<StatementResult>, CheckStop> {
        let FunctionContext { check_context, .. } = context;
        if !self
            .types
            .declarations
            .tree
            .children_with(target_node, Production::Psuffix)?
            .is_empty()
        {
            return Ok(None);
        }
        let Some(declaration) = self
            .types
            .declarations
            .complete_binding_target(check_context, target_node)?
        else {
            return Ok(None);
        };
        let Some(local) = bindings.get(&declaration) else {
            return Ok(None);
        };
        let Some(previous_kind) = local.reference.as_ref().map(|reference| reference.kind) else {
            return Ok(None);
        };
        let expected_mode = local.mode;
        let expected_type = local.ty;
        // [REF-1] only a binding that crosses the current loop's backedge is
        // loop-carried. A local declared inside that loop, and every binding
        // outside a loop, may be rebound to a different path shape.
        let value = self.check_expression(context, value_node, bindings, scope.loops.len())?;
        let Some(reference) = value.reference.clone() else {
            // [TYPE-7] a `set` whose target is a reference variable and whose
            // right-hand side is a value is not a rebinding.
            return self.types.declarations.issue_node(
                SemanticRule::Type7,
                target_node,
                SemanticIssueKind::MissingDereference {
                    mechanical_fix: "write `p^`".to_owned(),
                },
            );
        };
        // A rebinding changes only the path a reference variable names. Its
        // reference kind and referent type remain the type of that binding
        // [TYPE-5, REF-1]. This check is explicit because the reference path
        // bypasses SET-1's ordinary owned-value commit judgment.
        if value.mode != expected_mode
            || value.expression.ty() != expected_type
            || reference.kind != previous_kind
        {
            return self.types.declarations.issue_node(
                SemanticRule::Type5,
                value_node,
                SemanticIssueKind::type_mismatch(
                    self.types
                        .checked_value_name(expected_mode, expected_type)?,
                    self.types
                        .checked_value_name(value.mode, value.expression.ty())?,
                ),
            );
        }
        let binding = bindings
            .get(&declaration)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?
            .binding;
        // [REF-1, ENT-5] the RHS captures before the holder is replaced.
        // Include its new path alongside existing references when ending
        // offset spellings that read the old holder, without invalidating
        // any captured referent or treating this as a write through it.
        bindings
            .get_mut(&declaration)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?
            .reference = Some(reference);
        self.types
            .supersede_reference_offsets(
                bindings,
                &self.types.places.one(&ResolvedPlace::binding(binding)),
                true,
            );
        let reference = bindings
            .get(&declaration)
            .and_then(|local| local.reference.as_ref())
            .cloned()
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        for context in scope.loops {
            if !context.reference_rebindings.contains(&node) {
                continue;
            }
            let token = super::super::references::LoopReferenceToken {
                loop_id: context.id,
                owner: binding,
            };
            if self.add_loop_reference_rebinding(
                check_context,
                token,
                expected_type,
                &reference,
                bindings,
            )? {
                return Err(CheckStop::ReferenceSummaryChanged);
            }
        }
        // [REF-1] rebinding replaces this reference value, not the selected
        // target retained by an earlier alias or match witness.
        self.body.record_reference(binding, &reference);
        let local = bindings
            .get_mut(&declaration)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        local.reference = Some(reference);
        local.live = true;
        Ok(Some(Checker::continuing_statement(
            CheckedStatement::Set {
                node_path: self.types.declarations.tree.path(node)?.clone(),
                target: CheckedSetTarget::Place(super::super::super::model::CheckedWritablePlace {
                    binding: local.binding,
                    fields: Vec::new(),
                    mode: expected_mode,
                    ty: local.ty,
                    declares: false,
                }),
                value: value.expression,
                // [REF-1] a reference rebinding displaces no owner. It writes
                // no storage the reference names either, so it asks for no
                // write admission.
                displaces_live_value: false,
                releases_displaced_storage: false,
                atomic_read_out: false,
            },
            value.effects,
        )))
    }

    /// Whether this target is the complete binding its own declaration names,
    /// which is the one target shape a commit reinitializes [SET-1].
    ///
    /// A `^` target writes a place the reference does not own, and a
    /// projected or subscripted target writes one component of a value, so
    /// neither is that shape.
    fn commit_reinitializes_binding(mutation: &MutationTarget) -> bool {
        matches!(&mutation.target, CheckedSetTarget::Place(place) if place.fields.is_empty())
            && mutation.through_reference.is_none()
            && mutation.place.identity.path.is_empty()
            && matches!(mutation.place.identity.root, PlaceRoot::Binding(_))
    }
}

impl BodyChecker {
    /// Records a use of a reference by a later argument of an update whose
    /// target is taken [OP-12]; every other use is judged by the reference's
    /// own state alone.
    pub(in crate::semantic::check) fn note_update_reference_use(
        &mut self,
        declaration: DeclarationId,
        node: NodeId,
    ) {
        for taken in self
            .commit_read_outs
            .iter_mut()
            .filter_map(|target| target.taken.as_mut())
        {
            if taken.reached.contains_key(&declaration)
                && !taken.uses.contains(&(declaration, node))
            {
                taken.uses.push((declaration, node));
            }
        }
    }
    /// Whether a use recorded so far is of a reference the take ended, which
    /// [`Checker::judge_update_reference_uses`] refuses.
    fn used_a_reference_the_take_ended(&self) -> bool {
        self.commit_read_outs
            .iter()
            .filter_map(|target| target.taken.as_ref())
            .any(|taken| {
                taken.uses.iter().any(|(declaration, _)| {
                    taken
                        .reached
                        .get(declaration)
                        .is_some_and(|(ended, _)| ended.is_some())
                })
            })
    }
    /// Whether `place` is the [OP-12] read-out of the target of the commit now
    /// being checked, recording that read-out when it is.
    ///
    /// The moved place is the target place, or a place reached through it. A
    /// `move` of a strict prefix of the target is an ordinary consuming use
    /// and is not answered here. The target is read out at most once, because
    /// after its read-out it is dead for the remainder of the evaluation.
    pub(in crate::semantic::check) fn take_commit_read_out(
        &mut self,
        place: &ResolvedPlace,
    ) -> bool {
        self.take_commit_storage_read_out(place, false)
    }
    /// Whether `place[offset]` is the read-out of an element target of the
    /// commit now being checked [SET-1, MSR-2].
    ///
    /// An element target is matched only at an offset provably the same as
    /// its own: reading one element out and reinitializing another would
    /// leave the second holding a value that never left and the first holding
    /// none, so an offset this rule cannot decide keeps the refusal.
    pub(in crate::semantic::check) fn take_commit_element_read_out(
        &mut self,
        place: &ResolvedPlace,
    ) -> bool {
        self.take_commit_storage_read_out(place, true)
    }
    fn take_commit_storage_read_out(&mut self, place: &ResolvedPlace, element: bool) -> bool {
        let targets = &mut self.commit_read_outs;
        for target in targets.iter_mut() {
            // Both places are resolved in the statement's entry state, before
            // any effect of the call, so equal offset terms denote one value.
            if target.read_out
                || target.element != element
                || target.place.identity.clone().term_identity() != place.clone().term_identity()
            {
                continue;
            }
            if !target.read_out_allowed {
                // [OP-12, DIAG-1] an affine target in actual zero of the
                // direct RHS call has attempted the atomic spelling. If the
                // call failed OP-12's result condition, ordinary ownership
                // consumes the root and the required refusal is OWN-1 at
                // this argument atom, recorded after its normal check.
                target.failed_atomic_read_out |= target.argument_zero;
                continue;
            }
            target.read_out = true;
            return true;
        }
        false
    }
    /// Makes the read-out available only while the direct call's first actual
    /// is checked. Later actuals are ordinary ordered ownership uses.
    pub(in crate::semantic::check) fn enter_atomic_update_argument(
        &mut self,
        call: &crate::NodePath,
        ordinal: usize,
    ) {
        for target in self.commit_read_outs.iter_mut() {
            target.argument_zero = ordinal == 0
                && target
                    .call
                    .as_ref()
                    .is_some_and(|candidate| candidate == call);
            target.read_out_allowed = target.atomic_call && target.argument_zero;
        }
    }
    /// Records that the actual at `node` copies `place`, where it is the
    /// first of an update's call and `place` is the target itself [OP-12].
    /// Both are resolved in the statement's entry state, and a place written
    /// through a joined reference is named by that reference: two that may
    /// name the same places need not name one.
    pub(in crate::semantic::check) fn note_commit_copy(
        &mut self,
        node: NodeId,
        place: &ResolvedPlace,
    ) {
        for target in &mut self.commit_read_outs {
            if target.atomic_call
                && target.argument_zero
                && target.place.identity.clone().term_identity() == place.clone().term_identity()
            {
                target.copied = Some(node);
            }
        }
    }
    /// [OP-12] the declaration the target of the update being checked is
    /// written from, where the first argument of `call` took that target, by
    /// one place or through a joined reference.
    pub(in crate::semantic::check) fn taken_update_base(
        &self,
        call: &crate::NodePath,
    ) -> Option<DeclarationId> {
        self.commit_read_outs
            .iter()
            .find(|target| target.read_out && target.call.as_ref() == Some(call))
            .map(|target| target.base)
    }
    /// [OP-12] the target place of the `set` whose right-hand side is being
    /// checked, when a call whose declared result is `own T` for that
    /// target's own type T stands in that right-hand side.
    ///
    /// "`set p = f(move p, args...);` for an affine place and
    /// `set p = f(p, args...);` for a copy one, where the first argument of
    /// the call is the target place itself, is the atomic in-place update."
    /// `first` is that argument, whose check recorded whether it took or
    /// copied the target. "A call that fails the result condition is not an
    /// atomic update and is judged as an ordinary `set`", so a row returning
    /// anything else yields `None` here and reaches [SET-1]'s ordinary
    /// judgment untouched.
    pub(in crate::semantic::check) fn atomic_update_target(
        &self,
        call: &crate::NodePath,
        first: NodeId,
    ) -> Option<&ResolvedPlaceSet> {
        let targets = &self.commit_read_outs;
        let [target] = &targets[..] else {
            return None;
        };
        let itself = target.read_out || target.copied == Some(first);
        if !target.atomic_call || !itself || target.call.as_ref() != Some(call) {
            return None;
        }
        Some(&target.place)
    }
}

impl<'unit> DeclarationInventory<'unit> {
    /// Whether this written target is a complete binding that is already
    /// dead, which is the one shape [SET-1] reinitializes from dead.
    fn commit_revives_binding(
        &self,
        check_context: &CheckContext<'_>,
        target_node: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<bool, CheckStop> {
        if !self
            .tree
            .children_with(target_node, Production::Psuffix)?
            .is_empty()
        {
            return Ok(false);
        }
        let Some(declaration) = self.complete_binding_target(check_context, target_node)? else {
            return Ok(false);
        };
        Ok(bindings.get(&declaration).is_some_and(|local| !local.live))
    }
}
