//! Atomic targets and their ordinary reference, effect and scope judgments [SHARE-2].
use super::super::super::model::{
    BindingId, CheckedExpression, CheckedMode, CheckedNominalKind, CheckedShared, CheckedStatePath,
    CheckedStatement, CheckedTarget, CheckedType, expression_children,
};
use super::super::super::places::{PlaceRoot, Places, ResolvedPlace};
use super::super::expressions::calls::user::WAIT1_DECLARE_THE_CALLER_WAITING;
use super::super::references::{HandleWatch, ReferenceInfo, ReferenceKind};
use super::super::types::SelectedPlaceType;
use super::super::{CheckStop, Checker, EffectSet, LocalBinding, TypedExpression};
use super::{ControlCounters, ControlScope, StatementResult};
use crate::semantic::check::FunctionContext;
use crate::syntax::NodeId;
use crate::{
    DeclarationId, DeclarationRole, LexicalUseRole, Production, ResolvedTarget,
    SemanticCompilerFailure, SemanticIssueKind, SemanticRule,
};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

mod state_parts;

pub(in crate::semantic::check) const SHARE2_KEY_BEFORE_THE_STATEMENT: &str = "read handles and keys before the statement: copy a handle held in a state out with `shared_share`, or a read-only one with `shared_read_share`, in an earlier atomic statement, and compute a key that comes from a state into a local the same way; a statement reads its handles and keys when it begins, before it holds any state";
pub(in crate::semantic::check) const SHARE2_WAIT_OUTSIDE_THE_BLOCK: &str = "move the waiting call out of the atomic statement: end the statement first, wait, and start another atomic statement for any update that depends on the outcome";
pub(in crate::semantic::check) const SHARE2_READ_ONLY_GUARD: &str = "make the guard read only, calling a function whose row writes nothing and moves no argument, and make the update in the block";
pub(in crate::semantic::check) const SHARE2_WAIT_FOR_THE_TIME_OUTSIDE_THE_GUARD: &str = "wait for the time outside the guard: call `std::time::sleep_until` with the deadline before the statement, or spawn a context that sleeps until the deadline and then fires a cancellation source, and give the statement a target on that source's `cancel_state` whose `fired` the guard reads";
const SHARE2_NAME_A_SHARED_HANDLE: &str = "name a place of type `Shared<T>` or `SharedRead<T>`: create the object with `shared_new` and give each context its own handle made with `shared_share`";
const SHARE2_END_THE_OUTER_STATEMENT: &str = "end the outer statement before starting the inner one, or keep both parts in the state of one shared object and update them in one statement";
const SHARE2_USE_THE_BINDING: &str = "name the binding in the guard or the block, or remove its target, and the statement with its only target: a statement holds the state of each object it names, so a binding that nothing names holds one for nothing";
const SHARE2_ONE_TARGET: &str = "name one target beside any targets on cancellation states: keep the parts that change together in the state of one shared object and reach each through the binding, such as `s^.m[k]` for an entry of a map the state holds in a field, or use the other object in an atomic statement of its own";
const SHARE2_SELECT_ENTRIES_IN_THE_BLOCK: &str = "name the handle alone, `s = &h`, and select entries in the guard or the block through the binding: `s^.m[k]` for the entry under a key of a map the state holds in a field, `&s^.m[keys]` for the entries under a key set, and `s^[k]` when the state is the map itself";
impl Checker<'_, '_> {
    pub(super) fn check_atomic(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        counters: &mut ControlCounters<'_>,
        scope: ControlScope<'_>,
    ) -> Result<StatementResult, CheckStop> {
        let FunctionContext {
            check_context,
            function,
        } = context;
        if self.body.atomic_depth > 0 {
            return self.types.declarations.issue_node(
                SemanticRule::Share2,
                node,
                SemanticIssueKind::WaitInsideAtomic {
                    construct: "an atomic statement",
                    mechanical_fix: SHARE2_END_THE_OUTER_STATEMENT,
                },
            );
        }
        let node_path = self.types.declarations.tree.path(node)?.clone();
        if !function.waits {
            return self.types.declarations.issue_node(
                SemanticRule::Wait1,
                node,
                SemanticIssueKind::WaitingCallOutsideWaitingFunction {
                    callee: "an atomic statement".to_owned(),
                    context: "a function that does not wait",
                    mechanical_fix: WAIT1_DECLARE_THE_CALLER_WAITING,
                },
            );
        }
        self.body.waiting.calls.push(node_path.clone());
        let places = self
            .types
            .declarations
            .tree
            .children_with(node, Production::Place)?;
        let declarations = self
            .types
            .declarations
            .declarations_at(node, DeclarationRole::AtomicBinder)?;
        if places.len() != declarations.len() {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        }
        let base_keys = bindings.keys().copied().collect::<Vec<_>>();
        let preserved = base_keys.iter().copied().collect::<HashSet<_>>();
        let mut block_bindings = bindings.clone();
        let mut effects = EffectSet::NONE;
        let mut targets: Vec<CheckedTarget> = Vec::new();
        let mut watches: Vec<Option<Rc<HandleWatch>>> = Vec::new();
        let mut statement_roots = Vec::new();
        // Whether an earlier target's state may change more than once.
        let mut unsettled = false;
        for (place, declaration) in places.iter().zip(&declarations) {
            let suffixes = self
                .types
                .declarations
                .tree
                .children_with(*place, Production::Psuffix)?;
            let last_offset = suffixes
                .last()
                .map(|last| self.types.declarations.tree.subscript_offset(*last))
                .transpose()?
                .flatten();
            // [SHARE-2, OP-4] a written last subscript applies to the place
            // its base selects, typed from declared types alone. It is the
            // target's own index step only when that place is one handle
            // place; on any other base, an `Array<Shared<T>, n>` or the run a
            // range reference `&[Shared<T>]` names among them, it is an
            // ordinary subscript within the handle place, such as
            // `&shards^[slot]`.
            let atom = match (last_offset, suffixes.split_last()) {
                (Some(offset), Some((_, base))) => {
                    let shape = self.selected_place_shape(
                        context,
                        *place,
                        base,
                        &block_bindings,
                        LexicalUseRole::PlaceBase,
                    )?;
                    let on_handle = match shape {
                        Some(shape) if !shape.run => self.shared_handle_type(shape.ty)?.is_some(),
                        _ => false,
                    };
                    on_handle.then_some(offset)
                }
                _ => None,
            };
            // [SHARE-2] the target names no entries: the guard and block
            // select them through the binding [OP-4].
            if let Some(atom) = atom {
                return self.types.declarations.issue_node(
                    SemanticRule::Share2,
                    atom,
                    SemanticIssueKind::AtomicTargetNotShared {
                        found: "an index step on the handle place, which names map entries"
                            .to_owned(),
                        mechanical_fix: SHARE2_SELECT_ENTRIES_IN_THE_BLOCK,
                    },
                );
            }
            let target = self.check_place_borrow(
                context,
                *place,
                *place,
                *place,
                &block_bindings,
                scope.loops.len(),
            )?;
            let paths = target
                .reference
                .as_ref()
                .map(|r| r.paths.clone())
                .unwrap_or_default();
            if paths.roots().iter().any(|root| matches!(root, PlaceRoot::Binding(root) if targets.iter().any(|t| t.binding == *root))) || target.effects.reads.iter().any(|(root, _)| statement_roots.contains(root)) {
                return self.types.declarations.issue_node(SemanticRule::Share2, *place, SemanticIssueKind::AtomicKeyReadsTheState { mechanical_fix: SHARE2_KEY_BEFORE_THE_STATEMENT });
            }
            let Some((state, read_only)) = self.shared_handle_state(&target)? else {
                return self.types.declarations.issue_node(
                    SemanticRule::Share2,
                    *place,
                    SemanticIssueKind::AtomicTargetNotShared {
                        found: self
                            .types
                            .checked_value_name(target.mode, target.expression.ty())?,
                        mechanical_fix: SHARE2_NAME_A_SHARED_HANDLE,
                    },
                );
            };
            // [SHARE-2] at most one target's state may change more than once:
            // the parts a statement changes together are one object's state. The other targets are only read, so two
            // of them may name one object and no pair of places is compared.
            let settles = self.types.settles_once(state);
            if !settles {
                if unsettled {
                    return self.types.declarations.issue_node(
                        SemanticRule::Share2,
                        *place,
                        SemanticIssueKind::AtomicTargetNotShared {
                            found: "a second target whose state may change more than once"
                                .to_owned(),
                            mechanical_fix: SHARE2_ONE_TARGET,
                        },
                    );
                }
                unsettled = true;
            }
            // [SHARE-1, SHARE-2] a handle place that only the statement's own
            // guard and block can reach keeps the object live while they leave
            // it alone. Every such place is rooted at a binding: storage of
            // this activation, or, through a reference parameter, of a caller
            // that waits in this call. No other context reaches either, since
            // a spawn takes values alone [WAIT-3] and a state, which every
            // context reaches, is never a handle place, the statement reading
            // its handles before it holds a state and no atomic statement
            // enclosing another.
            let rooted = paths
                .roots()
                .iter()
                .all(|root| matches!(root, PlaceRoot::Binding(_)));
            let watch = if rooted && !paths.is_empty() {
                Some(Rc::new(HandleWatch::new(paths.clone())))
            } else {
                None
            };
            effects = effects.union(target.effects.clone());
            for path in self.effect_paths_for_place(&paths, &block_bindings) {
                effects.add_read(path);
            }
            let binding = self.bind_atomic_reference(
                counters,
                &mut block_bindings,
                declaration,
                state,
                scope.loops.len(),
            )?;
            let local = block_bindings
                .get_mut(&declaration.id())
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            // Count targets by type, but judge each binding's authority at
            // this instance, even for a sole or repeated handle [SHARE-2].
            let declared_here = if let CheckedType::Nominal(id) = state {
                let module = self.types.nominal_module(id);
                module.is_some() && module == check_context.writing_module
            } else {
                false
            };
            local.read_only_state = if read_only {
                Some(super::super::StateRestriction::SharedRead)
            } else if settles && !declared_here {
                Some(super::super::StateRestriction::ExternalSettling)
            } else {
                None
            };
            local.handle_watch.clone_from(&watch);
            watches.push(watch);
            if let Some(reference) = block_bindings
                .get_mut(&declaration.id())
                .and_then(|l| l.reference.as_mut())
            {
                reference.anchors = Places::default();
                self.body.record_reference(binding, reference);
            }
            let invariants = self.carried_invariants(state);
            let node_path = self.types.declarations.tree.path(*place)?.clone();
            let ledger_site = self
                .types
                .declarations
                .lock_ledger_site(declaration.origin().coordinate());
            if let Some(ledger_site) = ledger_site {
                self.types
                    .declarations
                    .target_ledger_sources
                    .borrow_mut()
                    .insert(node_path.clone(), ledger_site);
            }
            targets.push(CheckedTarget {
                lock_order: self.types.atomic_type_order(state)?,
                node_path,
                ledger_name: declaration.spelling().to_owned(),
                ledger_state: self.types.checked_type_name(state)?,
                binding,
                handle: Box::new(target.expression),
                kept_by_place: false,
                state,
                reads: false,
                invariants,
                rebound: None,
                parts: None,
            });
            statement_roots.push(declaration.id());
        }
        // Pairwise root relation, never a transitive class [SHARE-2].
        for (declaration, target) in declarations.iter().zip(&targets) {
            let mut aliases = Vec::new();
            for other in &targets {
                if self.types.types_unify(target.state, other.state)? {
                    aliases.push(other.binding);
                }
            }
            let reference = block_bindings
                .get_mut(&declaration.id())
                .and_then(|l| l.reference.as_mut())
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            reference.paths = reference.paths.with_aliases(&aliases);
            self.body.reference_origins[target.binding.0 as usize] = Places::default();
            self.body.record_reference(target.binding, reference);
        }
        // Each target's aliases as the header relates them: a body that
        // rebinds a target's reference leaves the writes it made through the
        // target's root that target's writes.
        let header_aliases = targets
            .iter()
            .map(|target| {
                targets_alias_declarations(&declarations, &block_bindings, target.binding)
            })
            .collect::<Vec<_>>();
        self.body.atomic_depth += 1;
        let first_write = self.body.atomic_writes.len();
        let keys = state_parts::watch_keys(&mut block_bindings);
        let checked = self.check_atomic_parts(context, node, &mut block_bindings, counters, scope);
        self.body.atomic_depth -= 1;
        let (mut guard, mut checked) = checked?;
        let writes = self.body.atomic_writes.split_off(first_write);
        let keys = state_parts::unchanged_keys(keys, &checked.statements, &mut block_bindings);
        let named_bindings = self.atomic_part_mentions(node)?;
        for ((((target, place), aliases), declaration), watch) in targets
            .iter_mut()
            .zip(&places)
            .zip(&header_aliases)
            .zip(&declarations)
            .zip(&watches)
        {
            // No event the guard and block were checked with may have
            // written, moved or released the handle place, on any path
            // through them. A handle to a linear state ends only in a
            // `shared_close`, a waiting call no block contains, so every
            // handle the block may move away still names the object when the
            // statement completes [SHARE-1, PROV-6].
            target.kept_by_place = watch.as_ref().is_some_and(|watch| !watch.disturbed())
                || matches!(
                    self.types.linearity_class(check_context, target.state)?,
                    super::super::linearity::LinearityClass::Linear
                );
            if !named_bindings.contains(&declaration.id()) {
                return self.types.declarations.issue_node(
                    SemanticRule::Share2,
                    *place,
                    SemanticIssueKind::AtomicBindingUnused {
                        binding: counters.binding_names[target.binding.0 as usize].clone(),
                        mechanical_fix: SHARE2_USE_THE_BINDING,
                    },
                );
            }
            target.reads = !checked
                .effects
                .writes
                .iter()
                .chain(guard.iter().flat_map(|g| g.1.writes.iter()))
                .any(|(root, _)| aliases.contains(root));
            // [REL-3, STATE-1] once a `set` of the block, reachable or not, rebinds the binding, a place written
            // through it names its new target and no term of the block names
            // the state, so the state's invariants are unproved where the
            // block leaves it.
            target.rebound =
                crate::semantic::model::first_rebinding(&checked.statements, target.binding)
                    .cloned();
            let effects = std::iter::once(&checked.effects).chain(guard.iter().map(|g| &g.1));
            target.parts = Some(Box::new(self.state_parts(
                target,
                declaration.id(),
                &checked.statements,
                &writes,
                effects,
                keys.clone(),
            )?));
        }
        for set in std::iter::once(&mut checked.effects).chain(guard.iter_mut().map(|g| &mut g.1)) {
            set.reads
                .retain(|(root, _)| !statement_roots.contains(root));
            set.writes
                .retain(|(root, _)| !statement_roots.contains(root));
        }
        if let Some(g) = &guard {
            effects = effects.union(g.1.clone());
        }
        effects = effects.union(checked.effects);
        let leaving = Checker::bindings_leaving_scope(&block_bindings, &base_keys);
        Checker::invalidate_control_exits(
            &mut block_bindings,
            &mut checked.give_states,
            &mut checked.loop_transfers,
            scope.give_context,
            &leaving,
        );
        let fallthrough_drops = if checked.can_continue {
            self.types
                .live_affine_drops(check_context, &block_bindings, &preserved, node)?
        } else {
            Vec::new()
        };
        if checked.can_continue {
            self.types.declarations.join_states(
                &base_keys,
                std::slice::from_ref(&block_bindings),
                &["the atomic block".to_owned()],
                node,
                bindings,
            )?;
        }
        Ok(StatementResult {
            statement: CheckedStatement::Atomic {
                node_path,
                targets,
                guard: guard.map(|g| Box::new(g.0)),
                body: checked.statements,
                fallthrough_drops,
                continues: checked.can_continue,
            },
            can_continue: checked.can_continue,
            effects,
            all_paths_deliver: !checked.can_continue && checked.all_paths_deliver,
            direct_give: false,
            give_states: checked.give_states,
            loop_transfers: checked.loop_transfers,
        })
    }
    /// The state type of the handle place a borrow names, and whether the
    /// handle is a `SharedRead`, when the place has type `Shared<T>` or
    /// `SharedRead<T>` [SHARE-1].
    fn shared_handle_state(
        &self,
        borrow: &TypedExpression,
    ) -> Result<Option<(CheckedType, bool)>, CheckStop> {
        if borrow.mode != CheckedMode::Reference {
            return Ok(None);
        }
        self.shared_handle_type(borrow.expression.ty())
    }
    /// The state type and `SharedRead`-ness of a handle type `Shared<T>` or
    /// `SharedRead<T>` [SHARE-1], and `None` for any other type.
    fn shared_handle_type(
        &self,
        ty: CheckedType,
    ) -> Result<Option<(CheckedType, bool)>, CheckStop> {
        let CheckedType::Nominal(nominal) = ty else {
            return Ok(None);
        };
        if self.types.is_decision_cell(nominal)? {
            return Ok(None);
        }
        let CheckedNominalKind::Shared {
            state,
            shape: CheckedShared::Object,
        } = self.types.nominal(nominal)?.kind
        else {
            return Ok(None);
        };
        let read_only = self.types.source_nominal_instances[nominal.0 as usize]
            .as_ref()
            .is_some_and(|(template, _)| {
                self.types.nominal_templates[*template].name == "SharedRead"
            });
        Ok(Some((state, read_only)))
    }
    fn bind_atomic_reference(
        &mut self,
        counters: &mut ControlCounters<'_>,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        declaration: &crate::DeclarationRecord,
        referent: CheckedType,
        loop_depth: usize,
    ) -> Result<BindingId, CheckStop> {
        let binding = Checker::allocate_binding(counters.next_binding)?;
        counters
            .binding_names
            .push(declaration.spelling().to_owned());
        let reference = ReferenceInfo::formed(
            ReferenceKind::Single,
            self.types.places.one(&ResolvedPlace::binding(binding)),
            None,
        );
        self.body.record_reference(binding, &reference);
        self.body.note_anchor(binding, declaration.id());
        bindings.insert(
            declaration.id(),
            LocalBinding {
                binding,
                declaration: declaration.id(),
                mode: CheckedMode::Reference,
                ty: referent,
                live: true,
                loop_depth,
                compiler_updated: false,
                read_only_state: None,
                reference: Some(reference),
                refinement_witnesses: Vec::new(),
                handle_watch: None,
                call_value: false,
            },
        );
        Ok(binding)
    }
    /// Source mentions survive proof erasure and inactive generic range clauses.
    /// Only the guard and block count; the target declarations and places do not.
    fn atomic_part_mentions(&self, node: NodeId) -> Result<HashSet<DeclarationId>, CheckStop> {
        let declarations = &self.types.declarations;
        let parts = declarations
            .tree
            .children_with(node, Production::Expr)?
            .into_iter()
            .chain(declarations.tree.children_with(node, Production::Stmt)?);
        let mut named = HashSet::new();
        for part in parts {
            let prefix = declarations.tree.path(part)?.components();
            for usage in declarations.resolved.lexical_uses_under(prefix) {
                if let ResolvedTarget::Source { declaration, .. } = usage.target() {
                    named.insert(declaration);
                }
            }
        }
        Ok(named)
    }
    /// The guard and the block, checked with the binders in scope and inside
    /// the atomic statement, so a waiting call or another atomic statement in
    /// either is refused [SHARE-2].
    #[allow(clippy::type_complexity)]
    fn check_atomic_parts(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        counters: &mut ControlCounters<'_>,
        scope: ControlScope<'_>,
    ) -> Result<(Option<(CheckedExpression, EffectSet)>, super::BlockResult), CheckStop> {
        let guard = match self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::Expr)?
        {
            Some(expression_node) => {
                let condition =
                    self.check_condition(context, expression_node, bindings, scope.loops.len())?;
                if self.guard_has_decision_cell(&condition.expression)? {
                    return self.types.declarations.issue_node(
                        SemanticRule::Share2,
                        expression_node,
                        SemanticIssueKind::AtomicGuardDecisionCell {
                            mechanical_fix: "read or claim the decision cell in the atomic body; use ordinary shared state for a waiting guard dependency",
                        },
                    );
                }
                if let Some((call, handle)) =
                    self.guard_self_changing_part(&condition.expression)?
                {
                    let call = self
                        .types
                        .declarations
                        .tree
                        .node_with_path(&call)
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                    return self.types.declarations.issue_node(
                        SemanticRule::Share2,
                        call,
                        SemanticIssueKind::AtomicGuardReadsSelfChanging {
                            handle,
                            mechanical_fix: SHARE2_WAIT_FOR_THE_TIME_OUTSIDE_THE_GUARD,
                        },
                    );
                }
                if self.guard_writes(&condition.expression) {
                    return self.types.declarations.issue_node(
                        SemanticRule::Share2,
                        expression_node,
                        SemanticIssueKind::AtomicGuardWrites {
                            mechanical_fix: SHARE2_READ_ONLY_GUARD,
                        },
                    );
                }
                Some((condition.expression, condition.effects))
            }
            None => None,
        };
        let statements = self
            .types
            .declarations
            .tree
            .children_with(node, Production::Stmt)?;
        let block = self.check_block(context, &statements, bindings, counters, scope)?;
        Ok((guard, block))
    }

    /// [SHARE-2, PRE-2] the call of a guard whose row reads or writes a path
    /// whose type is or has a self-changing host handle part, with that part.
    /// A guard's `expr` holds at most one call, whose arguments are atoms
    /// [GRAM-5, GRAM-9], so the walk finds at most that call and the site is
    /// unique. A row path is rooted at one of the
    /// callee's reference parameters, so its type is the one the caller's
    /// projected path has [EFF-5]; a formal's row is rebased to the selected
    /// callee's parameters [FN-4].
    fn guard_self_changing_part(
        &self,
        expression: &CheckedExpression,
    ) -> Result<Option<(crate::NodePath, String)>, CheckStop> {
        for child in expression_children(expression) {
            if let Some(found) = self.guard_self_changing_part(child)? {
                return Ok(Some(found));
            }
        }
        let CheckedExpression::UserCall {
            function,
            formal_effects,
            call,
            ..
        } = expression
        else {
            return Ok(None);
        };
        let signature = self
            .types
            .signatures
            .get(function.0 as usize)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let paths: Vec<&CheckedStatePath> = match formal_effects {
            Some(effects) => effects.reads.iter().chain(&effects.writes).collect(),
            None => signature
                .declared_effects
                .reads
                .iter()
                .chain(&signature.declared_effects.writes)
                .collect(),
        };
        for path in paths {
            let ty = match self.types.effect_path_selected(path, signature)? {
                SelectedPlaceType::Value(ty) | SelectedPlaceType::Range(ty) => ty,
                SelectedPlaceType::UnresolvedWindowElement => continue,
            };
            if let Some(handle) = self.types.first_self_changing_part(ty)? {
                return Ok(Some((call.clone(), handle)));
            }
        }
        Ok(None)
    }

    /// [SHARE-2, PAR-1] whether a guard's footprint writes a path: a call in
    /// it whose row writes, or which consumes an argument's place.
    fn guard_writes(&self, expression: &CheckedExpression) -> bool {
        if let CheckedExpression::UserCall {
            function,
            formal_effects,
            arguments,
            ..
        } = expression
        {
            let declared = formal_effects
                .as_ref()
                .map(|effects| !effects.writes.is_empty())
                .or_else(|| {
                    self.types
                        .signatures
                        .get(function.0 as usize)
                        .map(|signature| !signature.declared_effects.writes.is_empty())
                })
                .unwrap_or(true);
            let consumes = arguments.iter().any(|argument| {
                matches!(
                    argument,
                    CheckedExpression::Binding {
                        consume_root: true,
                        ..
                    } | CheckedExpression::Project {
                        consume_root: true,
                        ..
                    } | CheckedExpression::BoxTake { .. }
                )
            });
            if declared || consumes {
                return true;
            }
        }
        expression_children(expression)
            .into_iter()
            .any(|child| self.guard_writes(child))
    }

    fn guard_has_decision_cell(&self, expression: &CheckedExpression) -> Result<bool, CheckStop> {
        if let CheckedExpression::UserCall { function, .. } = expression
            && self.types.decision_cell_boundary(*function)?
        {
            return Ok(true);
        }
        for child in expression_children(expression) {
            if self.guard_has_decision_cell(child)? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

fn targets_alias_declarations(
    declarations: &[&crate::DeclarationRecord],
    bindings: &HashMap<DeclarationId, LocalBinding>,
    binding: BindingId,
) -> Vec<DeclarationId> {
    let aliases = declarations
        .iter()
        .filter_map(|d| bindings.get(&d.id()))
        .find(|l| l.binding == binding)
        .and_then(|l| l.reference.as_ref())
        .and_then(|r| r.paths.leading())
        .map(|place| place.atomic_aliases)
        .unwrap_or_default();
    declarations
        .iter()
        .filter(|d| {
            bindings
                .get(&d.id())
                .is_some_and(|l| aliases.contains(&l.binding))
        })
        .map(|d| d.id())
        .collect()
}
