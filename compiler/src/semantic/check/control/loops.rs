use crate::semantic::check::CheckContext;
use crate::semantic::check::FunctionContext;
use crate::semantic::check::TypeContext;
use crate::semantic::check::{BodyChecker, DeclarationInventory};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::semantic::tree::ConditionalAlternative;
use crate::syntax::NodeId;
use crate::{
    DeclarationClass, DeclarationId, DeclarationRole, LexicalUseRole, Production, ResolvedTarget,
    SemanticCompilerFailure, SemanticIssueKind, SemanticRule, UnsupportedSemanticFeature,
};

use super::super::super::model::{
    BindingId, CheckedExpression, CheckedLoopId, CheckedLoopInvariant, CheckedMode,
    CheckedStatement, CheckedType, IntegerType,
};
use super::super::super::places::{CaptureId, PlaceStep};
use super::super::references::{
    InvalidationEvent, LoopReferenceToken, ReferenceValidity, RequiredReferent,
};
use super::super::super::kernel::relation::recording::Site;
use super::super::relation_shadow::{Decided, Judged, RelationSite, Shadow, range_formed, recorded};
use super::super::separations::Preservation;
use super::super::{CheckStop, Checker, EffectSet, LocalBinding, TypedExpression};
use super::proofs::AffineProofOwner;
use super::{ControlCounters, ControlScope, StatementResult};

#[derive(Clone)]
pub(in crate::semantic::check) struct LoopContext {
    pub(super) id: CheckedLoopId,
    pub(super) reference_rebindings: HashSet<NodeId>,
    label_declaration: Option<DeclarationId>,
    preserved: HashSet<DeclarationId>,
}

/// The holders a loop's continuing paths may rebind, and the rebindings whose
/// value reaches its next header.
struct ReferenceRebindings {
    holders: HashSet<DeclarationId>,
    sites: HashSet<NodeId>,
}

/// Source control graph used before binding allocation. Reverse reachability
/// finds continuing rebindings without enumerating iteration or branch paths.
#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum ReferenceFlowPoint {
    Statement(NodeId),
    Header(NodeId),
}

struct ReferenceLoopTarget {
    label: Option<DeclarationId>,
    header: ReferenceFlowPoint,
    exit: Option<ReferenceFlowPoint>,
}

#[derive(Default)]
struct ReferenceRebindingGraph {
    predecessors: HashMap<ReferenceFlowPoint, Vec<ReferenceFlowPoint>>,
    loops: Vec<ReferenceLoopTarget>,
    gives: Vec<Option<ReferenceFlowPoint>>,
    sets: Vec<NodeId>,
}

impl ReferenceRebindingGraph {
    fn edge(&mut self, from: ReferenceFlowPoint, to: Option<ReferenceFlowPoint>) {
        if let Some(to) = to {
            self.predecessors.entry(to).or_default().push(from);
        }
    }

    /// The points with a path to `header` that passes no point `stops` holds
    /// of; a point it holds of is reached itself.
    fn reaching(
        &self,
        header: ReferenceFlowPoint,
        stops: impl Fn(&ReferenceFlowPoint) -> bool,
    ) -> HashSet<ReferenceFlowPoint> {
        let mut reaching = HashSet::new();
        let mut pending = vec![header];
        while let Some(point) = pending.pop() {
            if reaching.insert(point) && !stops(&point) {
                pending.extend(self.predecessors.get(&point).into_iter().flatten());
            }
        }
        reaching
    }
}

pub(in crate::semantic::check) struct LoopTransferState {
    is_continue: bool,
    target: CheckedLoopId,
    bindings: HashMap<DeclarationId, LocalBinding>,
}

#[derive(Clone)]
struct LoopReferenceEquation {
    declaration: DeclarationId,
    token: LoopReferenceToken,
    entry_validity: ReferenceValidity,
    entry_dependencies: Vec<LoopReferenceToken>,
    entry_preservations: Vec<Rc<Preservation>>,
}

/// The header [`Checker::enter_loop_reference_header`] forms: its reference
/// equations, each index capture a header reference still spells with its
/// binding, and each parameter still holding its call value there, which
/// [`BodyChecker::record_backedge_supersedes`] reads.
struct LoopReferenceHeader {
    equations: Vec<LoopReferenceEquation>,
    spelled: HashSet<(CaptureId, crate::semantic::places::CapturedTerm)>,
    call_values: HashSet<BindingId>,
}

#[derive(Clone)]
struct LoopReferenceResolution {
    invalid: Option<InvalidationEvent>,
    dependencies: Vec<LoopReferenceToken>,
    preservations: Vec<Rc<Preservation>>,
}

impl<'unit> Checker<'_, 'unit> {
    fn loop_binding_agrees(entry: Option<&LocalBinding>, backedge: Option<&LocalBinding>) -> bool {
        match (entry, backedge) {
            (Some(entry), Some(backedge)) => entry.loop_agrees_with(backedge),
            (None, None) => true,
            _ => false,
        }
    }

    /// Forms the one finite abstract header used to check every iteration.
    /// Every outer reference gets an owner-tagged validity variable. Only a
    /// holder a continuing source `set` may rebind loses capture precision
    /// and receives the current finite path summary [REF-1].
    fn enter_loop_reference_header(
        &mut self,
        check_context: &CheckContext<'_>,
        id: CheckedLoopId,
        rebound: &HashSet<DeclarationId>,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
    ) -> Result<LoopReferenceHeader, CheckStop> {
        if let Some(killed) = self.body.loop_invalidated_refinements.get(&id) {
            for local in bindings.values_mut() {
                for witness in &mut local.refinement_witnesses {
                    if let Some(recorded) = killed
                        .iter()
                        .find(|recorded| recorded.same_occurrence(witness))
                    {
                        witness.meet(Some(recorded));
                    }
                }
            }
        }
        let mut declarations = bindings.keys().copied().collect::<Vec<_>>();
        declarations.sort_by_key(|declaration| declaration.index());
        let mut equations = Vec::new();
        for declaration in declarations {
            let local = bindings
                .get_mut(&declaration)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            let Some(reference) = local.reference.as_mut() else {
                continue;
            };
            let token = LoopReferenceToken {
                loop_id: id,
                owner: local.binding,
            };
            equations.push(LoopReferenceEquation {
                declaration,
                token,
                entry_validity: reference.validity.clone(),
                entry_dependencies: reference.loop_dependencies().to_vec(),
                entry_preservations: reference.preservations.clone(),
            });
            let rebound = rebound.contains(&declaration);
            reference.enter_loop_header(token, rebound);
            if rebound {
                let ty = local.ty;
                let entering = reference.clone();
                let (described, anchors) = self.enter_loop_reference_summary(
                    check_context,
                    token,
                    ty,
                    &entering,
                    bindings,
                )?;
                let reference = bindings
                    .get_mut(&declaration)
                    .and_then(|local| local.reference.as_mut())
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                reference.paths = described;
                reference.anchors = anchors;
                self.body.record_reference(token.owner, reference);
            }
        }
        // [REF-1] a write the backedge carries reaches this header again, so
        // every iteration's header holds the indices captured from a binding
        // the backedge wrote as superseded, not only the iterations after the
        // write, and [EFF-1] a parameter the backedge wrote holds no call
        // value there. [`BodyChecker::record_backedge_supersedes`] finds those
        // bindings.
        let superseded = self
            .body
            .loop_superseded_bindings
            .get(&id)
            .cloned()
            .unwrap_or_default();
        let terms = superseded
            .iter()
            .map(|term| (None, *term))
            .collect::<Vec<_>>();
        let mut spelled = HashSet::new();
        for reference in bindings
            .values_mut()
            .filter_map(|local| local.reference.as_mut())
        {
            for places in [&mut reference.paths, &mut reference.anchors] {
                *places = places.superseding(&terms);
                spelled.extend(
                    places
                        .steps()
                        .into_iter()
                        .filter_map(PlaceStep::spelled_index),
                );
            }
        }
        for local in bindings.values_mut() {
            if superseded.contains(&crate::semantic::places::CapturedTerm::Binding(
                local.binding,
            )) || local.mode.is_reference()
            {
                local.call_value = false;
            }
        }
        let call_values = bindings
            .values()
            .filter(|local| local.call_value)
            .map(|local| local.binding)
            .collect();
        Ok(LoopReferenceHeader {
            equations,
            spelled,
            call_values,
        })
    }

    /// Solves the positive, conjunction-only validity equations for one loop
    /// simultaneously. Invalidity propagates through every local dependency;
    /// a valid local SCC collapses to the finite set of still-open outer-loop
    /// dependencies it reaches. There is no iteration budget: each pass
    /// removes a local possibility or adds one finite dependency.
    fn loop_reference_resolutions(
        equations: &[LoopReferenceEquation],
        backedges: &[&HashMap<DeclarationId, LocalBinding>],
    ) -> Result<HashMap<LoopReferenceToken, LoopReferenceResolution>, CheckStop> {
        let local = equations
            .iter()
            .map(|equation| equation.token)
            .collect::<HashSet<_>>();
        let mut results = HashMap::new();
        let mut local_dependencies: HashMap<LoopReferenceToken, Vec<LoopReferenceToken>> =
            HashMap::new();
        for equation in equations {
            let mut invalid = match &equation.entry_validity {
                ReferenceValidity::Valid => None,
                ReferenceValidity::Invalid(event) => Some(event.clone()),
            };
            let mut dependencies = equation.entry_dependencies.clone();
            let mut preservations = equation.entry_preservations.clone();
            for backedge in backedges {
                let reference = backedge
                    .get(&equation.declaration)
                    .and_then(|binding| binding.reference.as_ref())
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                if invalid.is_none()
                    && let ReferenceValidity::Invalid(event) = &reference.validity
                {
                    invalid = Some(event.clone());
                }
                for preservation in &reference.preservations {
                    if !preservations.contains(preservation) {
                        preservations.push(preservation.clone());
                    }
                }
                for dependency in reference.loop_dependencies() {
                    if !dependencies.contains(dependency) {
                        dependencies.push(*dependency);
                    }
                }
            }
            let (inside, outside): (Vec<_>, Vec<_>) = dependencies
                .into_iter()
                .partition(|dependency| local.contains(dependency));
            local_dependencies.insert(equation.token, inside);
            results.insert(
                equation.token,
                LoopReferenceResolution {
                    invalid,
                    dependencies: outside,
                    preservations,
                },
            );
        }

        loop {
            let mut changed = false;
            for equation in equations {
                if results
                    .get(&equation.token)
                    .is_some_and(|result| result.invalid.is_some())
                {
                    continue;
                }
                let invalid = local_dependencies
                    .get(&equation.token)
                    .into_iter()
                    .flatten()
                    .find_map(|dependency| {
                        results
                            .get(dependency)
                            .and_then(|result| result.invalid.clone())
                    });
                if let Some(event) = invalid {
                    results
                        .get_mut(&equation.token)
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?
                        .invalid = Some(event);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        loop {
            let mut changed = false;
            for equation in equations {
                if results
                    .get(&equation.token)
                    .is_some_and(|result| result.invalid.is_some())
                {
                    continue;
                }
                let inherited = local_dependencies
                    .get(&equation.token)
                    .into_iter()
                    .flatten()
                    .flat_map(|dependency| {
                        results
                            .get(dependency)
                            .into_iter()
                            .flat_map(|result| result.dependencies.iter().copied())
                    })
                    .collect::<Vec<_>>();
                let inherited_preservations = local_dependencies
                    .get(&equation.token)
                    .into_iter()
                    .flatten()
                    .flat_map(|dependency| {
                        results
                            .get(dependency)
                            .into_iter()
                            .flat_map(|result| result.preservations.iter().cloned())
                    })
                    .collect::<Vec<_>>();
                let result = results
                    .get_mut(&equation.token)
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                for preservation in inherited_preservations {
                    if !result.preservations.contains(&preservation) {
                        result.preservations.push(preservation);
                        changed = true;
                    }
                }
                for dependency in inherited {
                    if !result.dependencies.contains(&dependency) {
                        result.dependencies.push(dependency);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        Ok(results)
    }

    fn resolve_reference_info(
        reference: &mut super::super::references::ReferenceInfo,
        resolutions: &HashMap<LoopReferenceToken, LoopReferenceResolution>,
    ) {
        let mut tokens = resolutions.keys().copied().collect::<Vec<_>>();
        tokens.sort_unstable();
        for token in tokens {
            let Some(resolution) = resolutions.get(&token) else {
                continue;
            };
            match &resolution.invalid {
                Some(event) => reference.resolve_loop_dependency(token, Err(event)),
                None => reference.resolve_loop_dependency(
                    token,
                    Ok((&resolution.dependencies, &resolution.preservations)),
                ),
            }
        }
    }

    fn resolve_loop_binding_state(
        state: &mut HashMap<DeclarationId, LocalBinding>,
        resolutions: &HashMap<LoopReferenceToken, LoopReferenceResolution>,
    ) {
        for binding in state.values_mut() {
            if let Some(reference) = &mut binding.reference {
                Checker::resolve_reference_info(reference, resolutions);
            }
        }
    }

    /// Eliminates this loop's header variables from every validity use made
    /// while checking its body. A use whose equation is invalid becomes the
    /// ordinary [REF-2] rejection; a use that still depends on an enclosing
    /// loop remains deferred to that loop. The complete resolution is
    /// installed before any checked function can be published.
    fn resolve_deferred_loop_reference_uses(
        &mut self,
        resolutions: &HashMap<LoopReferenceToken, LoopReferenceResolution>,
    ) -> Result<(), CheckStop> {
        let pending = std::mem::take(&mut self.body.deferred_loop_reference_uses);
        let mut remaining = Vec::with_capacity(pending.len());
        let mut first_invalid = None;
        for mut deferred in pending {
            let mut dependencies = Vec::new();
            let mut invalid = None;
            for dependency in deferred.dependencies {
                let Some(resolution) = resolutions.get(&dependency) else {
                    if !dependencies.contains(&dependency) {
                        dependencies.push(dependency);
                    }
                    continue;
                };
                if let Some(event) = &resolution.invalid {
                    invalid.get_or_insert_with(|| event.clone());
                } else {
                    for preservation in &resolution.preservations {
                        if !deferred.preservations.contains(preservation) {
                            deferred.preservations.push(preservation.clone());
                        }
                    }
                    for inherited in &resolution.dependencies {
                        if !dependencies.contains(inherited) {
                            dependencies.push(*inherited);
                        }
                    }
                }
            }
            dependencies.sort_unstable();
            if let Some(event) = invalid {
                first_invalid.get_or_insert((deferred.node, deferred.declaration, event));
            } else if !dependencies.is_empty() {
                deferred.dependencies = dependencies;
                remaining.push(deferred);
            } else {
                self.demand_reference_preservations(
                    deferred.node,
                    deferred.declaration,
                    &deferred.preservations,
                )?;
            }
        }
        self.body.deferred_loop_reference_uses = remaining;
        let Some((node, declaration, event)) = first_invalid else {
            return Ok(());
        };
        self.types.declarations.issue_node(
            SemanticRule::Ref2,
            node,
            SemanticIssueKind::InvalidReferenceUse {
                binder: self.types.declarations.declaration_spelling(declaration)?,
                event: event.phrase(),
                mechanical_fix: super::super::references::REF2_FORM_AGAIN.to_owned(),
            },
        )
    }

    /// [RANGE-1] a header invariant written as a range clause is a range
    /// fact of its loop; every other one is an [INV-1] relation.
    fn split_range_invariants(
        &mut self,
        context: FunctionContext<'_, '_>,
        nodes: Vec<NodeId>,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<
        (
            Vec<NodeId>,
            crate::semantic::range_facts::CheckedRangeLoop,
        ),
        CheckStop,
    > {
        let mut affine = Vec::with_capacity(nodes.len());
        let mut ranges = crate::semantic::range_facts::CheckedRangeLoop::default();
        for invariant in nodes {
            match self
                .types
                .declarations
                .tree
                .first_child_with(invariant, Production::RangeClause)?
            {
                Some(clause) => {
                    let shadow = self.shadow_relation(
                        RelationSite {
                            site: Site::HeaderInvariant,
                            check_context: context.check_context,
                            function: Some(context.function),
                            bindings: Some(bindings),
                            iterations: None,
                            binder: None,
                        },
                        clause,
                    );
                    let formed = self.check_range_clause(context, clause, bindings);
                    let (shadow, formed) = range_formed(shadow, formed);
                    match self.header_outcome(context, clause, bindings, shadow, formed, &mut ranges)? {
                        Decided::Active(clause) => ranges.invariants.extend(clause),
                        Decided::Moves(_) | Decided::Inactive(_) => self.leave_range_fact(clause)?,
                    }
                }
                None => affine.push(invariant),
            }
        }
        Ok((affine, ranges))
    }

    /// [`Checker::decided`] for the header invariant at `node`: one the new
    /// checker decides joins `ranges`, and one that states nothing at this
    /// instance [REL-3] leaves the unit's contract table.
    fn header_outcome<T>(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        shadow: Option<Shadow>,
        active: Result<T, CheckStop>,
        ranges: &mut crate::semantic::range_facts::CheckedRangeLoop,
    ) -> Result<Decided<T>, CheckStop> {
        let judged = Judged {
            check_context: context.check_context,
            bindings: Some(bindings),
            node,
            postcondition: None,
        };
        let decided = self.decided(judged, shadow, active)?;
        let path = self.types.declarations.tree.path(node)?.clone();
        let place = crate::semantic::RelationPlace::LoopHeaderInvariant;
        match &decided {
            Decided::Active(_) => {}
            Decided::Inactive(_) => self.deactivate(context.function.id, place, &path),
            Decided::Moves(stop) => {
                let clause = self.moved_clause(context.function.id, place, &path, (stop.clone(), false))?;
                self.body.moved_invariants.push(clause);
                ranges.moved.push(path);
            }
        }
        Ok(decided)
    }

    fn form_loop_invariants(
        &mut self,
        context: FunctionContext<'_, '_>,
        nodes: Vec<NodeId>,
        (loop_id, loop_depth): (CheckedLoopId, usize),
        bindings: &HashMap<DeclarationId, LocalBinding>,
        allowed_values: &HashSet<DeclarationId>,
        ranges: &mut crate::semantic::range_facts::CheckedRangeLoop,
    ) -> Result<Vec<CheckedLoopInvariant>, CheckStop> {
        let mut names = HashSet::new();
        let mut invariants = Vec::with_capacity(nodes.len());
        for node in nodes {
            let shadow = self.shadow_relation(
                RelationSite {
                    site: Site::HeaderInvariant,
                    check_context: context.check_context,
                    function: Some(context.function),
                    bindings: Some(bindings),
                    iterations: None,
                    binder: None,
                },
                node,
            );
            let (declaration, name) = match self.loop_invariant_name(node, &mut names) {
                Ok(named) => named,
                Err(stop) => return recorded(shadow, Err(stop)),
            };
            let formed = self.check_ordered_affine_relation(
                context,
                node,
                bindings,
                allowed_values,
                loop_depth,
                AffineProofOwner::InvariantTarget,
            );
            let relation = match self.header_outcome(context, node, bindings, shadow, formed, ranges)? {
                Decided::Active(relation) => relation,
                Decided::Moves(_) => {
                    self.body.computed_invariants.insert(declaration);
                    continue;
                }
                Decided::Inactive(_) => {
                    self.body.inactive_invariants.insert(declaration);
                    continue;
                }
            };
            if relation.reads_a_computed_place() {
                // Only the draft's checker has a value for such a measure.
                if self.types.declarations.rule_set() == crate::RuleSet::Active {
                    return self
                        .types
                        .declarations
                        .unsupported(crate::UnsupportedSemanticFeature::CompositeValues, node);
                }
                self.body.computed_invariants.insert(declaration);
            }
            invariants.push(CheckedLoopInvariant {
                loop_id,
                declaration,
                name,
                relation,
            });
        }
        Ok(invariants)
    }

    pub(super) fn check_counted_range(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        counters: &mut ControlCounters<'_>,
        scope: ControlScope<'_>,
    ) -> Result<StatementResult, CheckStop> {
        let FunctionContext { check_context, .. } = context;
        let binding_node = self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::ForBinding)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        let endpoints = self
            .types
            .declarations
            .tree
            .children_with(binding_node, Production::Atom)?;
        let [lower_node, upper_node] = endpoints.as_slice() else {
            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
        };

        // [FN-1] endpoint evaluation is source ordered and happens before the
        // counted binder exists. Each check can therefore observe only the
        // preceding endpoint's ordinary ownership/effect consequences.
        let lower =
            self.check_counted_endpoint(context, *lower_node, bindings, scope.loops.len())?;
        let upper =
            self.check_counted_endpoint(context, *upper_node, bindings, scope.loops.len())?;
        let effects = lower.effects.union(upper.effects);

        let label = self
            .types
            .declarations
            .optional_declaration_at(node, DeclarationRole::LoopLabel)?
            .map(crate::DeclarationRecord::id);
        let binder_declaration = self
            .types
            .declarations
            .declaration_at(binding_node, DeclarationRole::CountedBinder)?;
        let binder_declaration_id = binder_declaration.id();
        let id = Checker::allocate_loop(counters.next_loop)?;
        let binder = Checker::allocate_binding(counters.next_binding)?;
        counters
            .binding_names
            .push(binder_declaration.spelling().to_owned());

        let base_bindings = bindings.clone();
        let base_keys = base_bindings.keys().copied().collect::<Vec<_>>();
        let preserved = base_keys.iter().copied().collect::<HashSet<_>>();
        let invariant_nodes = self
            .types
            .declarations
            .tree
            .children_with(node, Production::HeaderInvariant)?;
        let executable_statements = self
            .types
            .declarations
            .tree
            .children_with(node, Production::Stmt)?;
        let rebound = self.types.declarations.continuing_reference_rebindings(
            check_context,
            node,
            &executable_statements,
            &base_bindings,
        )?;
        let mut header_bindings = base_bindings.clone();
        let LoopReferenceHeader {
            equations: reference_equations,
            spelled: header_spelled,
            call_values: header_call_values,
        } = self.enter_loop_reference_header(
            check_context,
            id,
            &rebound.holders,
            &mut header_bindings,
        )?;
        if header_bindings
            .insert(
                binder_declaration_id,
                LocalBinding {
                    binding: binder,
                    declaration: binder_declaration_id,
                    mode: CheckedMode::Own,
                    ty: CheckedType::Integer(IntegerType::U64),
                    live: true,
                    loop_depth: scope.loops.len() + 1,
                    compiler_updated: true,
                    read_only_state: false,
                    reference: None,
                    refinement_witnesses: Vec::new(),
                    handle_watch: None,
                    call_value: false,
                },
            )
            .is_some()
        {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        }
        let mut body_bindings = header_bindings.clone();
        let header_keys = header_bindings.keys().copied().collect::<Vec<_>>();
        let header_preserved = header_keys.iter().copied().collect::<HashSet<_>>();
        let mut nested_loops = scope.loops.to_vec();
        nested_loops.push(LoopContext {
            id,
            reference_rebindings: rebound.sites,
            label_declaration: label,
            preserved: preserved.clone(),
        });

        let allowed_invariant_values = header_keys.iter().copied().collect::<HashSet<_>>();
        let (affine_nodes, mut ranges) =
            self.split_range_invariants(context, invariant_nodes, &body_bindings)?;
        let invariants = self.form_loop_invariants(
            context,
            affine_nodes,
            (id, scope.loops.len()),
            &body_bindings,
            &allowed_invariant_values,
            &mut ranges,
        )?;
        // [RANGE-4] the certificate may use this function's range
        // requirements and the range invariants of every loop enclosing this
        // one; this loop's own hold at its headers, not where it begins.
        let apart = match self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::ApartClause)?
        {
            Some(apart) => {
                let mut facts = std::collections::HashMap::new();
                for clause in &self.body.range_facts.requirements {
                    facts.insert(clause.declaration, clause.binders.len());
                }
                for outer in scope.loops {
                    if let Some(entry) = self.body.range_facts.loops.get(&outer.id) {
                        for clause in &entry.invariants {
                            facts.insert(clause.declaration, clause.binders.len());
                        }
                    }
                }
                // Every step is kept before the active checker judges any,
                // since it stops at the first that fails.
                if self.keeps_contracts() || crate::semantic::kernel::certificate::recording::active() {
                    self.shadow_apart_certificate(context, apart, &body_bindings);
                }
                Some(self.check_apart_clause(context, apart, &body_bindings, &facts)?)
            }
            None => None,
        };
        ranges.apart = apart;
        if ranges.states_something() {
            self.body.range_facts.loops.insert(id, ranges);
        }
        let mut checked = self.check_block(
            context,
            &executable_statements,
            &mut body_bindings,
            counters,
            ControlScope {
                loops: &nested_loops,
                give_context: scope.give_context,
            },
        )?;
        if checked.can_continue {
            self.body.record_backedge_supersedes(
                id,
                &header_spelled,
                &header_call_values,
                &header_keys,
                &body_bindings,
            )?;
        }
        for edge in &checked.loop_transfers {
            if edge.target == id && edge.is_continue {
                self.body.record_backedge_supersedes(
                    id,
                    &header_spelled,
                    &header_call_values,
                    &header_keys,
                    &edge.bindings,
                )?;
            }
        }
        // [OWN-11, REF-2] the body is an ordinary block whose own bindings
        // begin and end with one iteration, so a reference whose path starts
        // at one of them is invalid on the backedge, before the carried-state
        // comparison, and on every edge leaving the body.
        let leaving = Checker::bindings_leaving_scope(&body_bindings, &header_keys);
        Checker::invalidate_references_leaving_scope(&mut body_bindings, &leaving);
        for state in &mut checked.give_states {
            Checker::invalidate_references_leaving_scope(state, &leaving);
        }
        for state in &mut checked.loop_transfers {
            state.invalidate_references_leaving_scope(&leaving);
        }
        if let Some(context) = scope.give_context
            && !checked.give_states.is_empty()
        {
            context.invalidate_reference_roots_leaving_scope(&leaving);
        }
        self.types.declarations.judge_backedge_liveness(
            node,
            &header_keys,
            &header_bindings,
            &body_bindings,
        )?;
        let mut backedges = checked
            .loop_transfers
            .iter()
            .filter(|edge| edge.target == id && edge.is_continue)
            .map(|edge| &edge.bindings)
            .collect::<Vec<_>>();
        if checked.can_continue {
            backedges.push(&body_bindings);
        }
        self.body
            .record_loop_refinement_backedges(id, &header_bindings, &backedges)?;
        if checked.can_continue
            && header_keys.iter().any(|key| {
                !Checker::loop_binding_agrees(header_bindings.get(key), body_bindings.get(key))
            })
        {
            return self
                .types
                .declarations
                .unsupported(UnsupportedSemanticFeature::OwnershipJoin, node);
        }

        for edge in &backedges {
            self.types.declarations.judge_backedge_liveness(
                node,
                &header_keys,
                &header_bindings,
                edge,
            )?;
            if header_keys
                .iter()
                .any(|key| !Checker::loop_binding_agrees(header_bindings.get(key), edge.get(key)))
            {
                return self
                    .types
                    .declarations
                    .unsupported(UnsupportedSemanticFeature::OwnershipJoin, node);
            }
        }
        let resolutions = Checker::loop_reference_resolutions(&reference_equations, &backedges)?;
        Checker::resolve_loop_binding_state(&mut body_bindings, &resolutions);
        for state in &mut checked.give_states {
            Checker::resolve_loop_binding_state(state, &resolutions);
        }
        for state in &mut checked.loop_transfers {
            Checker::resolve_loop_binding_state(&mut state.bindings, &resolutions);
        }
        if let Some(context) = scope.give_context
            && let Some(reference) = context.delivered_reference.borrow_mut().as_mut()
        {
            Checker::resolve_reference_info(reference, &resolutions);
        }
        self.resolve_deferred_loop_reference_uses(&resolutions)?;

        let backedge_drops = if checked.can_continue {
            self.types
                .live_affine_drops(check_context, &body_bindings, &header_preserved, node)?
        } else {
            Vec::new()
        };

        // Unlike an ordinary loop, exhaustion is an executable continuation
        // input even when no local break is written. Local breaks join it;
        // breaks targeting an enclosing loop keep escaping normally.
        let mut exhaustion_bindings = header_bindings;
        Checker::resolve_loop_binding_state(&mut exhaustion_bindings, &resolutions);
        let mut continuation_states = vec![exhaustion_bindings];
        let mut continuation_labels = vec!["the loop's exhausted edge".to_owned()];
        let mut escaping_loop_transfers = Vec::new();
        for state in checked.loop_transfers {
            if state.target == id && state.is_continue {
                continue;
            }
            if state.target == id {
                continuation_states.push(state.bindings);
                continuation_labels.push("a `break` edge of this loop".to_owned());
            } else {
                escaping_loop_transfers.push(state);
            }
        }
        self.types.declarations.join_states(
            &base_keys,
            &continuation_states,
            &continuation_labels,
            node,
            bindings,
        )?;

        Ok(StatementResult {
            statement: CheckedStatement::CountedRange {
                id,
                node_path: self.types.declarations.tree.path(node)?.clone(),
                binder,
                lower: lower.expression,
                upper: Box::new(upper.expression),
                invariants,
                body: checked.statements,
                backedge_drops,
            },
            can_continue: true,
            effects: effects.union(checked.effects),
            all_paths_deliver: false,
            direct_give: false,
            give_states: checked.give_states,
            loop_transfers: escaping_loop_transfers,
        })
    }

    /// The declaration and the name of the header invariant at `node`, which
    /// no other of its loop in `names` has.
    fn loop_invariant_name(
        &self,
        node: NodeId,
        names: &mut HashSet<String>,
    ) -> Result<(DeclarationId, String), CheckStop> {
        let declaration = self
            .types
            .declarations
            .declaration_at(node, DeclarationRole::Invariant)?;
        let identifiers = self.types.declarations.tree.direct_identifiers(node)?;
        let [name_token] = identifiers.as_slice() else {
            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
        };
        let name = std::str::from_utf8(self.types.declarations.tree.token_bytes(*name_token)?)
            .map_err(|_| SemanticCompilerFailure::InvalidSourceEncoding)?
            .to_owned();
        if !names.insert(name.clone()) {
            return self.types.declarations.invalid_invariant(
                node,
                "a loop contains two invariants with the same name",
                "give every invariant in this loop a distinct name",
            );
        }
        Ok((declaration.id(), name))
    }

    fn check_counted_endpoint(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
    ) -> Result<TypedExpression, CheckStop> {
        let FunctionContext { check_context, .. } = context;
        let required = CheckedType::Integer(IntegerType::U64);
        if self.types.direct_counted_endpoint_holder_requires_deref(
            check_context,
            node,
            bindings,
            required,
        )? {
            return self.types.declarations.issue_node(
                SemanticRule::Type7,
                node,
                SemanticIssueKind::MissingDereference {
                    mechanical_fix: "write `holder^`".to_owned(),
                },
            );
        }
        // TYPE-7 precedes the endpoint's TYPE-5 exact-value judgment. Use the
        // referent-inspection path so a reference holder reaches that
        // exclusive judgment. Owned operands retain OWN-1's spelling rule.
        let endpoint = self.check_inspected_atom(context, node, bindings, loop_depth)?;
        if self.types.reads_implicitly_through_holder(
            endpoint.reference_value,
            endpoint.expression.ty(),
            RequiredReferent::Exact(required),
        )? {
            return self.types.declarations.issue_node(
                SemanticRule::Type7,
                node,
                SemanticIssueKind::MissingDereference {
                    mechanical_fix: "write `holder^`".to_owned(),
                },
            );
        }
        if endpoint.mode != CheckedMode::Own || endpoint.expression.ty() != required {
            return self.types.declarations.issue_node(
                SemanticRule::Type5,
                node,
                SemanticIssueKind::type_mismatch(
                    format!("own {}", self.types.checked_type_name(required)?),
                    self.types
                        .checked_value_name(endpoint.mode, endpoint.expression.ty())?,
                ),
            );
        }
        // [GRAM-13] the draft's endpoint is any `u64` atom; ENT-2's terms are
        // the active rules' alone.
        if self.types.declarations.rule_set() == crate::RuleSet::Active
            && !self
                .types
                .counted_endpoint_is_term_or_constant(node, &endpoint.expression)?
        {
            // ENT-2 admits the endpoint, and the flow has no term for its
            // offset.
            if endpoint.expression.reads_an_admitted_place(&self.types.nominals) {
                return self
                    .types
                    .declarations
                    .unsupported(crate::UnsupportedSemanticFeature::CompositeValues, node);
            }
            return self.types.declarations.issue_node(
                SemanticRule::Ent2,
                node,
                SemanticIssueKind::InvalidCountedEndpoint {
                    mechanical_fix: "bind the computed u64 value with one preceding ordinary let and use that term as the endpoint",
                },
            );
        }
        Ok(endpoint)
    }

    pub(super) fn check_loop(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        counters: &mut ControlCounters<'_>,
        scope: ControlScope<'_>,
    ) -> Result<StatementResult, CheckStop> {
        let FunctionContext { check_context, .. } = context;
        let declaration = self
            .types
            .declarations
            .optional_declaration_at(node, DeclarationRole::LoopLabel)?
            .map(crate::DeclarationRecord::id);
        let id = Checker::allocate_loop(counters.next_loop)?;
        let base_bindings = bindings.clone();
        let base_keys = base_bindings.keys().copied().collect::<Vec<_>>();
        let preserved = base_keys.iter().copied().collect::<HashSet<_>>();
        let invariant_nodes = self
            .types
            .declarations
            .tree
            .children_with(node, Production::HeaderInvariant)?;
        let executable_statements = self
            .types
            .declarations
            .tree
            .children_with(node, Production::Stmt)?;
        let rebound = self.types.declarations.continuing_reference_rebindings(
            check_context,
            node,
            &executable_statements,
            &base_bindings,
        )?;
        let mut nested_loops = scope.loops.to_vec();
        nested_loops.push(LoopContext {
            id,
            reference_rebindings: rebound.sites,
            label_declaration: declaration,
            preserved: preserved.clone(),
        });
        let mut header_bindings = base_bindings.clone();
        let LoopReferenceHeader {
            equations: reference_equations,
            spelled: header_spelled,
            call_values: header_call_values,
        } = self.enter_loop_reference_header(
            check_context,
            id,
            &rebound.holders,
            &mut header_bindings,
        )?;
        let mut body_bindings = header_bindings.clone();
        let allowed_invariant_values = base_keys.iter().copied().collect::<HashSet<_>>();
        let (affine_nodes, mut ranges) =
            self.split_range_invariants(context, invariant_nodes, &body_bindings)?;
        let invariants = self.form_loop_invariants(
            context,
            affine_nodes,
            (id, scope.loops.len()),
            &body_bindings,
            &allowed_invariant_values,
            &mut ranges,
        )?;
        if ranges.states_something() {
            self.body.range_facts.loops.insert(id, ranges);
        }
        let mut checked = self.check_block(
            context,
            &executable_statements,
            &mut body_bindings,
            counters,
            ControlScope {
                loops: &nested_loops,
                give_context: scope.give_context,
            },
        )?;
        if checked.can_continue {
            self.body.record_backedge_supersedes(
                id,
                &header_spelled,
                &header_call_values,
                &base_keys,
                &body_bindings,
            )?;
        }
        for edge in &checked.loop_transfers {
            if edge.target == id && edge.is_continue {
                self.body.record_backedge_supersedes(
                    id,
                    &header_spelled,
                    &header_call_values,
                    &base_keys,
                    &edge.bindings,
                )?;
            }
        }
        // [OWN-11, REF-2] the body is an ordinary block whose own bindings
        // begin and end with one iteration, so a reference whose path starts
        // at one of them is invalid on the backedge, before the carried-state
        // comparison, and on every edge leaving the body.
        let leaving = Checker::bindings_leaving_scope(&body_bindings, &base_keys);
        Checker::invalidate_references_leaving_scope(&mut body_bindings, &leaving);
        for state in &mut checked.give_states {
            Checker::invalidate_references_leaving_scope(state, &leaving);
        }
        for state in &mut checked.loop_transfers {
            state.invalidate_references_leaving_scope(&leaving);
        }
        if let Some(context) = scope.give_context
            && !checked.give_states.is_empty()
        {
            context.invalidate_reference_roots_leaving_scope(&leaving);
        }
        self.types.declarations.judge_backedge_liveness(
            node,
            &base_keys,
            &header_bindings,
            &body_bindings,
        )?;
        let mut backedges = checked
            .loop_transfers
            .iter()
            .filter(|edge| edge.target == id && edge.is_continue)
            .map(|edge| &edge.bindings)
            .collect::<Vec<_>>();
        if checked.can_continue {
            backedges.push(&body_bindings);
        }
        self.body
            .record_loop_refinement_backedges(id, &header_bindings, &backedges)?;
        if checked.can_continue
            && base_keys.iter().any(|key| {
                !Checker::loop_binding_agrees(header_bindings.get(key), body_bindings.get(key))
            })
        {
            return self
                .types
                .declarations
                .unsupported(UnsupportedSemanticFeature::OwnershipJoin, node);
        }

        for edge in &backedges {
            self.types.declarations.judge_backedge_liveness(
                node,
                &base_keys,
                &header_bindings,
                edge,
            )?;
            if base_keys
                .iter()
                .any(|key| !Checker::loop_binding_agrees(header_bindings.get(key), edge.get(key)))
            {
                return self
                    .types
                    .declarations
                    .unsupported(UnsupportedSemanticFeature::OwnershipJoin, node);
            }
        }
        let resolutions = Checker::loop_reference_resolutions(&reference_equations, &backedges)?;
        Checker::resolve_loop_binding_state(&mut body_bindings, &resolutions);
        for state in &mut checked.give_states {
            Checker::resolve_loop_binding_state(state, &resolutions);
        }
        for state in &mut checked.loop_transfers {
            Checker::resolve_loop_binding_state(&mut state.bindings, &resolutions);
        }
        if let Some(context) = scope.give_context
            && let Some(reference) = context.delivered_reference.borrow_mut().as_mut()
        {
            Checker::resolve_reference_info(reference, &resolutions);
        }
        self.resolve_deferred_loop_reference_uses(&resolutions)?;

        let mut own_loop_transfers = Vec::new();
        let mut own_break_labels: Vec<String> = Vec::new();
        let mut escaping_loop_transfers = Vec::new();
        for state in checked.loop_transfers {
            if state.target == id && state.is_continue {
                continue;
            }
            if state.target == id {
                own_loop_transfers.push(state.bindings);
                own_break_labels.push("a `break` edge of this loop".to_owned());
            } else {
                escaping_loop_transfers.push(state);
            }
        }
        // [FN-1] only breaks resolved to this identity reach its successor.
        // Escapes from nested loops and value initializers are retained in
        // the same transfer set; a break to another loop is not a local exit.
        let can_continue = !own_loop_transfers.is_empty();
        self.types.declarations.join_states(
            &base_keys,
            &own_loop_transfers,
            &own_break_labels,
            node,
            bindings,
        )?;
        let backedge_drops = if checked.can_continue {
            self.types
                .live_affine_drops(check_context, &body_bindings, &preserved, node)?
        } else {
            Vec::new()
        };

        Ok(StatementResult {
            statement: CheckedStatement::Loop {
                id,
                node_path: self.types.declarations.tree.path(node)?.clone(),
                invariants,
                body: checked.statements,
                backedge_drops,
                continues: can_continue,
            },
            can_continue,
            effects: checked.effects,
            all_paths_deliver: !can_continue,
            direct_give: false,
            give_states: checked.give_states,
            loop_transfers: escaping_loop_transfers,
        })
    }

    fn allocate_loop(next_loop: &mut u32) -> Result<CheckedLoopId, CheckStop> {
        let id = CheckedLoopId(*next_loop);
        *next_loop = next_loop
            .checked_add(1)
            .ok_or(SemanticCompilerFailure::CounterOverflow)?;
        Ok(id)
    }
}

impl LoopTransferState {
    pub(super) fn forget_refinement_occurrence(&mut self, origin: &crate::NodePath) {
        Checker::forget_refinement_occurrence(&mut self.bindings, origin);
    }

    /// [REF-2] the scope of the local variables a break edge leaves ends
    /// there, so a reference whose path starts at one of them is invalid on
    /// this edge.
    pub(super) fn invalidate_references_leaving_scope(&mut self, leaving: &[BindingId]) {
        Checker::invalidate_references_leaving_scope(&mut self.bindings, leaving);
    }
}

impl BodyChecker {
    /// [ENT-3.S15] header truth is the intersection of the preheader and
    /// every executable normal or continue backedge, including a continue
    /// transferred through a nested loop. Only loss of an enclosing match
    /// occurrence changes this finite summary; an inner rematch is distinct.
    fn record_loop_refinement_backedges(
        &mut self,
        id: CheckedLoopId,
        header: &HashMap<DeclarationId, LocalBinding>,
        backedges: &[&HashMap<DeclarationId, LocalBinding>],
    ) -> Result<(), CheckStop> {
        let killed = self.loop_invalidated_refinements.entry(id).or_default();
        let mut changed = false;
        for (declaration, local) in header {
            for witness in &local.refinement_witnesses {
                if !witness.valid {
                    continue;
                }
                let mut survives = witness.clone();
                for edge in backedges {
                    survives.meet(edge.get(declaration).and_then(|local| {
                        local
                            .refinement_witnesses
                            .iter()
                            .find(|candidate| candidate.same_occurrence(witness))
                    }));
                }
                if survives == *witness {
                    continue;
                }
                match killed
                    .iter_mut()
                    .find(|recorded| recorded.same_occurrence(witness))
                {
                    Some(recorded) => recorded.meet(Some(&survives)),
                    None => killed.push(survives),
                }
                changed = true;
            }
        }
        if changed {
            return Err(CheckStop::ReferenceSummaryChanged);
        }
        Ok(())
    }

    /// [REF-1] records the binding of each index capture a header reference
    /// spelled at the header and holds superseded on the backedge, and
    /// [EFF-1] each parameter holding its call value at the header and not on
    /// the backedge. It restarts the walk when one is new, as a grown path
    /// summary does: the next iteration reaches the header after that write.
    /// A write on a path that leaves the loop reaches no header, and an index
    /// superseded before the loop is no capture the header spelled. There are
    /// finitely many pairs of loop and binding, so the restarts end.
    fn record_backedge_supersedes(
        &mut self,
        id: CheckedLoopId,
        spelled: &HashSet<(CaptureId, crate::semantic::places::CapturedTerm)>,
        call_values: &HashSet<BindingId>,
        header_keys: &[DeclarationId],
        backedge: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<(), CheckStop> {
        let recorded = &mut self.loop_superseded_bindings;
        let recorded = recorded.entry(id).or_default();
        let mut grown = false;
        for key in header_keys {
            let Some(local) = backedge.get(key) else {
                continue;
            };
            if !local.call_value && call_values.contains(&local.binding) {
                grown |= recorded.insert(crate::semantic::places::CapturedTerm::Binding(
                    local.binding,
                ));
            }
            let Some(reference) = local.reference.as_ref() else {
                continue;
            };
            for places in [&reference.paths, &reference.anchors] {
                for (capture, binding) in places.superseded_captures() {
                    if spelled.contains(&(capture, binding)) {
                        grown |= recorded.insert(binding);
                    }
                }
            }
        }
        if grown {
            return Err(CheckStop::ReferenceSummaryChanged);
        }
        Ok(())
    }
}

impl<'unit> DeclarationInventory<'unit> {
    /// The reference holder in scope at the loop that one `set` rebinds.
    fn reference_rebinding_target(
        &self,
        check_context: &CheckContext<'_>,
        set: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<Option<DeclarationId>, CheckStop> {
        let [target] = self.tree.children_with(set, Production::Place)?[..] else {
            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
        };
        if !self
            .tree
            .children_with(target, Production::Psuffix)?
            .is_empty()
        {
            return Ok(None);
        }
        Ok(self
            .complete_binding_target(check_context, target)?
            .filter(|declaration| {
                bindings
                    .get(declaration)
                    .is_some_and(|binding| binding.reference.is_some())
            }))
    }
    /// Finds the holders a path to this loop's next header may rebind, and
    /// exactly the source rebindings whose value can reach that header: those
    /// with a path there that rebinds the same holder no further, since a
    /// later rebinding replaces the earlier value [REF-1]. This pre-scan
    /// allocates no checked bindings or loop identities. One finite graph also
    /// covers escapes from nested loops and value initializers without
    /// recursive path expansion. It is walked back from the header once for
    /// the holders, and once for each holder's rebindings.
    fn continuing_reference_rebindings(
        &self,
        check_context: &CheckContext<'_>,
        loop_node: NodeId,
        statements: &[NodeId],
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<ReferenceRebindings, CheckStop> {
        let label = self
            .optional_declaration_at(loop_node, DeclarationRole::LoopLabel)?
            .map(crate::DeclarationRecord::id);
        let mut graph = ReferenceRebindingGraph::default();
        let header = ReferenceFlowPoint::Header(loop_node);
        graph.loops.push(ReferenceLoopTarget {
            label,
            header,
            exit: None,
        });
        self.reference_rebinding_block(check_context, statements, Some(header), &mut graph)?;
        let reaching = graph.reaching(header, |_| false);
        let mut targets = HashMap::new();
        for set in &graph.sets {
            let point = ReferenceFlowPoint::Statement(*set);
            if reaching.contains(&point)
                && let Some(holder) =
                    self.reference_rebinding_target(check_context, *set, bindings)?
            {
                targets.insert(point, (*set, holder));
            }
        }
        let holders = targets
            .values()
            .map(|(_, holder)| *holder)
            .collect::<HashSet<_>>();
        let mut sites = HashSet::new();
        for holder in &holders {
            let rebinds = |point: &ReferenceFlowPoint| {
                targets
                    .get(point)
                    .is_some_and(|(_, target)| target == holder)
            };
            sites.extend(
                graph
                    .reaching(header, rebinds)
                    .iter()
                    .filter(|point| rebinds(point))
                    .filter_map(|point| targets.get(point).map(|(set, _)| *set)),
            );
        }
        Ok(ReferenceRebindings { holders, sites })
    }

    fn reference_rebinding_block(
        &self,
        context: &CheckContext<'_>,
        statements: &[NodeId],
        normal: Option<ReferenceFlowPoint>,
        graph: &mut ReferenceRebindingGraph,
    ) -> Result<Option<ReferenceFlowPoint>, CheckStop> {
        let mut next = normal;
        for wrapper in statements.iter().rev() {
            let statement = self.tree.only_child(*wrapper)?;
            self.reference_rebinding_statement(context, statement, next, graph)?;
            next = Some(ReferenceFlowPoint::Statement(statement));
        }
        Ok(next)
    }

    fn reference_rebinding_statement(
        &self,
        context: &CheckContext<'_>,
        statement: NodeId,
        normal: Option<ReferenceFlowPoint>,
        graph: &mut ReferenceRebindingGraph,
    ) -> Result<(), CheckStop> {
        let production = self.tree.production(statement)?;
        match production {
            Production::SetStmt => {
                graph.sets.push(statement);
                graph.edge(ReferenceFlowPoint::Statement(statement), normal);
            }
            Production::ReturnStmt => {}
            Production::GiveStmt => {
                let target = graph.gives.last().copied().flatten();
                graph.edge(ReferenceFlowPoint::Statement(statement), target);
            }
            Production::BreakStmt | Production::ContinueStmt => {
                let uses = self.uses_at_ordered(context, statement, LexicalUseRole::BreakLabel)?;
                let target = match uses.as_slice() {
                    [] => graph.loops.last(),
                    [usage] => {
                        let ResolvedTarget::Source {
                            declaration,
                            class: DeclarationClass::Label,
                        } = usage.target()
                        else {
                            return Err(SemanticCompilerFailure::InvalidResolution.into());
                        };
                        graph
                            .loops
                            .iter()
                            .rev()
                            .find(|target| target.label == Some(declaration))
                    }
                    _ => return Err(SemanticCompilerFailure::InvalidResolution.into()),
                };
                // A label outside the graph leaves the root loop's body.
                let successor = target.and_then(|target| {
                    if production == Production::ContinueStmt {
                        Some(target.header)
                    } else {
                        target.exit
                    }
                });
                graph.edge(ReferenceFlowPoint::Statement(statement), successor);
            }
            Production::IfStmt | Production::ValueIf => {
                let blocks = self.tree.conditional_blocks(statement)?;
                let then_entry = self.reference_rebinding_block(
                    context,
                    &blocks.then_statements,
                    normal,
                    graph,
                )?;
                graph.edge(ReferenceFlowPoint::Statement(statement), then_entry);
                let else_entry = match &blocks.alternative {
                    ConditionalAlternative::Absent => normal,
                    ConditionalAlternative::Block(statements) => {
                        self.reference_rebinding_block(context, statements, normal, graph)?
                    }
                    ConditionalAlternative::Chain(nested) => {
                        self.reference_rebinding_statement(context, *nested, normal, graph)?;
                        Some(ReferenceFlowPoint::Statement(*nested))
                    }
                };
                graph.edge(ReferenceFlowPoint::Statement(statement), else_entry);
            }
            Production::MatchStmt | Production::ValueMatch => {
                for arm in self.tree.children_with(statement, Production::Arm)? {
                    let body = self.tree.children_with(arm, Production::Stmt)?;
                    let entry = self.reference_rebinding_block(context, &body, normal, graph)?;
                    graph.edge(ReferenceFlowPoint::Statement(statement), entry);
                }
            }
            Production::LoopStmt | Production::ForStmt => {
                let label = self
                    .optional_declaration_at(statement, DeclarationRole::LoopLabel)?
                    .map(crate::DeclarationRecord::id);
                let header = ReferenceFlowPoint::Header(statement);
                graph.loops.push(ReferenceLoopTarget {
                    label,
                    header,
                    exit: normal,
                });
                let body = self.tree.children_with(statement, Production::Stmt)?;
                let entry = self.reference_rebinding_block(context, &body, Some(header), graph)?;
                graph.loops.pop();
                graph.edge(ReferenceFlowPoint::Statement(statement), Some(header));
                graph.edge(header, entry);
                // An ordinary loop has no edge past its body here. FN-1's edge
                // to its successor stands for its `break`s, whose own edges
                // carry what the body rebound before them.
                if production == Production::ForStmt {
                    graph.edge(header, normal);
                }
            }
            Production::AtomicStmt => {
                let body = self.tree.children_with(statement, Production::Stmt)?;
                let entry = self.reference_rebinding_block(context, &body, normal, graph)?;
                graph.edge(ReferenceFlowPoint::Statement(statement), entry);
            }
            Production::LetStmt => {
                let initializer = self
                    .tree
                    .first_child_with(statement, Production::ValueMatch)?
                    .or(self.tree.first_child_with(statement, Production::ValueIf)?);
                if let Some(initializer) = initializer {
                    graph.gives.push(normal);
                    self.reference_rebinding_statement(context, initializer, None, graph)?;
                    graph.gives.pop();
                    graph.edge(
                        ReferenceFlowPoint::Statement(statement),
                        Some(ReferenceFlowPoint::Statement(initializer)),
                    );
                } else {
                    graph.edge(ReferenceFlowPoint::Statement(statement), normal);
                }
            }
            _ => graph.edge(ReferenceFlowPoint::Statement(statement), normal),
        }
        Ok(())
    }
    /// [OWN-11] the per-iteration judgment, which is [LIV-1]'s liveness
    /// agreement read at this loop's head.
    ///
    /// The entering edge and the backedge are the loop head's two
    /// predecessors. A binding declared outside the body whose status differs
    /// between them would make one iteration start in a state the previous one
    /// did not leave, which is exactly what the prohibition on moving an outer
    /// binding into a loop body existed to prevent; a body that moves such a
    /// binding and reinitializes it before the backedge [LIV-2] agrees and is
    /// admitted.
    ///
    /// The backedge is the structural one [FN-1, LIV-1]: it is read whether or
    /// not this body's own fallthrough is executable, so a body that consumes
    /// an outer binding and then leaves by `break` or `return` is judged on
    /// the state it reached, exactly as one that falls through is. Reading
    /// reachability here instead would admit a one-iteration consume that this
    /// clause has always refused, which is a language change and not this
    /// rule's.
    fn judge_backedge_liveness(
        &self,
        node: NodeId,
        keys: &[DeclarationId],
        entering: &HashMap<DeclarationId, LocalBinding>,
        backedge: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<(), CheckStop> {
        for key in keys {
            let (Some(entering), Some(backedge)) = (entering.get(key), backedge.get(key)) else {
                continue;
            };
            if entering.live == backedge.live {
                continue;
            }
            return self.issue_node(
                SemanticRule::Own11,
                node,
                SemanticIssueKind::MoveOuterBindingInLoop {
                    binding: self.declaration_spelling(*key)?,
                    mechanical_fix: "one iteration must leave every outer binding in the status \
                                     the next one starts from: commit a value back into it before \
                                     the backedge, or declare and consume it inside the body",
                },
            );
        }
        Ok(())
    }
    pub(super) fn invalid_invariant<ResultValue>(
        &self,
        node: NodeId,
        reason: &'static str,
        mechanical_fix: &'static str,
    ) -> Result<ResultValue, CheckStop> {
        self.issue_node(
            SemanticRule::Inv1,
            node,
            SemanticIssueKind::InvalidInvariant {
                reason,
                mechanical_fix,
            },
        )
    }
    fn counted_endpoint_place_is_term(&self, place: NodeId) -> Result<bool, CheckStop> {
        for suffix in self.tree.children_with(place, Production::Psuffix)? {
            if self.tree.subscript_offset(suffix)?.is_some() {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

impl<'unit> TypeContext<'unit> {
    /// After TYPE-5, the only atom shapes still capable of producing `own
    /// u64` are a literal or a place. ENT-2 admits the literal, a measure
    /// [MSR-1] or other readonly field whose subscripts, if any, all carry an
    /// offset that is itself a tracked place or a constant, and a tracked
    /// place with field or reference suffixes but no subscript.
    fn counted_endpoint_is_term_or_constant(
        &self,
        node: NodeId,
        endpoint: &CheckedExpression,
    ) -> Result<bool, CheckStop> {
        match endpoint {
            CheckedExpression::ArrayMeasure { .. }
            | CheckedExpression::RangeMeasure { .. }
            | CheckedExpression::BufferMeasure { .. }
            | CheckedExpression::ContainerMeasure { .. }
            | CheckedExpression::RangeElementMeasure { .. } => return Ok(endpoint.measures_a_term()),
            CheckedExpression::ReadStorage { root, .. }
                if root.readonly_field_term(&self.nominals) =>
            {
                return Ok(true);
            }
            CheckedExpression::RangeIndex { place, .. }
                if place.readonly_field_term(&self.nominals) =>
            {
                return Ok(true);
            }
            _ => {}
        }
        let Some(place) = self
            .declarations
            .tree
            .first_child_with(node, Production::Place)?
        else {
            // TYPE-5 has already excluded a borrow expression, so the
            // remaining non-place atom is an integer literal constant.
            return Ok(true);
        };
        self.declarations.counted_endpoint_place_is_term(place)
    }
    /// TYPE-7 is definitionally earlier than both OWN-1's holder spelling and
    /// OWN-11's outer-affine move check. Inspect a live direct holder before
    /// those generic place checks so an endpoint that plainly needs `^`
    /// keeps the rule's exclusive attribution even inside another loop.
    fn direct_counted_endpoint_holder_requires_deref(
        &self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        required: CheckedType,
    ) -> Result<bool, CheckStop> {
        let Some(place) = self
            .declarations
            .tree
            .first_child_with(node, Production::Place)?
        else {
            return Ok(false);
        };
        let Some(pbase) = self
            .declarations
            .tree
            .first_child_with(place, Production::Pbase)?
        else {
            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
        };
        if !self.declarations.tree.children(pbase)?.is_empty()
            || !self
                .declarations
                .tree
                .children_with(place, Production::Psuffix)?
                .is_empty()
        {
            return Ok(false);
        }
        let usage = self
            .declarations
            .use_at(check_context, pbase, LexicalUseRole::PlaceBase)?;
        let ResolvedTarget::Source {
            declaration,
            class: DeclarationClass::Value,
        } = usage.target()
        else {
            return Ok(false);
        };
        let Some(local) = bindings.get(&declaration) else {
            return Ok(false);
        };
        if !local.live {
            return Ok(false);
        }
        self.reads_implicitly_through_holder(
            local.mode != CheckedMode::Own,
            local.ty,
            RequiredReferent::Exact(required),
        )
    }
    pub(super) fn check_loop_transfer(
        &self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        scope: ControlScope<'_>,
    ) -> Result<StatementResult, CheckStop> {
        let is_continue = self.declarations.tree.production(node)? == Production::ContinueStmt;
        let uses =
            self.declarations
                .uses_at_ordered(check_context, node, LexicalUseRole::BreakLabel)?;
        let target = match uses.as_slice() {
            [] => scope.loops.last().ok_or_else(|| {
                self.declarations.issue_value(
                    SemanticRule::Type6,
                    node,
                    if is_continue {
                        SemanticIssueKind::ContinueOutsideLoop {
                            mechanical_fix: "move `continue;` inside a loop or remove it",
                        }
                    } else {
                        SemanticIssueKind::BreakOutsideLoop {
                            mechanical_fix: "move `break;` inside a loop or remove it",
                        }
                    },
                )
            })?,
            [usage] => {
                let ResolvedTarget::Source {
                    declaration,
                    class: DeclarationClass::Label,
                } = usage.target()
                else {
                    return Err(SemanticCompilerFailure::InvalidResolution.into());
                };
                scope
                    .loops
                    .iter()
                    .rev()
                    .find(|context| context.label_declaration == Some(declaration))
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?
            }
            _ => return Err(SemanticCompilerFailure::InvalidResolution.into()),
        };
        let all_paths_deliver = scope
            .give_context
            .is_some_and(|context| context.enclosing_loops.contains(&target.id));
        Ok(StatementResult {
            statement: if is_continue {
                CheckedStatement::Continue {
                    node_path: self.declarations.tree.path(node)?.clone(),
                    target: target.id,
                    drops: self.live_affine_drops(
                        check_context,
                        bindings,
                        &target.preserved,
                        node,
                    )?,
                }
            } else {
                CheckedStatement::Break {
                    node_path: self.declarations.tree.path(node)?.clone(),
                    target: target.id,
                    drops: self.live_affine_drops(
                        check_context,
                        bindings,
                        &target.preserved,
                        node,
                    )?,
                }
            },
            can_continue: false,
            effects: EffectSet::NONE,
            all_paths_deliver,
            direct_give: false,
            give_states: Vec::new(),
            loop_transfers: vec![LoopTransferState {
                is_continue,
                target: target.id,
                bindings: bindings.clone(),
            }],
        })
    }
}
