//! The records of one checked function's mandatory obligations
//! (`design/compiler/acceptance-records.md`).
//!
//! The walk reads only what the checker admitted into the function: every
//! requirement place, statement and expression, each classified by an
//! exhaustive match, so a new obligation-bearing form cannot be admitted
//! without deciding its record here. It is independent of the engine's walk
//! and of its reachability, which is what makes a judgment the engine skips a
//! rejection instead of an acceptance.

use super::super::obligations::ObligationFamily;
use super::super::model::{
    CheckedAffineExpressionKind, CheckedAffineRelation, CheckedContainerRoot,
    CheckedConversionMode, CheckedExpression, CheckedFunction, CheckedLoopId, CheckedLoopInvariant,
    CheckedPlaceStep, CheckedProofUseSource, CheckedRangeElementPlace, CheckedRangeSource,
    CheckedSeparationOccasion, CheckedSetTarget, CheckedStatement, FunctionId,
};
use super::super::obligations::{ObligationRecord, ObligationSubject, OwedIn};
use super::{CheckStop, CheckedFunctionInventory};
use crate::semantic::check::TypeContext;
use crate::semantic::RelationPlace;
use crate::{NodePath, SemanticCompilerFailure, SemanticRule};

/// Forms the record of every mandatory obligation `function` carries, in the
/// order its requirements, body and submitted separations admit them.
///
/// `empties_run` says whether a callee is the one row whose requirement
/// [OP-14] reports under its own rule; every other callee's requirement is
/// an [FN-8] obligation.
fn obligation_records(
    function: &CheckedFunction,
    rules: crate::RuleSet,
    empties_run: &dyn Fn(FunctionId) -> bool,
) -> Vec<ObligationRecord> {
    let mut records = Records {
        list: Vec::new(),
        empties_run,
        function: function.id,
        loops: Vec::new(),
        gives: 0,
        atomic: None,
        branches: Vec::new(),
        exit: None,
        owed_in: OwedIn::Body,
    };
    // [ENT-2, FN-8] the places a requirement forms owe their subscripts'
    // obligations at body entry.
    for (requirement, places) in function.requirements.iter().zip(&function.requirement_places) {
        records.relation(RelationPlace::Requirement, &requirement.clause, |records| {
            for place in places {
                records.expression(place);
            }
        });
    }
    if let Some(body) = &function.body {
        records.statements(body);
    }
    // [OWN-7] the separations the checker's comparison could not decide by
    // syntax, each submitted where its call, set or reference use stands.
    for (query, separation) in function.call_separations.iter().enumerate() {
        let query = u32::try_from(query).expect("separation queries exceed u32");
        let (rule, site, family) = match (&separation.reference_use, &separation.occasion) {
            (Some(use_site), _) => (
                if use_site.value {
                    rules.select(SemanticRule::Own1, SemanticRule::Own17)
                } else {
                    SemanticRule::Ref2
                },
                use_site.site.clone(),
                ObligationFamily::ReferencePreservation(query),
            ),
            (None, _) if separation.held_use.is_some() => (
                SemanticRule::Hold1,
                separation.held_use.as_ref().expect("held diagnostic site").site.clone(),
                ObligationFamily::CallSeparation(query),
            ),
            (None, CheckedSeparationOccasion::Exchange) => (
                SemanticRule::Op11,
                separation.site.clone(),
                ObligationFamily::ExchangeSeparation(query),
            ),
            (None, CheckedSeparationOccasion::AtomicTargets(target)) => (
                SemanticRule::Share2,
                target.clone(),
                ObligationFamily::AtomicTargetSeparation(query),
            ),
            (None, CheckedSeparationOccasion::WindowBound) => {
                unreachable!("window bounds always belong to a reference use")
            }
            (None, CheckedSeparationOccasion::Call) => (
                SemanticRule::Eff5,
                separation.site.clone(),
                ObligationFamily::CallSeparation(query),
            ),
        };
        records.push(
            rule,
            site,
            ObligationSubject::Source {
                family,
                conjunct: 0,
            },
        );
    }
    // [FN-9] a declared relation is proved at the exits of a body; a
    // compiler-owned [PRE-1] signature has none, its contract being a
    // declaration premise.
    if function.body.is_some() {
        // [ENT-2, FN-9] the places a postcondition forms owe their
        // subscripts' obligations at every return that selects it.
        for postcondition in &function.postconditions {
            for selected in &postcondition.selected_returns {
                records.exit = Some(selected.statement.clone());
                records.relation(RelationPlace::Postcondition, &postcondition.selector.block, |records| {
                    for place in &postcondition.places {
                        records.expression(&place.expression);
                    }
                });
            }
        }
        records.exit = None;
        for (ordinal, postcondition) in function.postconditions.iter().enumerate() {
            records.push(
                SemanticRule::Fn9,
                postcondition.selector.selector.clone(),
                ObligationSubject::Postcondition {
                    relation_ordinal: u32::try_from(ordinal)
                        .expect("postcondition relation ordinal exceeds u32"),
                },
            );
        }
    }
    records.list
}

/// [ENT-2, FN-8] whether some place a requirement of `function` forms at
/// body entry owes an obligation at `site`.
pub(super) fn requirement_forms_site(function: &CheckedFunction, site: &NodePath) -> bool {
    function.obligations.iter().any(|record| {
        record.site == *site
            && matches!(
                record.owed_in,
                OwedIn::Relation {
                    place: RelationPlace::Requirement,
                    ..
                }
            )
    })
}

struct Records<'rows> {
    list: Vec<ObligationRecord>,
    empties_run: &'rows dyn Fn(FunctionId) -> bool,
    /// The function whose records these are: a construction's type
    /// invariant [TYPE-11] is judged as a requirement it owes itself.
    function: FunctionId,
    /// The loops around the statement being walked, innermost last.
    loops: Vec<CheckedLoopId>,
    /// How many value initializers [GIVE-1] are around it.
    gives: usize,
    /// [TYPE-11] the atomic block around it.
    atomic: Option<AtomicBlock>,
    branches: Vec<String>,
    /// The selected return a postcondition's reads are being walked for.
    exit: Option<NodePath>,
    /// What the places being walked belong to.
    owed_in: OwedIn,
}

/// [TYPE-11] an atomic block being walked: its statement, its state's
/// invariants, each with the place of its target among the statement's, and
/// the loop and value-initializer depths where it began.
struct AtomicBlock {
    statement: NodePath,
    invariants: Vec<(u32, NodePath)>,
    loops: usize,
    gives: usize,
}

impl Records<'_> {
    /// Walks the places of one relation, written in `place` by `clause`.
    fn relation(&mut self, place: RelationPlace, clause: &NodePath, walk: impl FnOnce(&mut Self)) {
        self.owed_in = OwedIn::Relation { place, clause: clause.clone() };
        walk(self);
        self.owed_in = OwedIn::Body;
    }

    fn push(&mut self, rule: SemanticRule, site: NodePath, subject: ObligationSubject) {
        self.list.push(ObligationRecord {
            rule,
            site,
            subject,
            exit: self.exit.clone(),
            owed_in: self.owed_in.clone(),
        });
    }

    /// [OP-5] every source `if` condition is judged for redundancy after
    /// its own evaluation's obligations, so a function is accepted only when
    /// the walk answers each one undecided.
    fn condition(&mut self, condition: Option<&NodePath>) {
        if let Some(site) = condition {
            self.push(
                SemanticRule::Op5,
                site.clone(),
                ObligationSubject::Condition,
            );
        }
    }

    fn source(
        &mut self,
        rule: SemanticRule,
        site: &NodePath,
        family: ObligationFamily,
        conjunct: u8,
    ) {
        self.push(
            rule,
            site.clone(),
            ObligationSubject::Source { family, conjunct },
        );
    }

    /// [TYPE-11] the atomic block's invariants, owed at `site`, an edge
    /// that leaves the block.
    fn atomic_exit(&mut self, site: &NodePath) {
        let Some(atomic) = &self.atomic else {
            return;
        };
        let records = atomic
            .invariants
            .iter()
            .map(|(target, type_invariant)| ObligationRecord {
                rule: SemanticRule::Type11,
                site: site.clone(),
                subject: ObligationSubject::AtomicExit {
                    statement: atomic.statement.clone(),
                    target: *target,
                    type_invariant: type_invariant.clone(),
                },
                exit: None,
                owed_in: OwedIn::Body,
            })
            .collect::<Vec<_>>();
        self.list.extend(records);
    }

    fn statements(&mut self, statements: &[CheckedStatement]) {
        for statement in statements {
            self.statement(statement);
        }
    }

    fn statement(&mut self, statement: &CheckedStatement) {
        match statement {
            CheckedStatement::Let { value, .. }
            | CheckedStatement::DestructuringLet { value, .. }
            | CheckedStatement::Evaluate { value, .. }
            | CheckedStatement::DropExpression { value, .. } => self.expression(value),
            CheckedStatement::Return {
                node_path, value, ..
            } => {
                self.expression(value);
                self.atomic_exit(node_path);
            }
            CheckedStatement::Give {
                node_path, value, ..
            } => {
                self.expression(value);
                if self
                    .atomic
                    .as_ref()
                    .is_some_and(|atomic| self.gives <= atomic.gives)
                {
                    self.atomic_exit(node_path);
                }
            }
            CheckedStatement::PropagateLet {
                node_path,
                scrutinee,
                ..
            } => {
                self.expression(scrutinee);
                self.atomic_exit(node_path);
            }
            CheckedStatement::Set { target, value, .. } => {
                match target {
                    CheckedSetTarget::Place(_) => {}
                    CheckedSetTarget::RangeIndex(place) => self.range_element_place(place),
                    CheckedSetTarget::Storage(root) => self.container_root(root),
                }
                self.expression(value);
            }
            // [INV-1, PRF-1] a local invariant with a written `use` block is
            // a certificate; without one, AUTO proves its target.
            CheckedStatement::Proof(proof) => {
                self.relation(RelationPlace::LocalInvariant, &proof.node_path, |records| {
                    if let Some(target) = &proof.target {
                        records.affine_relation(target);
                    }
                });
                self.owed_in = OwedIn::CertificateStep;
                for written_use in &proof.uses {
                    match &written_use.source {
                        CheckedProofUseSource::Relation(relation) => self.affine_relation(relation),
                        CheckedProofUseSource::Named(_)
                        | CheckedProofUseSource::Range(_)
                        | CheckedProofUseSource::Moved => {}
                    }
                }
                self.owed_in = OwedIn::Body;
                let rule = if proof.uses.is_empty() {
                    SemanticRule::Inv1
                } else {
                    SemanticRule::Prf1
                };
                self.push(
                    rule,
                    proof.node_path.clone(),
                    ObligationSubject::SourceProof,
                );
            }
            CheckedStatement::Match {
                condition,
                scrutinee,
                arms,
                ..
            } => {
                self.expression(scrutinee);
                self.condition(condition.as_ref());
                for arm in arms {
                    self.branches.push(arm.label.clone());
                    self.statements(&arm.body);
                    self.branches.pop();
                }
            }
            CheckedStatement::ValueMatchLet {
                condition,
                scrutinee,
                arms,
                ..
            } => {
                self.expression(scrutinee);
                self.condition(condition.as_ref());
                self.gives += 1;
                for arm in arms {
                    self.branches.push(arm.label.clone());
                    self.statements(&arm.body);
                    self.branches.pop();
                }
                self.gives -= 1;
            }
            CheckedStatement::Loop {
                id,
                node_path,
                invariants,
                body,
                ..
            } => {
                self.loop_invariants(invariants, *id, node_path, body);
                self.loops.push(*id);
                self.statements(body);
                self.loops.pop();
            }
            CheckedStatement::CountedRange {
                id,
                node_path,
                lower,
                upper,
                invariants,
                body,
                ..
            } => {
                self.expression(lower);
                self.expression(upper);
                self.loop_invariants(invariants, *id, node_path, body);
                self.loops.push(*id);
                self.statements(body);
                self.loops.pop();
            }
            // [TYPE-11] a break of a loop around an atomic block leaves it.
            CheckedStatement::Break {
                node_path, target, ..
            }
            | CheckedStatement::Continue {
                node_path, target, ..
            } => {
                if let Some(AtomicBlock { loops, .. }) = &self.atomic
                    && self
                        .loops
                        .iter()
                        .rposition(|loop_id| loop_id == target)
                        .is_some_and(|position| position < *loops)
                {
                    self.atomic_exit(node_path);
                }
            }
            CheckedStatement::Atomic {
                node_path,
                targets,
                guard,
                body,
                continues,
                ..
            } => {
                for key in targets
                    .iter()
                    .flat_map(crate::semantic::CheckedTarget::expressions)
                {
                    self.expression(key);
                }
                if let Some(guard) = guard {
                    self.expression(guard);
                }
                let enclosing = self.atomic.replace(AtomicBlock {
                    statement: node_path.clone(),
                    invariants: (0..)
                        .zip(targets)
                        .flat_map(|(place, target)| {
                            target
                                .invariants
                                .iter()
                                .map(move |invariant| (place, invariant.requires_clause.clone()))
                        })
                        .collect(),
                    loops: self.loops.len(),
                    gives: self.gives,
                });
                self.statements(body);
                if *continues {
                    self.atomic_exit(node_path);
                }
                self.atomic = enclosing;
            }
        }
    }

    fn loop_invariants(
        &mut self,
        invariants: &[CheckedLoopInvariant],
        loop_id: CheckedLoopId,
        site: &NodePath,
        body: &[CheckedStatement],
    ) {
        let inputs = induction_inputs(loop_id, site, body, &self.branches);
        for invariant in invariants {
            self.relation(
                RelationPlace::LoopHeaderInvariant,
                &invariant.relation.node_path,
                |records| records.affine_relation(&invariant.relation),
            );
            self.push(
                SemanticRule::Inv1,
                invariant.relation.node_path.clone(),
                ObligationSubject::LoopInvariant {
                    inputs: inputs.clone(),
                },
            );
        }
    }

    /// [INV-1, MSR-1] an invariant evaluates nothing, but a measure it names
    /// is a place whose subscripts owe [OP-4] where the invariant stands.
    fn affine_relation(&mut self, relation: &CheckedAffineRelation) {
        for side in [&relation.left, &relation.right] {
            for expression in side.postorder() {
                match &expression.kind {
                    CheckedAffineExpressionKind::Measure(measure)
                    | CheckedAffineExpressionKind::Field(measure) => self.expression(measure),
                    CheckedAffineExpressionKind::Constant { .. }
                    | CheckedAffineExpressionKind::Local { .. }
                    | CheckedAffineExpressionKind::ConstGeneric { .. }
                    | CheckedAffineExpressionKind::Add(..)
                    | CheckedAffineExpressionKind::Subtract(..)
                    | CheckedAffineExpressionKind::MultiplyByConstant { .. } => {}
                }
            }
        }
    }

    fn expression(&mut self, expression: &CheckedExpression) {
        match expression {
            CheckedExpression::UserCall {
                function,
                call,
                arguments,
                requirements,
                routed_requirements,
                ..
            } => {
                for argument in arguments {
                    self.expression(argument);
                }
                let rule = if (self.empties_run)(*function) {
                    SemanticRule::Op14
                } else {
                    SemanticRule::Fn8
                };
                for requirement in requirements {
                    self.push(
                        rule,
                        call.clone(),
                        ObligationSubject::CallRequirement {
                            callee: *function,
                            requires_clause: requirement.requires_clause.clone(),
                            subject: requirement.subject,
                            route: None,
                        },
                    );
                }
                for requirement in routed_requirements {
                    self.push(
                        rule,
                        call.clone(),
                        ObligationSubject::CallRequirement {
                            callee: *function,
                            requires_clause: requirement.clause.clone(),
                            subject: Some(requirement.subject),
                            route: Some(requirement.route),
                        },
                    );
                }
            }
            CheckedExpression::IntegerOperation {
                carrier,
                operation,
                arguments,
                ..
            } => {
                for argument in arguments {
                    self.expression(argument);
                }
                if operation.is_exact() {
                    self.source(
                        SemanticRule::Op2,
                        carrier,
                        ObligationFamily::IntegerDomain,
                        0,
                    );
                }
            }
            CheckedExpression::NumericConversion {
                carrier,
                mode,
                value,
                ..
            } => {
                self.expression(value);
                if *mode == CheckedConversionMode::Exact {
                    self.source(
                        SemanticRule::Op6,
                        carrier,
                        ObligationFamily::ConversionDomain,
                        0,
                    );
                }
            }
            CheckedExpression::ArrayIndex {
                offset, obligation, ..
            } => {
                self.expression(offset);
                self.source(SemanticRule::Op4, obligation, ObligationFamily::Bounds, 0);
            }
            CheckedExpression::BufferIndex {
                root,
                offset,
                obligation,
                ..
            } => {
                self.path_subscripts(&root.path);
                self.expression(offset);
                self.source(SemanticRule::Op4, obligation, ObligationFamily::Bounds, 0);
            }
            CheckedExpression::RangeElementMeasure { place, .. }
            | CheckedExpression::RangeIndex { place, .. }
            | CheckedExpression::BorrowRangeIndex { place, .. } => self.range_element_place(place),
            // [REF-4] the formation owes `lo <= hi` and `hi <= x.len`, after
            // the source place's own subscripts.
            CheckedExpression::RangeOf {
                source,
                start,
                end,
                obligation,
                ..
            } => {
                self.expression(start);
                self.expression(end);
                match source {
                    CheckedRangeSource::Storage(root) => self.container_root(root),
                    CheckedRangeSource::Range(_) => {}
                    CheckedRangeSource::Element(place) => self.range_element_place(place),
                }
                self.source(
                    SemanticRule::Ref4,
                    obligation,
                    ObligationFamily::RangeFormation,
                    0,
                );
                self.source(
                    SemanticRule::Ref4,
                    obligation,
                    ObligationFamily::RangeFormation,
                    1,
                );
            }
            CheckedExpression::ContainerMeasure { root, .. }
            | CheckedExpression::BorrowAddressed { root, .. }
            | CheckedExpression::ReadStorage { root, .. } => self.container_root(root),
            // [OP-4] a segment owes `i < s.len` after the place's own
            // subscripts.
            CheckedExpression::BorrowSegment { root, segment, .. } => {
                match root {
                    crate::semantic::CheckedSegmentSource::Storage(root) => {
                        self.container_root(root)
                    }
                    crate::semantic::CheckedSegmentSource::Element(place) => {
                        self.range_element_place(place)
                    }
                }
                if let crate::semantic::CheckedSegmentSelect::One(index)
                | crate::semantic::CheckedSegmentSelect::Page(index) = segment
                {
                    self.expression(&index.offset);
                    self.source(
                        SemanticRule::Op4,
                        &index.obligation,
                        ObligationFamily::Bounds,
                        0,
                    );
                }
            }
            CheckedExpression::BoxTake { path, .. } => self.path_subscripts(path),
            CheckedExpression::FloatOperation { arguments, .. }
            | CheckedExpression::BooleanOperation { arguments, .. }
            | CheckedExpression::ValueEquality { arguments, .. } => {
                for argument in arguments {
                    self.expression(argument);
                }
            }
            // [TYPE-11] a construction owes its struct's type invariants
            // after its operands, as a call owes its requirements.
            CheckedExpression::ConstructStruct {
                carrier,
                fields,
                invariants,
                ..
            } => {
                for field in fields {
                    self.expression(field);
                }
                for invariant in invariants {
                    self.push(
                        SemanticRule::Type11,
                        carrier.clone(),
                        ObligationSubject::CallRequirement {
                            callee: self.function,
                            requires_clause: invariant.requires_clause.clone(),
                            subject: invariant.subject,
                            route: None,
                        },
                    );
                }
            }
            CheckedExpression::ConstructEnum { fields, .. } => {
                for field in fields {
                    self.expression(field);
                }
            }
            CheckedExpression::Reinterpret { value, .. }
            | CheckedExpression::BoxDeref { value, .. }
            | CheckedExpression::ProjectValue { value, .. } => self.expression(value),
            CheckedExpression::RangeMeasure { root, .. } => {
                if let Some(formation) = root.formation.as_deref() {
                    self.expression(formation);
                }
            }
            CheckedExpression::Constant(_)
            | CheckedExpression::NamedConstant { .. }
            | CheckedExpression::Binding { .. }
            | CheckedExpression::ArrayMeasure { .. }
            | CheckedExpression::BufferMeasure { .. }
            | CheckedExpression::DerefAddressed { .. }
            | CheckedExpression::Project { .. } => {}
        }
    }

    fn container_root(&mut self, root: &CheckedContainerRoot) {
        self.path_subscripts(&root.path);
    }

    /// [OP-4, REF-4] the outer range position, then every nested subscript.
    fn range_element_place(&mut self, place: &CheckedRangeElementPlace) {
        if let Some(formation) = place.root.formation.as_deref() {
            self.expression(formation);
        }
        self.expression(&place.offset);
        self.source(
            SemanticRule::Op4,
            &place.obligation,
            ObligationFamily::Bounds,
            0,
        );
        self.path_subscripts(&place.path);
    }

    /// [OP-4, MSR-1] each subscript inside a place, in written order.
    fn path_subscripts(&mut self, path: &[CheckedPlaceStep]) {
        for step in path {
            match step {
                CheckedPlaceStep::Subscript(subscript) => {
                    self.expression(&subscript.offset);
                    if matches!(
                        subscript.base_type,
                        crate::semantic::CheckedType::Nominal(_)
                    ) {
                        continue;
                    }
                    self.source(
                        SemanticRule::Op4,
                        &subscript.obligation,
                        ObligationFamily::Bounds,
                        0,
                    );
                }
                CheckedPlaceStep::Field(_)
                | CheckedPlaceStep::Payload { .. }
                | CheckedPlaceStep::BoxReferent(_)
                | CheckedPlaceStep::Measure(_) => {}
            }
        }
    }
}

impl<'unit> TypeContext<'unit> {
    /// Forms the records of every function in `functions`, once its call
    /// requirements are installed and before any of them is analyzed.
    pub(super) fn form_obligation_records(
        &self,
        functions: &mut [CheckedFunctionInventory],
    ) -> Result<(), CheckStop> {
        let empties_run = self.release_rows()?;
        for checked in functions {
            if !self.view.contains_function(checked.function.id) {
                continue;
            }
            checked.function.obligations = obligation_records(&checked.function, self.declarations.rule_set(), &empties_run);
        }
        Ok(())
    }
    /// Forms the records of one function checked on its own, such as a
    /// formal's hypothetical body entry [ENT-2, FN-8].
    pub(super) fn form_function_obligation_records(
        &self,
        function: &mut CheckedFunction,
    ) -> Result<(), CheckStop> {
        let empties_run = self.release_rows()?;
        function.obligations = obligation_records(function, self.declarations.rule_set(), &empties_run);
        Ok(())
    }
    /// Whether each signature built so far is the [OP-14] row.
    fn release_rows(&self) -> Result<impl Fn(FunctionId) -> bool, CheckStop> {
        let rows = (0..self.signatures.len())
            .map(|index| {
                let index = u32::try_from(index)
                    .map_err(|_| CheckStop::from(SemanticCompilerFailure::CounterOverflow))?;
                self.empties_run(FunctionId(index))
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(move |function: FunctionId| rows.get(function.0 as usize).copied().unwrap_or(false))
    }
}

/// The structural induction inventory, formed independently of the proof
/// walker. Consecutive tail merges contribute their leaves; the next source
/// action consumes one state. No numeric reachability selects these edges.
/// Compiler-derived arm releases preserve the leaves, as in `walk_arm`.
fn induction_inputs(
    loop_id: CheckedLoopId,
    site: &NodePath,
    body: &[CheckedStatement],
    branches: &[String],
) -> Vec<super::super::obligations::LoopInductionInput> {
    use super::super::obligations::{LoopInductionInput, LoopInductionRoute};
    fn walk(
        statements: &[CheckedStatement],
        fallback: &NodePath,
        target: CheckedLoopId,
        branches: &[String],
        atomic: bool,
        explicit: &mut Vec<LoopInductionInput>,
    ) -> Vec<LoopInductionInput> {
        let ordinary = || LoopInductionInput {
            site: fallback.clone(),
            branch: branches.join(" / "),
            route: LoopInductionRoute::Fallthrough,
        };
        let mut frontier = vec![ordinary()];
        for statement in statements {
            if frontier.is_empty() {
                break;
            }
            frontier = match statement {
                CheckedStatement::Match { arms, .. } => {
                    let mut exits = Vec::new();
                    for arm in arms {
                        let mut route = branches.to_vec();
                        route.push(arm.label.clone());
                        let incoming =
                            walk(&arm.body, &arm.node_path, target, &route, atomic, explicit);
                        exits.extend(incoming);
                    }
                    exits
                }
                CheckedStatement::Continue {
                    node_path,
                    target: destination,
                    ..
                } => {
                    if *destination == target {
                        if atomic || (frontier.len() == 1 && frontier[0] == ordinary()) {
                            frontier = vec![LoopInductionInput {
                                site: node_path.clone(),
                                branch: branches.join(" / "),
                                route: LoopInductionRoute::Fallthrough,
                            }];
                        }
                        for mut edge in frontier {
                            edge.route = LoopInductionRoute::Continue {
                                statement: node_path.clone(),
                            };
                            explicit.push(edge);
                        }
                    }
                    Vec::new()
                }
                CheckedStatement::Return { .. }
                | CheckedStatement::Give { .. }
                | CheckedStatement::Break { .. } => Vec::new(),
                CheckedStatement::Loop {
                    node_path,
                    body,
                    continues,
                    ..
                } => {
                    // Escaping continues still contribute to the enclosing
                    // frontier even when [FN-1] gives this loop no successor.
                    walk(body, node_path, target, branches, atomic, explicit);
                    if *continues {
                        vec![ordinary()]
                    } else {
                        Vec::new()
                    }
                }
                CheckedStatement::CountedRange {
                    node_path, body, ..
                } => {
                    walk(body, node_path, target, branches, atomic, explicit);
                    vec![ordinary()]
                }
                CheckedStatement::Atomic {
                    node_path,
                    body,
                    continues,
                    ..
                } => {
                    walk(body, node_path, target, branches, true, explicit);
                    if *continues {
                        vec![ordinary()]
                    } else {
                        Vec::new()
                    }
                }
                CheckedStatement::ValueMatchLet {
                    arms, continues, ..
                } => {
                    for arm in arms {
                        let mut route = branches.to_vec();
                        route.push(arm.label.clone());
                        walk(&arm.body, &arm.node_path, target, &route, atomic, explicit);
                    }
                    if *continues {
                        vec![ordinary()]
                    } else {
                        Vec::new()
                    }
                }
                _ => vec![ordinary()],
            };
        }
        frontier
    }
    let mut inputs = Vec::new();
    let normal = walk(body, site, loop_id, branches, false, &mut inputs);
    inputs.extend(normal);
    inputs.sort_by(|left, right| left.site.components().cmp(right.site.components()));
    inputs
}
