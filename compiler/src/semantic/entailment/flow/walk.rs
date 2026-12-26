//! The one structural walk, which owns event order: statements,
//! `set` commits, match arms, and the effects of an evaluated expression.

use super::*;

/// The key set a borrow of entries names [SHARE-2], as the terms over it are
/// stated, or `None` where an offset on the way to it is no [ENT-2] term.
fn key_set_place(set: &CheckedExpression) -> Option<ResolvedPlace> {
    match set {
        CheckedExpression::BorrowAddressed { root, .. } => {
            root.has_term_offsets().then(|| container_root_path(root))
        }
        CheckedExpression::BorrowRangeIndex { place, .. } => {
            place.has_term_offsets().then(|| place.proof_place())
        }
        _ => None,
    }
}

impl Reasoning<'_, '_, '_> {
    /// A relation over exclusive exit state needs no result destination.
    /// It is established after the call's effects; enclosing commits and
    /// scope exits kill its ordinary place support in the normal flow.
    pub(super) fn establish_call_state(
        &mut self,
        expression: &CheckedExpression,
        prepared: &PreparedCall,
        state: &mut ProofFlowState,
    ) {
        let CheckedExpression::UserCall {
            function,
            call,
            arguments,
            goal_arguments,
            ..
        } = expression
        else {
            return;
        };
        for available in prepared.postconditions.iter().cloned() {
            if available.routed()
                || available
                    .relation
                    .operands
                    .iter()
                    .any(|term| term.contains_result())
            {
                continue;
            }
            let Some(instantiated) = self.instantiate_call_postcondition_relation(
                *function,
                call,
                &available.relation,
                arguments,
                goal_arguments,
                &[],
            ) else {
                continue;
            };
            if !self.s12_substitutions_survive(
                &prepared.entry_separations(&state.separations),
                &instantiated.substitutions,
                &prepared.kills,
                true,
            ) {
                continue;
            }
            let Some(proof) =
                self.vocabulary
                    .retain_postcondition_call(&instantiated, &available, prepared)
            else {
                continue;
            };
            let occurrence = self.vocabulary.s12_roots;
            self.vocabulary.s12_roots = self
                .vocabulary
                .s12_roots
                .checked_add(1)
                .expect("S12 roots exceed the u32 identity space");
            self.vocabulary
                .derivations
                .add_root(DerivationRootKind::PostconditionState { occurrence }, proof);
            state.facts.establish_from_proof(
                &instantiated.relation,
                proof,
                &self.vocabulary.derivations,
            );
            self.vocabulary.establish_postcondition_affine(
                &instantiated.relation,
                proof,
                &mut state.affine,
            );
        }
    }
}

impl Judging<'_, '_, '_> {
    pub(super) fn establish_arm_entry(
        &mut self,
        arm: &CheckedMatchArm,
        facts: &ArmFacts,
        state: &mut FactState,
        event: Option<FlowEventId>,
    ) {
        if let Some((expression, values)) = &facts.integer {
            let event = event.expect("integer selection has an S17 event");
            match arm.selection {
                CheckedMatchSelection::Integer(value) => {
                    let literal = match expression.ty() {
                        CheckedType::Integer(ty) => CheckedValue::Integer {
                            ty,
                            bits: (value as u64) & (u64::MAX >> (64 - ty.width())),
                        },
                        ty => CheckedValue::NumericIdentity {
                            ty,
                            one: value == 1,
                        },
                    };
                    let equality = GoalExpression::Operation {
                        row: GoalOperation::Integer {
                            operation: CheckedIntegerOperation::Equal,
                            operand_type: expression.ty(),
                        },
                        type_arguments: Vec::new(),
                        const_arguments: Vec::new(),
                        result: CheckedType::Bool,
                        arguments: vec![
                            expression.clone(),
                            GoalExpression::Datum(GoalDatum::Literal(literal)),
                        ],
                    };
                    let complete = self.reasoning().expand_goal_expression(&equality, state);
                    for expression in [equality, complete] {
                        // S17 has the same root comparison projection as S1:
                        // recording only the opaque sign would leave bounds
                        // obligations without the selected term's equality.
                        self.establish_body_goal(expression, state, event);
                    }
                }
                CheckedMatchSelection::Else => {
                    let projection = self.reasoning().exclusion_projection(expression);
                    let expression = self.reasoning().intern_goal_expression(expression.clone());
                    let proof =
                        self.vocabulary
                            .derivations
                            .intern(DerivationNode::IntegerExclusion {
                                detail: Box::new(ExclusionProof {
                                    projection,
                                    expression,
                                    values: std::sync::Arc::clone(values),
                                    conclusion: ExclusionConclusion::Set,
                                    event: Some(event),
                                    parents: Vec::new(),
                                }),
                            });
                    state.establish_exclusion(Exclusion::from_view(
                        expression,
                        std::sync::Arc::clone(values),
                        projection,
                        proof,
                        &self.vocabulary.goals,
                    ));
                }
                CheckedMatchSelection::Variant(_) => {
                    unreachable!("integer selection checked before flow")
                }
            }
            return;
        }
        if let Some(relation) = &facts.comparison {
            // Bool arms: tag 1 is `True()`, tag 0 is `False()`; the False
            // arm takes the exact negation [ENT-3].
            if arm.selection == CheckedMatchSelection::Variant(1) {
                state.establish(
                    relation,
                    &mut self.vocabulary.derivations,
                    event.expect("comparison arm has an S1 proof event"),
                );
            } else if arm.selection == CheckedMatchSelection::Variant(0) {
                state.establish(
                    &relation.negated(),
                    &mut self.vocabulary.derivations,
                    event.expect("comparison arm has an S1 proof event"),
                );
            }
        }
        for goal in &facts.goals {
            if arm.selection == CheckedMatchSelection::Variant(1) {
                state.establish_goal(
                    *goal,
                    GoalSign::Positive,
                    &self.vocabulary.goals,
                    &mut self.vocabulary.derivations,
                    event.expect("goal arm has an S1 proof event"),
                );
                // [ENT-3] Signed Boolean decomposition of the established goal.
                self.reasoning().establish_boolean_decomposition(
                    *goal,
                    GoalSign::Positive,
                    state,
                    event.expect("goal arm has an S1 proof event"),
                );
                self.record_boolean_decomposition(*goal, GoalSign::Positive, state);
            } else if arm.selection == CheckedMatchSelection::Variant(0) {
                state.establish_goal(
                    *goal,
                    GoalSign::Negative,
                    &self.vocabulary.goals,
                    &mut self.vocabulary.derivations,
                    event.expect("goal arm has an S1 proof event"),
                );
                // [ENT-3] Signed Boolean decomposition of the established goal.
                self.reasoning().establish_boolean_decomposition(
                    *goal,
                    GoalSign::Negative,
                    state,
                    event.expect("goal arm has an S1 proof event"),
                );
                self.record_boolean_decomposition(*goal, GoalSign::Negative, state);
            }
        }
    }
}

impl Analyzer<'_, '_> {
    /// [TYPE-11] the type invariants of the atomic block being walked, owed
    /// at `site`, an edge that leaves it; judged as a requirement the body
    /// owes itself there. Under the draft's rules, in a block that rebinds
    /// its binding each is unproved, as a rebound reference parameter's exit
    /// relation is at every return [FN-9], since no term names the state.
    fn judge_atomic_exit(&mut self, site: &crate::NodePath, state: &ProofFlowState) {
        let Some((invariants, rebound)) = self
            .frames
            .atomic
            .as_ref()
            .map(|frame| (frame.invariants.clone(), frame.rebound.clone()))
        else {
            return;
        };
        let function = self.input.function.id;
        for invariant in invariants {
            if let Some(rebound) = &rebound {
                self.judging().record_rebound_atomic_goal(
                    site,
                    RequirementIdentity::of(&invariant),
                    invariant.goal.clone(),
                    rebound.clone(),
                    state,
                );
                continue;
            }
            self.judging().judge_call_goal(
                function,
                site,
                RequirementIdentity::of(&invariant),
                invariant.goal.clone(),
                0,
                (ProofContext::new(&state.facts, &state.affine), state),
            );
        }
    }

    pub(super) fn walk_block(
        &mut self,
        statements: &[CheckedStatement],
        state: &mut ProofFlowState,
        frontier: &mut Vec<FlowEdge>,
    ) -> bool {
        self.frames.scopes.push(Vec::new());
        let continues = self.walk_sequence(statements, state, frontier, true);
        if continues {
            let depth = self.frames.scopes.len() - 1;
            self.exit_frontier_scopes(state, frontier, depth);
        }
        self.frames.scopes.pop();
        continues
    }

    /// A pending call belongs to this traversal of this block. No pending
    /// entry crosses an edge out of it [WAIT-3].
    fn walk_sequence(
        &mut self,
        statements: &[CheckedStatement],
        state: &mut ProofFlowState,
        frontier: &mut Vec<FlowEdge>,
        observe_after: bool,
    ) -> bool {
        let mut pending: Vec<(usize, usize, ExpressionJudgment)> = Vec::new();
        for index in 0..=statements.len() {
            let next = statements.get(index);
            if next.is_some() {
                self.observe_inputs(state, frontier);
            }
            // Continue, break and block exit keep the separate incoming
            // states. All other entries see the sealed frontier [ENT-5].
            if !matches!(
                next,
                None | Some(CheckedStatement::Continue { .. } | CheckedStatement::Break { .. })
            ) {
                self.seal_frontier(state, frontier);
            }
            pending.retain(|(site, start, judgment)| {
                if *site != index {
                    return true;
                }
                let statement = &statements[*start];
                if frontier.is_empty() {
                    self.deliver_result(statement, judgment, state);
                } else {
                    for edge in frontier.iter_mut() {
                        self.deliver_result(statement, judgment, &mut edge.state);
                    }
                }
                false
            });
            let Some(statement) = next else { break };
            self.enter_statement(statement, state);
            let mut continues = true;
            let waiting = &self.input.function.waiting;
            if let CheckedStatement::Let {
                node_path,
                binding,
                value,
            } = statement
                && let Some(plan) = waiting
                    .context_awaits
                    .iter()
                    .find(|p| p.statement == *node_path)
            {
                let site = plan.proof_index(index, statements);
                let judgment = self.transfer_expression(value, state, false);
                self.declare(*binding);
                pending.push((site, index, judgment));
            } else if let CheckedStatement::Evaluate { value, .. }
            | CheckedStatement::DropExpression { value, .. } = statement
                && waiting.context_starts.contains(statement.statement_path())
            {
                // The started context releases this result. There is no
                // destination or continuation for its caller's facts.
                self.transfer_expression(value, state, false);
                self.judge_expression_window_bounds(value, state);
            } else {
                continues = self.walk_statement(statement, state, frontier);
            }
            if observe_after {
                self.observe_inputs(state, frontier);
            }
            if !continues {
                return false;
            }
        }
        true
    }

    fn observe_inputs(&mut self, state: &ProofFlowState, frontier: &[FlowEdge]) {
        self.reasoning().observe_summary_context(state);
        for edge in frontier {
            self.reasoning().observe_summary_context(&edge.state);
        }
    }

    /// Deliver direct and variant-conditional facts together [CALL-6].
    /// The prepared call retains the launch datums and transfer events.
    fn deliver_result(
        &mut self,
        statement: &CheckedStatement,
        judgment: &ExpressionJudgment,
        state: &mut ProofFlowState,
    ) {
        let CheckedStatement::Let {
            node_path,
            binding,
            value,
        } = statement
        else {
            unreachable!("only a bound spawn has a result to deliver");
        };
        // A loop can be the joining statement. Its header needs the
        // delivered integer's image before the first read in the body.
        if judgment.reached && let Some(ty) = self.input.affine_binding_type(*binding) {
            let image = self.vocabulary.new_affine_atom(ty);
            state.affine.values.insert(*binding, image);
        }
        let retain = self.input.needs_result(*binding, value.ty());
        let mut results = if retain {
            self.capture_result(node_path, value, state)
        } else {
            Vec::new()
        };
        if let Some(prepared) = &judgment.prepared_call {
            self.reasoning()
                .establish_call_state(value, prepared, state);
            self.reasoning()
                .establish_direct_result(node_path, *binding, value, prepared, state);
        }
        self.reasoning()
            .finish_result(value, judgment, &mut results, state);
        if retain && !results.is_empty() {
            state.results.insert(*binding, results);
        }
        self.judge_expression_window_bounds(value, state);
    }

    pub(super) fn declare(&mut self, binding: BindingId) {
        if let Some(scope) = self.frames.scopes.last_mut() {
            scope.push(binding);
        }
    }

    pub(super) fn expression_effects(
        &mut self,
        expression: &CheckedExpression,
        state: &mut ProofFlowState,
    ) -> ExpressionJudgment {
        let judgment = self.expression_effects_before_result(expression, state);
        self.judge_expression_window_bounds(expression, state);
        judgment
    }

    fn judge_expression_window_bounds(
        &mut self,
        expression: &CheckedExpression,
        state: &mut ProofFlowState,
    ) {
        if let CheckedExpression::UserCall {
            call,
            goal_arguments,
            ..
        } = expression
        {
            self.judging()
                .judge_window_bounds(call, goal_arguments, state);
        }
    }

    /// A direct result destination publishes its S12 relations after its
    /// own commit. Its window bounds must see those relations too, before
    /// any subsequent source statement can add facts.
    fn expression_effects_before_result(
        &mut self,
        expression: &CheckedExpression,
        state: &mut ProofFlowState,
    ) -> ExpressionJudgment {
        self.transfer_expression(expression, state, true)
    }

    fn transfer_expression(
        &mut self,
        expression: &CheckedExpression,
        state: &mut ProofFlowState,
        publish: bool,
    ) -> ExpressionJudgment {
        let mut judgment = self.judge_expression(expression, state);
        let mut events = Vec::new();
        self.input.collect_expression_kills(expression, &mut events);
        if let Some(prepared) = &mut judgment.prepared_call {
            let transfer_events = &mut prepared.transfer_events;
            let live = self.apply_kills_each(state, &events, |analyzer, event| {
                let kind = match event {
                    KillEvent::Consume { .. } | KillEvent::EntryImageHolderConsume { .. } => {
                        FlowEventKind::PostconditionCallConsume
                    }
                    KillEvent::Rebind { .. }
                    | KillEvent::Write { .. }
                    | KillEvent::EntryImageHolderWrite { .. } => {
                        FlowEventKind::PostconditionCallWrite
                    }
                };
                let proof_event = analyzer.vocabulary.proof_event(kind, Some(event.source()));
                transfer_events.push(proof_event);
                proof_event
            });
            prepared.kills = events;
            prepared.live = live;
        } else {
            self.apply_kills(state, &events);
        }
        if publish && let Some(prepared) = &judgment.prepared_call {
            self.reasoning()
                .establish_call_state(expression, prepared, state);
        }
        judgment
    }

    pub(super) fn walk_set(
        &mut self,
        node_path: &crate::NodePath,
        target: &CheckedSetTarget,
        value: &CheckedExpression,
        state: &mut ProofFlowState,
    ) {
        // [MSR-3] the [LIV-2] `set`-target placement is minted before the
        // statement's own kills, because the datum it forms is the value the
        // transferred place had immediately before them. The destination is
        // the place this commit writes, which is a plain place or one element
        // position of a run.
        let placement = self
            .reasoning()
            .mint_commit_placement(node_path, 0, target, value, state);
        let constructed = if set_target_place(target).is_some() {
            self.reasoning()
                .mint_construct_placements(node_path, value, state)
        } else {
            Vec::new()
        };
        let destination = set_target_place(target);
        let retain_result = match target {
            CheckedSetTarget::Place(place) if place.fields.is_empty() => {
                self.input.needs_result(place.binding, value.ty())
            }
            _ => self.input.eager_result(value.ty()),
        };
        let mut result = if retain_result {
            self.capture_result(node_path, value, state)
        } else {
            Vec::new()
        };
        let affine_value = self
            .reasoning()
            .affine_expression_form(value, &mut state.affine);
        let judgment = self.expression_effects_before_result(value, state);
        if retain_result || judgment.prepared_call.is_some() {
            // DIAG-2 retains every established S12 root, even for an unread
            // result. Its conditional state need not survive this statement.
            self.reasoning()
                .finish_result(value, &judgment, &mut result, state);
        }
        let ExpressionJudgment {
            prepared_call: prepared,
            reached: value_reached,
        } = judgment;
        // [SET-1]: the target's base and offsets are evaluated after the
        // right-hand side, so they are judged here, in the state it left,
        // and only when it completes; then the commit kill applies.
        let target_reached = value_reached && self.judge_set_target(target, state);
        let ranges_reached = self.judging().judge_call_separations(node_path, state);
        let commit_reached = target_reached && value_reached && ranges_reached;
        let receiver_route = commit_reached
            .then(|| {
                prepared.as_ref().and_then(|prepared| {
                    self.input
                        .direct_receiver_route(&state.separations, target, value, prepared)
                })
            })
            .flatten();
        invalidate_goal_origin_for_set(&mut state.facts, target);
        // [SET-1, ENT-3.S5]: the right-hand side is now evaluated, so its
        // image is established here, on this occurrence's own commit value,
        // under exactly the rules a `let` initializer uses. Establishing it
        // before the target kill is what lets [ENT-5]'s pre-kill closure
        // carry the surviving consequences of that value past the write,
        // instead of losing them with the old target value.
        //
        // Only a direct fragment place can receive that image, so only such a
        // commit forms a value term: with no destination to carry it to, the
        // image would relate nothing to the program's later state.
        let commit_carries_image = self.vocabulary.commit_target_term(target).is_some();
        let mut commit_event = None;
        let commit_division = (commit_reached && commit_carries_image)
            .then(|| {
                self.establish_value_image(
                    node_path,
                    ValueImage::Commit(node_path),
                    value,
                    &mut state.facts,
                    &mut commit_event,
                )
            })
            .flatten();
        let commit_operands = commit_division.as_ref().and_then(|_| {
            self.reasoning()
                .unsigned_division_operand_forms(value, &mut state.affine)
        });
        if commit_reached && let Some(product) = &affine_value {
            self.establish_unsigned_division_product(product, value, &mut state.affine);
        }
        let mut target_kills = Vec::new();
        self.input
            .collect_target_kill(node_path, target, state, &mut target_kills);
        let receivers =
            if let (Some(prepared), Some(receiver_route)) = (prepared.as_ref(), receiver_route) {
                self.reasoning().prepare_direct_receiver(
                    &state.separations,
                    receiver_route,
                    value,
                    prepared,
                    &target_kills,
                )
            } else {
                Vec::new()
            };
        let target_event = (!receivers.is_empty()).then(|| {
            self.vocabulary
                .proof_event(FlowEventKind::PostconditionReceiverWrite, Some(node_path))
        });
        self.apply_kills_with_pending_results(state, &target_kills, &mut result, target_event);
        // [MSR-3] the placement's second half, after the target's own kills:
        // the committed place's measures are the datums minted before them.
        if commit_reached
            && let Some(carry) = &placement
            && let Some(destination) = set_target_place(target)
        {
            self.reasoning().establish_measure_datums(
                node_path,
                destination,
                Some((target, &[])),
                carry,
                &mut state.facts,
            );
        }
        // [REF-4, MSR-1] rebinding a range holder installs the new
        // formation's captured length only after the old holder facts have
        // been killed. Read the formation image by capture occurrence; the
        // endpoint bindings may no longer denote the evaluated values.
        if commit_reached
            && let CheckedSetTarget::Place(place) = target
            && place.fields.is_empty()
            && let CheckedExpression::RangeOf { captured, .. } = value
        {
            let destination = bound_place(place.binding);
            let _ = self.reasoning().establish_captured_range_length(
                destination,
                *captured,
                &mut state.affine,
            );
        }
        if commit_reached
            && !constructed.is_empty()
            && let Some(base) = set_target_place(target)
        {
            self.reasoning().establish_construct_placements(
                node_path,
                &base,
                Some(target),
                &constructed,
                &mut state.facts,
            );
        }
        // [CALL-4] a `set` target is an S12 destination, and [CALL-6] puts
        // the establishment after the call's own transfer, consumes and the
        // target's commit and kills — which is exactly this point. The
        // destination list is one entry long because a single-target `set`
        // takes result ordinal zero, and the route is the same one a `let`
        // binder and a `set` target list take. `PreparedCall` already holds
        // the exact direct or formal-boundary publication surface, with the
        // target's own kills the events every substitution must survive.
        if commit_reached
            && let Some(prepared) = prepared.as_ref()
            && let Some(mut place) = destination
        {
            // [SET-1, ENT-2] this place captures its offsets after the RHS,
            // so only the commit's own kills can end an offset spelling as a
            // name for the captured value, just as they do for a
            // pre-existing reference. Keep the evaluation capture so
            // publication cannot reach a later access through the binding's
            // new value.
            let bindings = place.spelled_indices().collect::<Vec<_>>();
            let mut identity_preserved = true;
            for (capture, source) in bindings {
                let mut support = place.clone();
                support.path.clear();
                support
                    .path
                    .push(PlaceStep::Index(CapturedValue::new(capture, source)));
                if target_kills.iter().any(|event| {
                    self.input
                        .event_kills_offset_support(&state.separations, &support, event)
                }) {
                    if !matches!(capture, CaptureId::Source(_) | CaptureId::LoopHeader { .. }) {
                        identity_preserved = false;
                        break;
                    }
                    place.supersede_term(source);
                }
            }
            let destinations = vec![identity_preserved.then(|| {
                (
                    target.binding(),
                    ResultDestination::SetTarget {
                        target: target.clone(),
                        place,
                    },
                )
            })];
            self.reasoning().establish_result_list_destinations(
                node_path,
                &destinations,
                value,
                prepared,
                &target_kills,
                state,
            );
        }
        // [ENT-3.S5, ENT-5]: the committed value exists only after the old
        // target facts have died. The equality names the commit value formed
        // above; when no source recognized the right-hand side, no commit
        // value was interned and this commit contributes no fact either.
        let mut set_image_event = None;
        if commit_reached {
            if let Some(commit) = self.vocabulary.interned_commit_value_term(node_path, value) {
                self.vocabulary.establish_commit_copy_fact(
                    node_path,
                    target,
                    commit,
                    &mut state.facts,
                    &mut set_image_event,
                );
            }
            let mut committed_affine = None;
            if let CheckedSetTarget::Place(place) = target
                && place.fields.is_empty()
                && self.input.affine_binding_type(place.binding).is_some()
                && let Some(value) = affine_value
            {
                committed_affine = Some(value.clone());
                state.affine.values.insert(place.binding, value);
            } else if let Some(term) = self.vocabulary.commit_target_term(target)
                && self.vocabulary.is_tracked_field_place(term)
                && let Some(value) = affine_value
            {
                // [ENT-6, SET-1] a commit to a tracked field place makes
                // it denote the committed value's image, after the target
                // kill above removed its former image.
                committed_affine = Some(value.clone());
                state.affine.measure_atoms.get_mut().insert(term, value);
            }
            // The scaled quotient image binds the committed value to the
            // dividend image read before the kill [ENT-3.S7].
            if let (Some(established), Some((dividend, divisor)), Some(quotient)) =
                (commit_division, commit_operands, committed_affine)
            {
                self.vocabulary.establish_unsigned_division_image(
                    &quotient,
                    &dividend,
                    &divisor,
                    established,
                    &mut state.affine,
                );
            }
        }
        if let (Some(prepared), Some(target_event)) = (&prepared, target_event) {
            for receiver in &receivers {
                self.vocabulary.establish_direct_receiver(
                    node_path,
                    receiver,
                    prepared,
                    target_event,
                    state,
                );
            }
        }
        if commit_reached
            && retain_result
            && !result.is_empty()
            && let CheckedSetTarget::Place(place) = target
            && place.fields.is_empty()
            && !is_holder(place.binding)
        {
            state.results.insert(place.binding, result);
        }
        self.judge_expression_window_bounds(value, state);
    }

    fn enter_statement(&mut self, statement: &CheckedStatement, state: &mut ProofFlowState) {
        // [PAR-1, PAR-2] where this statement's walk begins, so that the
        // facts a later member's proofs use can be told apart by the
        // statement that established them.
        self.output
            .statement_marks
            .push(super::super::reliance::StatementMark {
                path: statement.statement_path().clone(),
                events: self.vocabulary.derivations.events.len(),
                nodes: self.vocabulary.derivations.nodes.len(),
            });
        if let Some(site) = super::super::reliance::permission_site(statement) {
            self.judging().judge_permission_separations(site, state);
        }
    }

    fn walk_statement(
        &mut self,
        statement: &CheckedStatement,
        state: &mut ProofFlowState,
        frontier: &mut Vec<FlowEdge>,
    ) -> bool {
        match statement {
            CheckedStatement::Let {
                node_path,
                binding,
                value,
            } => {
                let affine_value = self
                    .reasoning()
                    .affine_expression_form(value, &mut state.affine);
                // [MSR-3] the rebind placement is minted before the
                // initializer's own kills, because the datum it forms is the
                // value the transferred place had immediately before them.
                let rebind = self
                    .reasoning()
                    .mint_rebind_datums(node_path, 0, value, state);
                // [MSR-3] the construct placement is minted at the same
                // point and for the same reason: a field operand is consumed
                // by the construct that fills the field with it.
                let constructed = self
                    .reasoning()
                    .mint_construct_placements(node_path, value, state);
                let retain_result = self.input.needs_result(*binding, value.ty());
                let mut result = if retain_result {
                    self.capture_result(node_path, value, state)
                } else {
                    Vec::new()
                };
                let judgment = self.expression_effects_before_result(value, state);
                if retain_result || judgment.prepared_call.is_some() {
                    self.reasoning()
                        .finish_result(value, &judgment, &mut result, state);
                }
                if retain_result && !result.is_empty() {
                    state.results.insert(*binding, result);
                }
                self.declare(*binding);
                if judgment.reached
                    && self.input.affine_binding_type(*binding).is_some()
                    && let Some(value) = affine_value
                {
                    state.affine.values.insert(*binding, value);
                }
                if let Some(prepared) = &judgment.prepared_call {
                    self.reasoning()
                        .establish_direct_result(node_path, *binding, value, prepared, state);
                }
                if judgment.reached
                    && value.ty() == CheckedType::Bool
                    && let Some(relation) = self.reasoning().direct_comparison(value)
                {
                    state.facts.origins.insert(*binding, relation);
                }
                if judgment.reached {
                    self.reasoning().record_goal_origin(
                        node_path,
                        *binding,
                        value,
                        &mut state.facts,
                    );
                }
                // Sources S5, S6, S7, and S9 establish at the binding, after
                // the initializer's own kills [ENT-3, ENT-5].
                let mut event = None;
                let unsigned_division = if judgment.reached {
                    self.establish_value_image(
                        node_path,
                        ValueImage::Binding(*binding),
                        value,
                        &mut state.facts,
                        &mut event,
                    )
                } else {
                    None
                };
                if judgment.reached
                    && let Some(rebind) = &rebind
                {
                    self.reasoning().establish_rebind_datums(
                        node_path,
                        *binding,
                        rebind,
                        &mut state.facts,
                    );
                }
                if judgment.reached && !constructed.is_empty() {
                    let base = bound_place(*binding);
                    self.reasoning().establish_construct_placements(
                        node_path,
                        &base,
                        None,
                        &constructed,
                        &mut state.facts,
                    );
                }
                if let Some(established) = unsigned_division
                    && let Some(quotient) = state.affine.values.get(binding).cloned()
                    && let Some((dividend, divisor)) = self
                        .reasoning()
                        .unsigned_division_operand_forms(value, &mut state.affine)
                {
                    self.vocabulary.establish_unsigned_division_image(
                        &quotient,
                        &dividend,
                        &divisor,
                        established,
                        &mut state.affine,
                    );
                }
                if judgment.reached {
                    self.record_product_atom(*binding, value, &mut state.affine);
                    if let Some(product) = state.affine.values.get(binding).cloned() {
                        self.establish_unsigned_division_product(
                            &product,
                            value,
                            &mut state.affine,
                        );
                    }
                    if let CheckedExpression::BorrowAddressed { root, .. } = value
                        && let Some(crate::semantic::CheckedPlaceStep::Subscript(index)) =
                            root.path.last()
                        && index.selects_entries()
                        && let Some(keys) = key_set_place(&index.offset)
                    {
                        let left = self.reasoning().place_measure_term(
                            CheckedMeasure::Length,
                            bound_place(*binding),
                            MeasuredKind::Entries,
                            None,
                        );
                        let right = self.reasoning().place_measure_term(
                            CheckedMeasure::Length,
                            keys,
                            MeasuredKind::KeySet,
                            None,
                        );
                        let event = self
                            .vocabulary
                            .proof_event(FlowEventKind::S1, Some(node_path));
                        state.facts.establish(
                            &Relation::Equal {
                                left,
                                right,
                                difference: 0,
                            },
                            &mut self.vocabulary.derivations,
                            event,
                        );
                    }
                    // [REF-4, MSR-1] a range reference's one measure is
                    // `len`, equal to the immutable endpoint images the
                    // formation recorded while evaluating this initializer.
                    if let CheckedExpression::RangeOf {
                        start,
                        end,
                        captured,
                        ..
                    } = value
                    {
                        self.establish_range_length(
                            bound_place(*binding),
                            *captured,
                            (start, end),
                            node_path,
                            state,
                        );
                    }
                }
                self.judge_expression_window_bounds(value, state);
                true
            }
            // [GRAM-4, CALL-4] `let (a, b) = f(...);`. The call is judged once;
            // each binder is declared and receives the published relations
            // naming its own result ordinal [ENT-3.S12].
            CheckedStatement::DestructuringLet {
                node_path,
                bindings,
                value,
                ..
            } => {
                // [MSR-3] the destructuring placement is minted before the
                // consume the statement performs, because the datums it
                // forms are the measures the taken-apart value's fields had
                // immediately before it.
                let taken = self
                    .reasoning()
                    .mint_destructuring_placements(node_path, bindings, value, state);
                let judgment = self.expression_effects_before_result(value, state);
                let mut destinations = Vec::with_capacity(bindings.len());
                for (binding, ty, _) in bindings {
                    self.declare(*binding);
                    // A call's result list has no single expression image to
                    // copy into each destination. Each fragment result still
                    // receives its own current-value atom, so S12's ordinary
                    // result relation can bridge published affine facts to
                    // that ordinal without conflating sibling results.
                    if judgment.reached
                        && let Some(value) = self.vocabulary.affine_unknown_integer(*ty)
                    {
                        state.affine.values.insert(*binding, value);
                    }
                    destinations.push(Some((
                        *binding,
                        ResultDestination::Place(PlaceRoot::Binding(*binding), Vec::new()),
                    )));
                }
                if judgment.reached {
                    for (ordinal, carry) in &taken {
                        let Some((binding, _, _)) = bindings.get(*ordinal as usize) else {
                            continue;
                        };
                        let destination = bound_place(*binding);
                        self.reasoning().establish_measure_datums(
                            node_path,
                            destination,
                            None,
                            carry,
                            &mut state.facts,
                        );
                    }
                }
                if let Some(prepared) = &judgment.prepared_call
                    && judgment.reached
                {
                    self.reasoning().establish_result_list_destinations(
                        node_path,
                        &destinations,
                        value,
                        prepared,
                        &[],
                        state,
                    );
                }
                self.judge_expression_window_bounds(value, state);
                true
            }
            CheckedStatement::PropagateLet {
                node_path,
                binding,
                scrutinee,
                ok_type,
                ..
            } => {
                let mut result = self.capture_result(node_path, scrutinee, state);
                let judgment = self.expression_effects(scrutinee, state);
                self.reasoning()
                    .finish_result(scrutinee, &judgment, &mut result, state);
                // [TYPE-11] the error edge returns, leaving any atomic block.
                self.judge_atomic_exit(node_path, state);
                // [FN-9] and it is a selected return of every unrouted
                // clause, judged over the state that edge leaves with, and of
                // every route over the `Err` field, judged in the operand's
                // own context for that field.
                self.judge_postcondition_places(node_path, state, std::slice::from_ref(&result));
                self.judging().judge_postcondition_return(
                    node_path,
                    state,
                    None,
                    judgment.reached,
                    std::slice::from_ref(&result),
                    &[scrutinee],
                );
                self.declare(*binding);
                if let Some(success) = result.iter().find(|result| result.success) {
                    self.reasoning()
                        .select_result(node_path, success, *binding, state);
                }
                if self.input.affine_binding_type(*binding).is_some()
                    && let Some(value) = self.vocabulary.affine_unknown_integer(*ok_type)
                {
                    state.affine.values.insert(*binding, value);
                }
                true
            }
            CheckedStatement::Set {
                node_path,
                target,
                value,
                ..
            } => {
                self.walk_set(node_path, target, value, state);
                true
            }
            CheckedStatement::Evaluate { value, .. }
            | CheckedStatement::DropExpression { value, .. } => {
                let _ = self.expression_effects(value, state);
                true
            }
            CheckedStatement::Proof(proof) => {
                // Range premises join the later range problem, but they still
                // make this a written certificate for PRF-1's AUTO judgment.
                let certificate_written = !proof.uses.is_empty();
                let ordinary_proof;
                let proof = if proof
                    .uses
                    .iter()
                    .any(|step| matches!(step.source, CheckedProofUseSource::Range(_)))
                {
                    let mut filtered = proof.clone();
                    filtered
                        .uses
                        .retain(|step| !matches!(step.source, CheckedProofUseSource::Range(_)));
                    ordinary_proof = filtered;
                    &ordinary_proof
                } else {
                    proof
                };
                if let Some(target) = &proof.target {
                    self.judge_affine_relation_subscripts(target, state);
                }
                for written_use in &proof.uses {
                    if let CheckedProofUseSource::Relation(relation) = &written_use.source {
                        self.judge_affine_relation_subscripts(relation, state);
                    }
                }
                let source_ordinal = u32::try_from(self.output.source_proofs.len())
                    .expect("local invariant count exceeds the u32 identity space");
                let Some(written_target) = proof.target.as_ref().filter(|_| !proof.has_no_value()) else {
                    // Only the draft's checker has a value for it: the target
                    // is not derived here and is no fact.
                    self.output.source_proof_derivations.push(Vec::new());
                    self.output
                        .source_proofs
                        .push(SourceProofOutcome::without_a_value(proof, source_ordinal, certificate_written));
                    return true;
                };
                let target_result = self.reasoning().checked_affine_relation_inequality(
                    written_target,
                    &mut state.affine,
                    &mut AffineCheckState::new(),
                );
                let target_failure = target_result
                    .as_ref()
                    .err()
                    .copied()
                    .map(source_proof_formation_failure);
                let target = target_result.as_ref().ok().cloned();
                // [INV-1] an `==` statement target is one batch of two
                // bounds: both are proved here, and both are published.
                let partner_result = self.reasoning().checked_affine_relation_partner(
                    written_target,
                    &mut state.affine,
                    &mut AffineCheckState::new(),
                );
                let partner_failure = partner_result
                    .as_ref()
                    .and_then(|partner| partner.as_ref().err().copied())
                    .map(source_proof_formation_failure);
                let partner = partner_result
                    .as_ref()
                    .and_then(|partner| partner.as_ref().ok().cloned());
                let partner_written = partner_result.is_some();
                let target_failure = target_failure.or(partner_failure);
                self.vocabulary
                    .invariant_targets
                    .insert(proof.declaration, target_result);
                let formed_premises = proof
                    .uses
                    .iter()
                    .map(|written_use| match &written_use.source {
                        CheckedProofUseSource::Range(_) | CheckedProofUseSource::Moved => {
                            unreachable!("range premises were filtered")
                        }
                        CheckedProofUseSource::Named(declaration) => self
                            .vocabulary
                            .invariant_targets
                            .get(declaration)
                            .cloned()
                            .unwrap_or(Err(AffineCheckError::CoefficientMismatch)),
                        CheckedProofUseSource::Relation(relation) => {
                            self.reasoning().checked_affine_relation_inequality(
                                relation,
                                &mut state.affine,
                                &mut AffineCheckState::new(),
                            )
                        }
                    })
                    .collect::<Vec<_>>();
                let source_failure_use_index = formed_premises
                    .iter()
                    .position(|premise| premise.is_err())
                    .map(|index| {
                        u32::try_from(index).expect("source-proof use index fits the u32 identity")
                    });
                let source_failure = source_failure_use_index.map(|index| {
                    let error = formed_premises
                        [usize::try_from(index).expect("source-proof use index fits usize")]
                    .as_ref()
                    .expect_err("source failure index names a failed source")
                    .to_owned();
                    source_proof_formation_failure(error)
                });
                let premises = formed_premises
                    .iter()
                    .map(|premise| premise.as_ref().ok().cloned())
                    .collect::<Vec<_>>();
                let published_premises = proof
                    .uses
                    .iter()
                    .map(|written_use| match &written_use.source {
                        CheckedProofUseSource::Named(declaration) => self
                            .vocabulary
                            .invariant_targets
                            .get(declaration)
                            .and_then(|formed| formed.as_ref().ok())
                            .zip(state.affine.published_invariants.get(declaration))
                            .is_some_and(|(declared, published)| declared == published),
                        CheckedProofUseSource::Relation(_)
                        | CheckedProofUseSource::Range(_)
                        | CheckedProofUseSource::Moved => {
                            false
                        }
                    })
                    .collect::<Vec<_>>();
                let named_premises = proof
                    .uses
                    .iter()
                    .map(|written_use| {
                        matches!(&written_use.source, CheckedProofUseSource::Named(_))
                    })
                    .collect::<Vec<_>>();
                let multiplicities = proof
                    .uses
                    .iter()
                    .map(|written_use| {
                        self.reasoning()
                            .certificate_multiplicity(written_use.multiplicity, &mut state.affine)
                    })
                    .collect::<Vec<_>>();
                let certificate_premises = premises
                    .iter()
                    .zip(&multiplicities)
                    .map(|(premise, multiplicity)| premise.clone().zip(multiplicity.clone()))
                    .collect::<Option<Vec<_>>>();

                // [INV-1] a blockless target receives the complete MSR-4
                // disposition. [PRF-1] instead judges a written certificate's
                // redundancy by AUTO alone: Step 6 may prove a target without
                // making its explicitly written certificate redundant.
                let (target_right, partner_right) = if !certificate_written {
                    (
                        self.reasoning()
                            .checked_affine_right_term(&written_target.right),
                        self.reasoning()
                            .checked_affine_right_term(&written_target.left),
                    )
                } else {
                    (None, None)
                };
                let target_goal = |inequality, right| {
                    if !certificate_written {
                        ProofGoal::Affine { inequality, right }
                    } else {
                        ProofGoal::AutomaticAffine { inequality }
                    }
                };
                // [PAR-1, PAR-2] the proofs a blockless target's AUTO
                // judgment retains, which is what a later member's use of
                // its conclusion rests on.
                let mut auto_derivations = Vec::new();
                let target_proved = target.as_ref().is_some_and(|target| {
                    let result = self.reasoning().prove(
                        ProofContext::new(&state.facts, &state.affine),
                        target_goal(target, target_right),
                    );
                    auto_derivations.push(result.derivation);
                    result.disposition == ProofDisposition::Proved
                }) && (!partner_written
                    || partner.as_ref().is_some_and(|partner| {
                        let result = self.reasoning().prove(
                            ProofContext::new(&state.facts, &state.affine),
                            target_goal(partner, partner_right),
                        );
                        auto_derivations.push(result.derivation);
                        result.disposition == ProofDisposition::Proved
                    }));
                // A written certificate, or a target only a later judgment
                // proves, retains none, and a use of it rests on everything
                // before this statement.
                let auto_derivations = if !certificate_written && target_proved {
                    auto_derivations
                        .into_iter()
                        .collect::<Option<Vec<_>>>()
                        .unwrap_or_default()
                } else {
                    Vec::new()
                };
                let redundant = certificate_written && target_proved;
                // [MSR-4] a blockless target no step discharged is refuted
                // when the entering context derives the negation of one of
                // its bounds.
                let target_refuted =
                    !certificate_written && !target_proved && target_failure.is_none() && {
                        let mut members = vec![(target.clone(), target_right, partner_right)];
                        if partner_written {
                            members.push((partner.clone(), partner_right, target_right));
                        }
                        self.reasoning().affine_target_disposition(
                            &members,
                            &state.facts,
                            &state.affine,
                        ) == TargetDisposition::Refuted
                    };
                let certificate_sum = if proof.uses.is_empty() || source_failure.is_some() {
                    None
                } else {
                    Some(certificate_premises.as_deref().map_or(
                        Err((SourceProofCertificateFailure::FormationCapacity, 0)),
                        source_proof_sum,
                    ))
                };

                // Every written `use` is proved against the same pre-proof
                // program point. No premise established by this statement can
                // help another premise in the same statement.
                let premise_results = self.reasoning().source_proof_premise_results(
                    &premises,
                    &named_premises,
                    &published_premises,
                    &state.affine,
                    &state.facts,
                );
                let certificate_failure = certificate_sum
                    .as_ref()
                    .and_then(|sum| sum.as_ref().err().copied());
                let certificate_failure_kind = certificate_failure.map(|(failure, _)| failure);
                let certificate_failure_use_index =
                    certificate_failure.map(|(_, use_index)| use_index);
                let first_unproved_premise =
                    premise_results
                        .iter()
                        .position(|proved| !proved)
                        .map(|index| {
                            u32::try_from(index)
                                .expect("source-proof use index fits the u32 identity")
                        });
                let residual = if proof.uses.is_empty() {
                    Ok(target_proved)
                } else if target_failure.is_some()
                    || source_failure.is_some()
                    || certificate_failure_kind.is_some()
                    || first_unproved_premise.is_some()
                {
                    Ok(false)
                } else {
                    match (
                        target.as_ref(),
                        certificate_sum.as_ref().and_then(|sum| sum.as_ref().ok()),
                    ) {
                        (Some(target), Some(sum)) => {
                            // [INV-1] every member of the batch is closed by
                            // the one written certificate.
                            let forward = self.reasoning().source_proof_certificate_residual(
                                target,
                                sum,
                                &state.affine,
                                &state.facts,
                            );
                            match (&forward, partner.as_ref()) {
                                (Ok(true), Some(partner)) => {
                                    self.reasoning().source_proof_certificate_residual(
                                        partner,
                                        sum,
                                        &state.affine,
                                        &state.facts,
                                    )
                                }
                                _ => forward,
                            }
                        }
                        _ => Err(SourceProofCertificateFailure::FormationCapacity),
                    }
                };
                let residual_failure = residual.as_ref().err().copied();
                let check = SourceProofCheck {
                    premises: premise_results,
                    first_unproved_premise,
                    combination: residual.unwrap_or(false),
                    target_failure,
                    source_failure,
                    source_failure_use_index,
                    certificate_failure: certificate_failure_kind,
                    certificate_failure_use_index,
                    residual_failure,
                    redundant,
                    target_refuted,
                };

                let lost_header = if !certificate_written
                    && !target_proved
                    && !target_refuted
                    && target_failure.is_none()
                {
                    let goals = target
                        .iter()
                        .map(|target| target_goal(target, target_right))
                        .chain(
                            partner
                                .iter()
                                .map(|partner| target_goal(partner, partner_right)),
                        )
                        .collect::<Vec<_>>();
                    if goals.is_empty() {
                        None
                    } else {
                        self.reasoning().explain_lost_header(state, &goals)
                    }
                } else {
                    None
                };
                // A participating function may defer this target. Publication
                // follows its own proof point; acceptance still owes the record.
                if let Some(target) = target
                    && (check.discharged() || self.input.range_participant)
                {
                    for inequality in std::iter::once(target.clone()).chain(partner) {
                        state.affine.facts.push(ActiveAffineFact {
                            inequality,
                            evidence: AffineFactEvidence::Source(
                                SourceAffineFactRef::SourceProof { source_ordinal },
                            ),
                        });
                    }
                    state
                        .affine
                        .published_invariants
                        .insert(proof.declaration, target);
                    if let Some(event) = self
                        .reasoning()
                        .establish_invariant_l0(written_target, &mut state.facts)
                    {
                        self.vocabulary.invariant_events.push((
                            event,
                            super::super::reliance::InvariantSource::SourceProof(source_ordinal),
                        ));
                    }
                }
                self.output.source_proof_derivations.push(auto_derivations);
                self.output.source_proofs.push(SourceProofOutcome {
                    node_path: proof.node_path.clone(),
                    use_node_paths: proof
                        .uses
                        .iter()
                        .map(|written_use| written_use.node_path.clone())
                        .collect(),
                    source_ordinal,
                    name: proof.name.clone(),
                    certificate_written,
                    check,
                    lost_header,
                });
                true
            }
            CheckedStatement::Return {
                node_path,
                value,
                drops: _,
            } => {
                let multiple = self.input.function.postconditions.iter().any(|clause| {
                    clause.selected_returns.iter().any(|selected| {
                        selected.statement == *node_path && selected.values.len() > 1
                    })
                });
                let returned = match value {
                    CheckedExpression::ConstructStruct { fields, .. } if multiple => {
                        fields.iter().collect::<Vec<_>>()
                    }
                    _ => vec![value],
                };
                let mut results = returned
                    .iter()
                    .map(|value| {
                        if self.input.needs_return_result(value.ty()) {
                            self.capture_result(node_path, value, state)
                        } else {
                            Vec::new()
                        }
                    })
                    .collect::<Vec<_>>();

                let affine_result = self
                    .reasoning()
                    .affine_pure_expression_form(value, &mut state.affine);
                // [FN-9, ENT-6] each evaluated ordinal's image is formed from
                // the entering values, as a `let` initializer's is.
                let returned_images = returned
                    .iter()
                    .enumerate()
                    .map(|(ordinal, returned)| {
                        let ordinal = u32::try_from(ordinal)
                            .expect("a return writes fewer than u32::MAX results");
                        if self.input.evaluated_return(node_path, ordinal) {
                            self.reasoning()
                                .affine_expression_form(returned, &mut state.affine)
                        } else {
                            None
                        }
                    })
                    .collect::<Vec<_>>();
                // [FN-9] the relation is queried "immediately before return
                // transfer and edge cleanup": the returned value's own
                // consume is that transfer, so it has not happened at the
                // query point and its kills are applied after. Nothing reads
                // the state between the two, because a return has no normal
                // continuation.
                //
                // [MSR-3] a call in return position is not that transfer. The
                // exit-state measure of a written reference parameter
                // "evaluates over that parameter's resolved referent
                // immediately before each selected return, after the return's
                // ordinary effects and kills", and a call's projected writes
                // and its published exit relation are exactly those effects
                // [CALL-6]. Judging the clause before them read the referent's
                // entry state at the exit, which made `p^.len ==
                // entry(p)^.len` hold over a callee that had just
                // changed it.
                let judgment = if matches!(value, CheckedExpression::UserCall { .. }) {
                    self.expression_effects(value, state)
                } else {
                    self.judge_expression(value, state)
                };
                let mut events = Vec::new();
                if !matches!(value, CheckedExpression::UserCall { .. }) {
                    self.input.collect_expression_kills(value, &mut events);
                }
                for (returned, result) in returned.iter().zip(&mut results) {
                    if !self.input.needs_return_result(returned.ty())
                        && judgment.prepared_call.is_none()
                    {
                        continue;
                    }
                    // Every ordinal sees the complete return expression's
                    // effects. A clause selects only its own Result context.
                    self.reasoning()
                        .finish_result(value, &judgment, result, state);
                }
                // [FN-9, ENT-3, ENT-6] a returned computed integer expression
                // gives the return's evaluated value, bound exactly as an
                // ordinary `let` of that expression binds its binding: after
                // the expression's own obligations, in the state it is
                // evaluated in, with the L0 image, the affine value image, a
                // captured division and a matched product's bound. Only an
                // ordinal some clause reads through it is bound.
                if judgment.reached {
                    for (ordinal, (returned, image)) in
                        returned.iter().zip(returned_images).enumerate()
                    {
                        let ordinal = u32::try_from(ordinal)
                            .expect("a return writes fewer than u32::MAX results");
                        let Some(ty) = fragment_type(returned.ty())
                            .filter(|_| self.input.evaluated_return(node_path, ordinal))
                        else {
                            continue;
                        };
                        let division = self.establish_value_image(
                            node_path,
                            ValueImage::Returned {
                                statement: node_path,
                                ordinal,
                            },
                            returned,
                            &mut state.facts,
                            &mut None,
                        );
                        let term = self.vocabulary.returned_value_term(node_path, ordinal, ty);
                        let image = image.unwrap_or_else(|| self.vocabulary.new_affine_atom(ty));
                        state
                            .affine
                            .measure_atoms
                            .get_mut()
                            .insert(term, image.clone());
                        if let Some(established) = division
                            && let Some((dividend, divisor)) = self
                                .reasoning()
                                .unsigned_division_operand_forms(returned, &mut state.affine)
                        {
                            self.vocabulary.establish_unsigned_division_image(
                                &image,
                                &dividend,
                                &divisor,
                                established,
                                &mut state.affine,
                            );
                        }
                        self.establish_unsigned_division_product(
                            &image,
                            returned,
                            &mut state.affine,
                        );
                    }
                }

                // [TYPE-11] a return inside an atomic block leaves it.
                self.judge_atomic_exit(node_path, state);
                self.judge_postcondition_places(node_path, state, &results);
                self.judging().judge_postcondition_return(
                    node_path,
                    state,
                    affine_result.as_ref(),
                    judgment.reached,
                    &results,
                    &returned,
                );
                self.apply_kills(state, &events);
                false
            }
            CheckedStatement::Give {
                node_path,
                value,
                drops: _,
            } => {
                // [GIVE-1, MSR-3] a value carrier mints its placements before
                // the give's own kills, as the initializer of a `let` does.
                let carrier = self
                    .frames
                    .gives
                    .last()
                    .is_some_and(|frame| value_carrier(frame.result_mode, frame.result_type, value))
                    .then(|| self.reasoning().mint_value_carrier(node_path, value, state));
                let retain_result = self
                    .frames
                    .gives
                    .last()
                    .is_none_or(|frame| self.input.needs_result(frame.binding, value.ty()));
                let mut result = if retain_result {
                    self.capture_result(node_path, value, state)
                } else {
                    Vec::new()
                };
                let judgment = self.expression_effects(value, state);
                if retain_result || judgment.prepared_call.is_some() {
                    self.reasoning()
                        .finish_result(value, &judgment, &mut result, state);
                }
                // [TYPE-11] a give to a value initializer around an atomic
                // block leaves the block.
                if self
                    .frames
                    .atomic
                    .as_ref()
                    .is_some_and(|frame| self.frames.gives.len() <= frame.give_depth)
                {
                    self.judge_atomic_exit(node_path, state);
                }
                if let Some((scope_depth, loop_depth, binding, result_type)) =
                    self.frames.gives.last().map(|frame| {
                        (
                            frame.scope_depth,
                            frame.loop_depth,
                            frame.binding,
                            frame.result_type,
                        )
                    })
                {
                    let give_goal_origin = if judgment.reached && result_type == CheckedType::Bool {
                        self.input
                            .admitted_value_goal_expression(value)
                            .map(|origin| self.reasoning().intern_goal_expression(origin))
                    } else {
                        None
                    };
                    let delivery = Some(if judgment.reached {
                        let context = DeliveryImageContext {
                            statement: node_path,
                            receiver_binding: binding,
                            receiver_type: result_type,
                            scope_depth,
                            loop_depth,
                        };
                        match &carrier {
                            Some(carrier) => self.value_carrier_delivery_image(
                                value,
                                state,
                                context,
                                carrier,
                                judgment.prepared_call.as_ref(),
                            ),
                            None => self.value_delivery_image(value, state, context),
                        }
                    } else {
                        ProofFlowState::default()
                    });
                    let mut exit = state.clone();
                    if retain_result && !result.is_empty() {
                        exit.results.insert(binding, result);
                    }
                    self.exit_scopes_to(&mut exit, scope_depth);
                    self.exit_counted_loops_from(&mut exit, loop_depth);
                    if let Some(frame) = self.frames.gives.last_mut() {
                        frame.gives.push(exit);
                        frame.give_goal_origins.push(give_goal_origin);
                        if let Some(delivery) = delivery {
                            frame.delivery_images.push(delivery);
                            frame.delivery_edges.push(node_path.clone());
                        }
                    }
                }
                false
            }
            // [SHARE-2, SHARE-3] the target is read when the statement
            // begins; the binder then names a state no earlier fact
            // describes, since the state belongs to no binding and other
            // contexts' statements change it between atomic statements. The
            // block runs at the point the statement takes effect, where the
            // guard is true, so the guard enters it as the true arm of a
            // Bool condition does; an evaluation that read false left no
            // fact behind, since the guard writes nothing and the state is
            // described afresh. The block is an ordinary scope the binder
            // leaves with it.
            CheckedStatement::Atomic {
                node_path,
                targets,
                guard,
                body,
                ..
            } => {
                let invariants = targets
                    .iter()
                    .flat_map(|t| t.invariants.iter().cloned())
                    .collect::<Vec<_>>();
                for key in targets
                    .iter()
                    .flat_map(crate::semantic::CheckedTarget::expressions)
                {
                    let _ = self.expression_effects(key, state);
                }
                let _ = self
                    .judging()
                    .judge_atomic_target_separations(node_path, state);
                let outer_scope_depth = self.frames.scopes.len();
                self.frames
                    .scopes
                    .push(targets.iter().map(|t| t.binding).collect());
                // [SHARE-2] an entry binding over a key set names one entry
                // for each of the set's keys, so `e^.len == k.len` holds
                // where the block begins.
                for entry in targets {
                    let (
                        crate::semantic::CheckedTargetKind::MapSet(set),
                        CheckedType::Entries { .. },
                    ) = (&entry.kind, entry.referent)
                    else {
                        continue;
                    };
                    let Some(keys) = key_set_place(set) else {
                        continue;
                    };
                    let targets_root = CheckedContainerRoot {
                        root: PlaceRoot::Binding(entry.binding),
                        path: Vec::new(),
                        ty: entry.referent,
                        proof_base: None,
                    };
                    let left = self.reasoning().place_measure_term(
                        CheckedMeasure::Length,
                        container_root_path(&targets_root),
                        MeasuredKind::Entries,
                        None,
                    );
                    let right = self.reasoning().place_measure_term(
                        CheckedMeasure::Length,
                        keys,
                        MeasuredKind::KeySet,
                        None,
                    );
                    let event = self
                        .vocabulary
                        .proof_event(FlowEventKind::S1, Some(&entry.node_path));
                    state.facts.establish(
                        &Relation::Equal {
                            left,
                            right,
                            difference: 0,
                        },
                        &mut self.vocabulary.derivations,
                        event,
                    );
                }
                if let Some(guard) = guard {
                    let judgment = self.expression_effects(guard, state);
                    if judgment.reached {
                        let facts = self.reasoning().arm_facts(
                            guard,
                            crate::semantic::CheckedEnumType::Bool,
                            &state.facts,
                        );
                        let event =
                            (!facts.goals.is_empty() || facts.comparison.is_some()).then(|| {
                                self.vocabulary
                                    .proof_event(FlowEventKind::S1, facts.node_path.as_ref())
                            });
                        let held = CheckedMatchArm {
                            node_path: node_path.clone(),
                            label: "atomic guard".to_owned(),
                            selection: CheckedMatchSelection::Variant(1),
                            binders: Vec::new(),
                            covered: Vec::new(),
                            body: Vec::new(),
                            fallthrough_drops: Vec::new(),
                        };
                        self.judging()
                            .establish_arm_entry(&held, &facts, &mut state.facts, event);
                    }
                }
                // [TYPE-11] the state's type invariants hold where the block
                // begins, as the guard does.
                for invariant in &invariants {
                    let event = self
                        .vocabulary
                        .proof_event(FlowEventKind::S1, Some(&invariant.requires_clause));
                    self.judging().establish_body_goal(
                        invariant.goal.root.clone(),
                        &mut state.facts,
                        event,
                    );
                }
                // [TYPE-11, ENT-2] the rebinding the checker found under the
                // draft's rules, of the target whose state carries the
                // invariants. A state that settles once carries none, so
                // rebinding its binding leaves nothing unproved.
                let mut carrying = targets.iter().filter(|target| !target.invariants.is_empty());
                let rebound = carrying.find_map(|target| {
                    target.rebound.as_ref().map(|rebinding| ReboundBinding {
                        name: self.input.binding_name(target.binding),
                        rebinding: rebinding.clone(),
                    })
                });
                let enclosing = self.frames.atomic.replace(AtomicFrame {
                    loop_depth: self.frames.loops.len(),
                    give_depth: self.frames.gives.len(),
                    invariants: invariants.clone(),
                    rebound,
                });
                let continues = self.walk_sequence(body, state, frontier, false);
                if continues {
                    self.seal_frontier(state, frontier);
                    self.judge_atomic_exit(node_path, state);
                    self.exit_scopes_to(state, outer_scope_depth);
                }
                self.frames.atomic = enclosing;
                self.frames.scopes.pop();
                continues
            }
            CheckedStatement::Break {
                node_path, target, ..
            }
            | CheckedStatement::Continue {
                node_path, target, ..
            } => {
                let is_continue = matches!(statement, CheckedStatement::Continue { .. });
                if let Some(position) = self
                    .frames
                    .loops
                    .iter()
                    .rposition(|frame| frame.id == *target)
                {
                    // Atomic restoration is a real judgment, so it seals a
                    // pending frontier before the transfer leaves that block.
                    if self
                        .frames
                        .atomic
                        .as_ref()
                        .is_some_and(|frame| position < frame.loop_depth)
                    {
                        self.seal_frontier(state, frontier);
                        self.judge_atomic_exit(node_path, state);
                    }
                    let mut edges = std::mem::take(frontier);
                    if edges.is_empty() {
                        edges.push(FlowEdge {
                            site: node_path.clone(),
                            branch: self.frames.branches.join(" / "),
                            route: super::super::LoopInductionRoute::Fallthrough,
                            state: state.clone(),
                        });
                    }
                    let depth = self.frames.loops[position].scope_depth
                        + usize::from(
                            is_continue && self.frames.loops[position].counted_binder.is_some(),
                        );
                    for mut edge in edges {
                        self.exit_scopes_to(&mut edge.state, depth);
                        self.exit_counted_loops_from(
                            &mut edge.state,
                            position + usize::from(is_continue),
                        );
                        if is_continue {
                            edge.route = super::super::LoopInductionRoute::Continue {
                                statement: node_path.clone(),
                            };
                            self.frames.loops[position].continues.push(edge);
                        } else {
                            self.frames.loops[position].break_sites.push(edge.site);
                            self.frames.loops[position].breaks.push(edge.state);
                        }
                    }
                }
                false
            }
            CheckedStatement::Match {
                condition,
                scrutinee,
                match_type,
                arms,
                ..
            } => {
                // [MSR-3] the payload placement is minted before the `match`
                // consumes its scrutinee, because the datums it forms are the
                // measures the payload had immediately before that consume.
                let payload = match match_type {
                    CheckedMatchType::Enum(enum_type) => self
                        .reasoning()
                        .mint_payload_placements(scrutinee, *enum_type, state),
                    CheckedMatchType::Integer(_) => Vec::new(),
                };
                let mut result = expression_node_path(scrutinee)
                    .cloned()
                    .map(|site| self.capture_result(&site, scrutinee, state))
                    .unwrap_or_default();
                let judgment = self.expression_effects(scrutinee, state);
                self.reasoning()
                    .finish_result(scrutinee, &judgment, &mut result, state);
                let facts = if judgment.reached {
                    self.reasoning()
                        .match_arm_facts(scrutinee, *match_type, arms, &state.facts)
                } else {
                    ArmFacts::default()
                };
                if let Some(site) = condition {
                    self.judging().judge_condition(site, &facts, state);
                }
                let mut exits = Vec::new();
                for arm in arms {
                    let payload = payload.iter().find(|payload| {
                        arm.selection == CheckedMatchSelection::Variant(payload.tag)
                    });
                    exits.extend(self.walk_arm(arm, state, &facts, payload, &result));
                }
                if exits.is_empty() {
                    false
                } else {
                    *frontier = exits;
                    true
                }
            }
            CheckedStatement::ValueMatchLet {
                node_path,
                condition,
                binding,
                result_type,
                result_mode,
                scrutinee,
                match_type,
                arms,
                ..
            } => {
                // [MSR-3] the payload placement is minted before the `match`
                // consumes its scrutinee, because the datums it forms are the
                // measures the payload had immediately before that consume.
                let payload = match match_type {
                    CheckedMatchType::Enum(enum_type) => self
                        .reasoning()
                        .mint_payload_placements(scrutinee, *enum_type, state),
                    CheckedMatchType::Integer(_) => Vec::new(),
                };
                let mut result = self.capture_result(node_path, scrutinee, state);
                let judgment = self.expression_effects(scrutinee, state);
                self.reasoning()
                    .finish_result(scrutinee, &judgment, &mut result, state);
                let facts = if judgment.reached {
                    self.reasoning()
                        .match_arm_facts(scrutinee, *match_type, arms, &state.facts)
                } else {
                    ArmFacts::default()
                };
                if let Some(site) = condition {
                    self.judging().judge_condition(site, &facts, state);
                }
                self.frames.gives.push(GiveFrame {
                    scope_depth: self.frames.scopes.len(),
                    loop_depth: self.frames.loops.len(),
                    node_path: node_path.clone(),
                    binding: *binding,
                    result_type: *result_type,
                    result_mode: *result_mode,
                    gives: Vec::new(),
                    give_goal_origins: Vec::new(),
                    delivery_images: Vec::new(),
                    delivery_edges: Vec::new(),
                });
                for arm in arms {
                    // Every delivering path leaves by `give`; an arm's
                    // fall-through state contributes nothing [GIVE-1].
                    let payload = payload.iter().find(|payload| {
                        arm.selection == CheckedMatchSelection::Variant(payload.tag)
                    });
                    let _ = self.walk_arm(arm, state, &facts, payload, &result);
                }
                let frame = self
                    .frames
                    .gives
                    .pop()
                    .expect("checked value initializer has one active give frame");
                self.declare(*binding);
                if frame.gives.is_empty() {
                    return false;
                }
                *state = self.join_with_transport(&frame.gives, &frame.delivery_edges);
                if self.input.affine_binding_type(*binding).is_some()
                    && let Some(value) = self.vocabulary.affine_unknown_integer(*result_type)
                {
                    state.affine.values.insert(*binding, value);
                }
                record_value_initializer_origin(&frame, &mut state.facts);
                self.vocabulary.establish_value_delivery_join(&frame, state);
                true
            }
            CheckedStatement::Loop {
                id,
                node_path,
                invariants,
                body,
                ..
            } => {
                for invariant in invariants {
                    self.judge_affine_relation_subscripts(&invariant.relation, state);
                }
                let base = self
                    .reasoning()
                    .prove_loop_invariant_bases(invariants, state);
                let base_batch = base
                    .iter()
                    .all(|batch| batch.disposition == TargetDisposition::Proved);

                // The generic header starts from the preheader minus every
                // fact a continuing kill may invalidate. Invariants then add
                // precisely the author-written induction hypotheses whose
                // complete base batch succeeded.
                let mut kills = LoopKills::default();
                self.input.collect_continuing_loop_kills(
                    body,
                    true,
                    &mut LoopReachability::for_loop(*id),
                    &mut kills,
                );
                self.reasoning().apply_loop_kills(state, &kills, None);
                self.reasoning()
                    .activate_loop_invariant_batch(*id, invariants, base_batch, state);
                let head_entry_images = state.entry_images.clone();
                self.frames.loops.push(LoopFrame {
                    id: *id,
                    invariant_declarations: invariants
                        .iter()
                        .map(|invariant| invariant.declaration)
                        .collect(),
                    templates: if base_batch {
                        invariants.clone()
                    } else {
                        Vec::new()
                    },
                    scope_depth: self.frames.scopes.len(),
                    counted_binder: None,
                    invariant_atoms: HashSet::new(),
                    capture_path: None,
                    breaks: Vec::new(),
                    break_sites: Vec::new(),
                    continues: Vec::new(),
                });
                let mut body_state = state.clone();
                let outer_continuing = std::mem::take(&mut body_state.continuing);
                let mut body_frontier = Vec::new();
                let body_falls_through = self.walk_block(body, &mut body_state, &mut body_frontier);

                let mut backedges = std::mem::take(
                    &mut self.frames.loops.last_mut().expect("active loop").continues,
                );
                if body_falls_through {
                    if body_frontier.is_empty() {
                        body_frontier.push(FlowEdge {
                            site: node_path.clone(),
                            branch: self.frames.branches.join(" / "),
                            route: super::super::LoopInductionRoute::Fallthrough,
                            state: body_state,
                        });
                    }
                    backedges.extend(body_frontier);
                }
                backedges.sort_by(|a, b| a.site.components().cmp(b.site.components()));
                let batches =
                    self.prove_induction_frontier(*id, invariants, &backedges, None, &kills);
                self.judging()
                    .record_loop_invariant_outcomes(*id, invariants, &base, &batches, None);

                // Each break state already left the loop's name scope in
                // `exit_counted_loops_from`; its header conclusions stay.
                let frame = self.frames.loops.pop();
                let (breaks, break_sites, templates) = frame
                    .map(|frame| (frame.breaks, frame.break_sites, frame.templates))
                    .unwrap_or_default();
                let has_breaks = !breaks.is_empty();
                // [FN-1, ENT-5] only breaks resolved to this loop reach its
                // continuation; an empty join has no continuing path.
                *state = self.join_with_transport(&breaks, &[]);
                self.reasoning().record_exit_header_losses(
                    state,
                    &breaks,
                    &break_sites,
                    &templates,
                );
                if !has_breaks {
                    state.entry_images = head_entry_images;
                }
                record_continuing(&mut state.continuing, &outer_continuing);
                has_breaks
            }
            CheckedStatement::CountedRange {
                id,
                node_path,
                binder,
                lower,
                upper,
                invariants,
                body,
                backedge_drops: _,
            } => {
                let occurrence = self.vocabulary.encountered_counted;
                self.vocabulary.encountered_counted = self
                    .vocabulary
                    .encountered_counted
                    .checked_add(1)
                    .expect("counted statements exceed the u32 identity space");
                // [FN-1, ENT-3 S11]: evaluate each endpoint exactly once,
                // left to right, then install the private captures and the
                // compiler-updated binder in a construct-owned fact scope.
                let lower_affine = self
                    .reasoning()
                    .affine_expression_form(lower, &mut state.affine);
                let _ = self.expression_effects(lower, state);
                // Capture the upper endpoint after lower-endpoint effects even
                // when no current proof consumes its affine image.  This
                // preserves FN-1 evaluation order and therefore deterministic
                // atom identities for every later program-point value.
                let upper_affine = self
                    .reasoning()
                    .affine_expression_form(upper, &mut state.affine);
                let _ = self.expression_effects(upper, state);
                let outer_scope_depth = self.frames.scopes.len();
                self.frames.scopes.push(vec![*binder]);
                let range_path = node_path.components().to_vec();
                let preheader_event = self
                    .vocabulary
                    .proof_event(FlowEventKind::S11, Some(node_path));
                let counted_terms = self.reasoning().establish_counted_preheader(
                    &range_path,
                    *binder,
                    lower,
                    upper,
                    &mut state.facts,
                    preheader_event,
                );
                // S11 fixes the complete post-capture closure before
                // continuing kills are subtracted. This preserves sound
                // snapshot consequences without rereading a mutable endpoint
                // on later iterations.
                let snapshot = self
                    .vocabulary
                    .derivations
                    .event(FlowEventKind::Snapshot, None);
                state.facts = materialize_counted_preheader_at(
                    &state.facts,
                    &self.vocabulary.terms,
                    &self.vocabulary.goals,
                    &mut self.vocabulary.derivations,
                    snapshot,
                );
                let counted = capture_counted_preheader(counted_terms, &state.facts);
                let binder_affine = lower_affine
                    .clone()
                    .or_else(|| self.reasoning().new_affine_binding_atom(*binder))
                    .expect("a checked counted binder has one u64 affine value");
                state.affine.values.insert(*binder, binder_affine);

                let lower_le_upper = lower_affine.as_ref().and_then(|lower| {
                    upper_affine.as_ref().and_then(|upper| {
                        AffineInequality::from_forms(lower, upper, &mut AffineCheckState::new())
                            .ok()
                    })
                });
                let lower_le_upper = lower_le_upper.as_ref().is_some_and(|target| {
                    self.reasoning()
                        .prove(
                            ProofContext::new(&state.facts, &state.affine),
                            ProofGoal::Affine {
                                inequality: target,
                                right: None,
                            },
                        )
                        .disposition
                        == ProofDisposition::Proved
                });

                for invariant in invariants {
                    self.judge_affine_relation_subscripts(&invariant.relation, state);
                }
                let base = self
                    .reasoning()
                    .prove_loop_invariant_bases(invariants, state);
                let base_batch = base
                    .iter()
                    .all(|batch| batch.disposition == TargetDisposition::Proved);

                let mut kills = LoopKills::default();
                self.input.collect_continuing_loop_kills(
                    body,
                    true,
                    &mut LoopReachability::for_loop(*id),
                    &mut kills,
                );
                // [ENT-5] the header's binder is any value of its range,
                // whether or not a path of the body reaches the hidden
                // update: iterations that overlap [PAR-2] each start with
                // their own.
                kills.push_event_group(vec![KillEvent::Write {
                    place: ResolvedPlace {
                        atomic_aliases: Vec::new(),
                        root: PlaceRoot::Binding(*binder),
                        path: Vec::new(),
                    },
                    element: false,
                    source: node_path.clone(),
                    relocation: false,
                    narrowed: None,
                }]);
                kills.set_bindings.insert(*binder);
                self.reasoning()
                    .apply_loop_kills(state, &kills, Some(snapshot));

                let invariant_atoms = state
                    .affine
                    .values
                    .values()
                    .chain(state.affine.opaque_values.values())
                    .chain(state.affine.measure_atoms.borrow().values())
                    .flat_map(|form| form.terms().iter().map(|coefficient| coefficient.term()))
                    .collect();

                // Values killed by a possible continuing iteration now read
                // as fresh header atoms.  The written expressions themselves
                // are unchanged; only their program-point value images differ
                // from the base targets above.
                let header_binder = self
                    .reasoning()
                    .new_affine_binding_atom(*binder)
                    .expect("a checked counted binder has one u64 affine value");
                state.affine.values.insert(*binder, header_binder);
                self.reasoning()
                    .activate_loop_invariant_batch(*id, invariants, base_batch, state);

                let head = state.clone();
                let invariant_declarations = invariants
                    .iter()
                    .map(|invariant| invariant.declaration)
                    .collect::<Vec<_>>();
                self.frames.loops.push(LoopFrame {
                    id: *id,
                    invariant_declarations: invariant_declarations.clone().into_boxed_slice(),
                    templates: if base_batch {
                        invariants.clone()
                    } else {
                        Vec::new()
                    },
                    scope_depth: outer_scope_depth,
                    counted_binder: Some(*binder),
                    invariant_atoms,
                    capture_path: Some(range_path.clone()),
                    breaks: Vec::new(),
                    break_sites: Vec::new(),
                    continues: Vec::new(),
                });
                let mut body_state = head.clone();
                let outer_continuing = std::mem::take(&mut body_state.continuing);
                let body_event = self
                    .vocabulary
                    .proof_event(FlowEventKind::S11, Some(node_path));
                let counted = self.vocabulary.establish_counted_body_entry(
                    node_path,
                    counted,
                    &mut body_state.facts,
                    body_event,
                );
                self.judging()
                    .retain_counted_derivations(occurrence, counted);
                let mut body_frontier = Vec::new();
                let body_falls_through = self.walk_block(body, &mut body_state, &mut body_frontier);

                let mut backedges = std::mem::take(
                    &mut self
                        .frames
                        .loops
                        .last_mut()
                        .expect("active counted loop")
                        .continues,
                );
                if body_falls_through {
                    if body_frontier.is_empty() {
                        body_frontier.push(FlowEdge {
                            site: node_path.clone(),
                            branch: self.frames.branches.join(" / "),
                            route: super::super::LoopInductionRoute::Fallthrough,
                            state: body_state,
                        });
                    }
                    backedges.extend(body_frontier);
                }
                backedges.sort_by(|a, b| a.site.components().cmp(b.site.components()));
                let batches = self.prove_induction_frontier(
                    *id,
                    invariants,
                    &backedges,
                    Some(*binder),
                    &kills,
                );
                self.judging().record_loop_invariant_outcomes(
                    *id,
                    invariants,
                    &base,
                    &batches,
                    Some((*binder, lower)),
                );
                let step_batch = batches.iter().all(|batch| {
                    batch
                        .members
                        .iter()
                        .all(|member| member.disposition == TargetDisposition::Proved)
                });
                let hidden_update = batches.iter().all(|batch| batch.hidden_update.is_some());
                let export = lower_le_upper && base_batch && step_batch && hidden_update;
                // Each break state already left the loop's name scope in
                // `exit_counted_loops_from`; its header conclusions stay.
                let frame = self.frames.loops.pop();
                let (breaks, break_sites, templates) = frame
                    .map(|frame| (frame.breaks, frame.break_sites, frame.templates))
                    .unwrap_or_default();

                // Unlike an ordinary loop, the real false-header edge always
                // contributes. Binder and captures leave scope before it or
                // a matching break reaches the continuation.
                let mut exhaustion = head;
                if let Some(upper_affine) = &upper_affine
                    && export
                {
                    let mut normalized = exhaustion.affine.clone();
                    normalized.values.insert(*binder, upper_affine.clone());
                    for (source_ordinal, invariant) in invariants.iter().enumerate() {
                        let Some(inequality) = self.reasoning().checked_loop_invariant_inequality(
                            invariant,
                            &mut normalized,
                            &mut AffineCheckState::new(),
                        ) else {
                            continue;
                        };
                        let partner = self
                            .reasoning()
                            .checked_affine_relation_partner(
                                &invariant.relation,
                                &mut normalized,
                                &mut AffineCheckState::new(),
                            )
                            .and_then(Result::ok);
                        for inequality in std::iter::once(inequality).chain(partner) {
                            if !affine_fact_uses_only_outer_values(
                                &inequality,
                                &normalized,
                                *binder,
                            ) {
                                continue;
                            }
                            let fact = ActiveAffineFact {
                                inequality,
                                evidence: AffineFactEvidence::Source(
                                    SourceAffineFactRef::LoopInvariant(SourceLoopInvariantRef {
                                        loop_id: *id,
                                        source_ordinal: u32::try_from(source_ordinal)
                                            .expect("loop invariant ordinal exceeds u32"),
                                    }),
                                ),
                            };
                            exhaustion.affine.facts.push(fact);
                        }
                    }
                }
                expire_loop_invariant_names(&mut exhaustion.affine, &invariant_declarations);
                self.exit_scopes_to(&mut exhaustion, outer_scope_depth);
                self.vocabulary
                    .exit_counted_capture_scope(&mut exhaustion, &range_path);
                let mut exits = Vec::with_capacity(1 + breaks.len());
                exits.push(exhaustion);
                exits.extend(breaks);
                self.frames.scopes.pop();
                *state = self.join_with_transport(&exits, &[]);
                let mut exit_sites = Vec::with_capacity(1 + break_sites.len());
                exit_sites.push(node_path.clone());
                exit_sites.extend(break_sites);
                self.reasoning()
                    .record_exit_header_losses(state, &exits, &exit_sites, &templates);
                record_continuing(&mut state.continuing, &outer_continuing);
                true
            }
        }
    }

    /// Walks one match arm from `entry`; establishes the arm-entry facts the
    /// scrutinee admits, applies the arm's scope-exit kills on fall-through,
    /// and returns the arm-exit state when the arm reaches the continuation.
    pub(super) fn walk_arm(
        &mut self,
        arm: &CheckedMatchArm,
        entry: &ProofFlowState,
        facts: &ArmFacts,
        payload: Option<&PayloadPlacement>,
        results: &[ResultEvidence],
    ) -> Vec<FlowEdge> {
        let mut state = entry.clone();
        let mut frontier = Vec::new();
        self.frames.branches.push(arm.label.clone());
        let s1_event =
            (!facts.goals.is_empty() || facts.comparison.is_some() || facts.integer.is_some())
                .then(|| {
                    self.vocabulary.proof_event(
                        if facts.integer.is_some() {
                            FlowEventKind::S17
                        } else {
                            FlowEventKind::S1
                        },
                        facts.node_path.as_ref(),
                    )
                });
        self.judging()
            .establish_arm_entry(arm, facts, &mut state.facts, s1_event);
        // [MSR-3] the payload placement's second half: on the arm whose
        // variant carries the payload, the binder that names it has the
        // measures the payload had before the consume.
        if let Some(payload) = payload {
            for (field, carry) in &payload.carried {
                let Some(binder) = arm.binders.iter().find(|binder| binder.field == *field) else {
                    continue;
                };
                let destination = bound_place(binder.binding);
                self.reasoning().establish_measure_datums(
                    &binder.node_path,
                    destination,
                    None,
                    carry,
                    &mut state.facts,
                );
            }
        }
        // [ENT-5] the arm for a route's variant selects that route's
        // context onto the own binder of the routed field.
        for result in results {
            if arm.selection != CheckedMatchSelection::Variant(result.route.tag) {
                continue;
            }
            if let Some(binder) = arm.binders.iter().find(|binder| {
                binder.field == result.route.field && binder.mode == CheckedMode::Own
            }) {
                self.reasoning().select_result(
                    &binder.node_path,
                    result,
                    binder.binding,
                    &mut state,
                );
            }
        }
        self.frames
            .scopes
            .push(arm.binders.iter().map(|b| b.binding).collect());
        for binder in &arm.binders {
            if let CheckedType::Integer(ty) = binder.ty
                && matches!(binder.mode, CheckedMode::Own)
            {
                let value = self.vocabulary.new_affine_atom(ty);
                state.affine.values.insert(binder.binding, value);
            }
        }
        let continues = self.walk_sequence(&arm.body, &mut state, &mut frontier, false);
        if continues {
            let depth = self.frames.scopes.len() - 1;
            // [ENT-5] compiler-derived releases and lexical kills preserve
            // each pending input; cleanup does not publish a joined theorem.
            self.exit_frontier_scopes(&mut state, &mut frontier, depth);
            if frontier.is_empty() {
                frontier.push(FlowEdge {
                    site: arm.node_path.clone(),
                    branch: self.frames.branches.join(" / "),
                    route: super::super::LoopInductionRoute::Fallthrough,
                    state,
                });
            }
        }
        self.frames.scopes.pop();
        self.frames.branches.pop();
        if continues { frontier } else { Vec::new() }
    }
}

pub(super) fn expression_node_path(expression: &CheckedExpression) -> Option<&crate::NodePath> {
    expression.carrier()
}

impl Analyzer<'_, '_> {
    /// [REF-4, MSR-1, ENT-3.S6] one formation's length, `hi - lo`, on one
    /// place that names the formed range.
    ///
    /// A range's length depends on its two captured endpoints alone, so the
    /// same equality holds whichever place names it: the binding a `let` or
    /// `set` binds, and the anonymous range an argument forms, whose place is
    /// its source extended by the formation's own range step. Both receive
    /// the captured affine image and, where the difference is one
    /// difference-bound relation [ENT-4], the ordinary L0 equality, so a
    /// requirement relating two ranges formed at one call is judged as it is
    /// for two named ranges.
    pub(super) fn establish_range_length(
        &mut self,
        destination: ResolvedPlace,
        captured: CapturedRange,
        (start, end): (&CheckedExpression, &CheckedExpression),
        node_path: &crate::NodePath,
        state: &mut ProofFlowState,
    ) {
        let term = self.reasoning().establish_captured_range_length(
            destination,
            captured,
            &mut state.affine,
        );
        let Some(term) = term else {
            return;
        };
        let relation = captured_range_length_image(captured, &state.affine)
            .filter(|image| image.terms().is_empty())
            .map(|image| Relation::Equal {
                left: term,
                right: self
                    .vocabulary
                    .terms
                    .intern(TermKind::Constant(image.constant_value())),
                difference: 0,
            })
            .or_else(|| self.reasoning().range_length_relation(term, start, end));
        if let Some(relation) = relation {
            let formation = self
                .vocabulary
                .proof_event(FlowEventKind::S6, Some(node_path));
            state
                .facts
                .establish(&relation, &mut self.vocabulary.derivations, formation);
        }
    }
}

/// [GIVE-1] whether a `give` delivers as a value carrier [ENT-5]: an own
/// delivery whose type is no fragment integer. Only a nominal, a storage
/// shape or a key set has tracked places or measures below it [ENT-2]; the
/// image of any other such type relates no receiver term and is never formed.
fn value_carrier(mode: CheckedMode, ty: CheckedType, value: &CheckedExpression) -> bool {
    mode == CheckedMode::Own
        && value.ty() == ty
        && matches!(
            ty,
            CheckedType::Nominal(_)
                | CheckedType::Array { .. }
                | CheckedType::Buffer { .. }
                | CheckedType::Window { .. }
                | CheckedType::Segments { .. }
                | CheckedType::KeySet
        )
}
