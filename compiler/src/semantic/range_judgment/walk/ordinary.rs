//! Deferred ordinary records, proved before the operation or assumption they authorize.
use super::super::super::model::{CheckedLoopInvariant, CheckedProofUse, CheckedProofUseSource};
use super::*;

/// One written instance: the fact and the terms it is instantiated at.
type WrittenInstance = (FactId, Vec<Linear>, Vec<Linear>);
type Written = Vec<WrittenInstance>;

/// Each comparison's read origins, kept outside the solver's atom identity.
pub(super) struct GoalProof {
    pub(super) literals: Vec<Literal>,
    pub(super) reads: Vec<Vec<facts::ReadProvenance>>,
}

#[derive(Clone, Copy)]
pub(super) enum GoalReads<'a> {
    Shared(&'a [facts::ReadProvenance]),
    PerComparison(&'a [Vec<facts::ReadProvenance>]),
}

impl GoalReads<'_> {
    fn is_empty(self) -> bool {
        match self {
            Self::Shared(reads) => reads.is_empty(),
            Self::PerComparison(reads) => reads.iter().all(Vec::is_empty),
        }
    }
}

/// Forming a selected goal can fail before the solver sees it.
#[derive(Clone, Copy)]
pub(super) enum GoalFailure {
    Unrepresentable,
    Arithmetic,
}

impl Walker<'_> {
    /// Project a formal over the already evaluated actual value, without
    /// substituting caller binding identities into the callee's namespace.
    pub(super) fn goal_parameter(
        &mut self,
        state: &mut State,
        function: &CheckedFunction,
        values: &[Value],
        ordinal: usize,
        projections: &[super::super::super::goal::GoalProjection],
        ty: CheckedType,
    ) -> Option<Value> {
        use super::super::super::goal::GoalProjection;
        use super::super::super::places::CapturedTerm;
        let parameter = function.parameters.get(ordinal)?;
        let mut value = values.get(ordinal)?.clone();
        self.read_goal_argument(ordinal);
        let mut selected_type = parameter.ty;
        let mut range_referent = parameter.mode.is_range();
        // Only the formal reference's first dereference selects the actual
        // referent. Later dereferences select Box contents below that place.
        let projections = if parameter.mode.is_reference() {
            if let Some(rest) = projections.strip_prefix(&[GoalProjection::Deref]) {
                value = match value {
                    Value::Ref(View::Scalar(binding)) => state.values.get(&binding)?.clone(),
                    Value::Ref(View::Place(location)) => Value::Owned(state.resolve(&location)),
                    value @ Value::Ref(View::Run { .. } | View::Element { .. }) => value,
                    _ => return None,
                };
                rest
            } else {
                projections
            }
        } else {
            projections
        };
        for projection in projections {
            let index = match projection {
                GoalProjection::FormalSubscript { ordinal } => {
                    self.read_goal_argument(*ordinal as usize);
                    match values.get(*ordinal as usize)? {
                        Value::Int(value) => Some(value.clone()),
                        _ => return None,
                    }
                }
                GoalProjection::Subscript(index) => Some(match index.term {
                    CapturedTerm::Literal(value) => Linear::constant(i128::from(value)),
                    CapturedTerm::Binding(binding) => {
                        let ordinal = function
                            .parameters
                            .iter()
                            .position(|parameter| parameter.binding == binding)?;
                        self.read_goal_argument(ordinal);
                        let Value::Int(value) = values.get(ordinal)? else {
                            return None;
                        };
                        value.clone()
                    }
                    CapturedTerm::Const(declaration) => {
                        let value = &self
                            .constants
                            .iter()
                            .find(|item| item.declaration == declaration)?
                            .value;
                        let Value::Int(value) = constant(value) else {
                            return None;
                        };
                        value
                    }
                    CapturedTerm::Superseded(_)
                    | CapturedTerm::Place(_)
                    | CapturedTerm::SupersededPlace(_)
                    | CapturedTerm::Opaque => return None,
                }),
                _ => None,
            };
            if let Some(index) = index {
                value = self.goal_subscript(state, value, selected_type, index)?;
                selected_type = if range_referent {
                    range_referent = false;
                    selected_type
                } else {
                    match selected_type {
                        CheckedType::Segments { element } => CheckedType::Buffer { element },
                        CheckedType::Array { element, .. }
                        | CheckedType::Buffer { element }
                        | CheckedType::Window { element, .. } => {
                            *self.elements.get(element.0 as usize)?
                        }
                        _ => return None,
                    }
                };
                continue;
            }
            let (step, projected) = match (projection, selected_type) {
                (GoalProjection::Deref, CheckedType::Nominal(nominal)) => {
                    let CheckedNominalKind::Box { referent, .. } =
                        self.nominals.get(nominal.0 as usize)?.kind
                    else {
                        return None;
                    };
                    (Step::BoxContent, referent)
                }
                (GoalProjection::Field(field), CheckedType::Nominal(nominal)) => {
                    let CheckedNominalKind::Struct { fields } =
                        &self.nominals.get(nominal.0 as usize)?.kind
                    else {
                        return None;
                    };
                    (Step::Field(*field), fields.get(*field as usize)?.ty)
                }
                (GoalProjection::Payload { variant, field }, CheckedType::Nominal(nominal)) => {
                    let CheckedNominalKind::Enum { variants } =
                        &self.nominals.get(nominal.0 as usize)?.kind
                    else {
                        return None;
                    };
                    let ty = variants
                        .iter()
                        .find(|item| item.tag == *variant)?
                        .fields
                        .get(*field as usize)?
                        .ty;
                    (
                        Step::Payload {
                            variant: *variant,
                            field: *field,
                            variants: variants.len() as u32,
                        },
                        ty,
                    )
                }
                _ => return None,
            };
            selected_type = projected;
            value = match (value, step) {
                (
                    Value::Ref(View::Element {
                        container,
                        indices,
                        projection: Some(mut projection),
                        barrier,
                    }),
                    step,
                ) => {
                    projection.push(match step {
                        Step::Field(field) => CheckedRangeProjection::Field(field),
                        Step::BoxContent => CheckedRangeProjection::BoxContent,
                        Step::Payload {
                            variant,
                            field,
                            variants,
                        } => CheckedRangeProjection::Payload {
                            variant,
                            field,
                            variants,
                        },
                        _ => return None,
                    });
                    Value::Ref(View::Element {
                        container,
                        indices,
                        projection: Some(projection),
                        barrier,
                    })
                }
                (Value::Owned(location), step) => Value::Owned(location.child(step)),
                (Value::Struct(fields), Step::Field(field)) => fields.get(field as usize)?.clone(),
                (
                    Value::Variant {
                        variant, fields, ..
                    },
                    Step::Payload {
                        variant: selected,
                        field,
                        ..
                    },
                ) if variant == selected => fields.get(field as usize)?.clone(),
                _ => return None,
            };
        }
        match (value, ty) {
            (Value::Owned(location), CheckedType::Integer(_)) => {
                Some(self.read_location(state, &location, ty))
            }
            (
                Value::Ref(View::Element {
                    container,
                    indices,
                    projection: Some(projection),
                    barrier,
                }),
                CheckedType::Integer(ty),
            ) => {
                let version = state.version(&mut self.world, container);
                let value = self.world.read(version, indices, projection, Some(ty));
                self.record_read_provenance(&value, barrier.as_ref());
                Some(Value::Int(value))
            }
            (value, _) => Some(value),
        }
    }

    /// Both template encodings of a subscript select the same current element.
    pub(super) fn goal_subscript(
        &mut self,
        state: &mut State,
        value: Value,
        ty: CheckedType,
        index: Linear,
    ) -> Option<Value> {
        // As in path_target, retain the selected array's fixed extent before
        // projecting its element. Fact instances need this length to prove
        // their reads defined, including each nested subscript. A Run keeps
        // its captured extent: ty there can be the range's element type.
        if matches!(ty, CheckedType::Array { .. }) {
            let target = match &value {
                Value::Owned(location) | Value::Ref(View::Place(location)) => {
                    Some(Target::Location(location.clone()))
                }
                Value::Ref(View::Element {
                    container,
                    indices,
                    projection,
                    ..
                }) => Some(Target::Element {
                    container: *container,
                    indices: indices.clone(),
                    projection: projection.clone(),
                }),
                _ => None,
            };
            if let Some(target) = target {
                let _ = self.target_length(state, &target, ty);
            }
        }
        Some(match value {
            Value::Ref(View::Run {
                container,
                mut prefix,
                offset,
                barrier,
                projection,
                ..
            }) => {
                prefix.push(offset.plus(&index)?);
                Value::Ref(View::Element {
                    container,
                    indices: prefix,
                    projection: Some(projection),
                    barrier,
                })
            }
            Value::Ref(View::Element {
                container,
                mut indices,
                projection: Some(mut projection),
                barrier,
            }) => {
                projection.push(CheckedRangeProjection::Index(indices.len() as u32));
                indices.push(index);
                Value::Ref(View::Element {
                    container,
                    indices,
                    projection: Some(projection),
                    barrier,
                })
            }
            Value::Owned(location) | Value::Ref(View::Place(location)) => {
                let segments = matches!(ty, CheckedType::Segments { .. });
                let location = state.resolve(&location);
                let container =
                    state.container(&mut self.world, location, if segments { 2 } else { 1 })?;
                if segments {
                    let length = self.world.segment_length(
                        container,
                        state.generation(container),
                        index.clone(),
                    );
                    Value::Ref(View::Run {
                        container,
                        prefix: vec![index],
                        offset: Linear::constant(0),
                        length,
                        barrier: None,
                        projection: Vec::new(),
                    })
                } else {
                    Value::Ref(View::Element {
                        container,
                        indices: vec![index],
                        projection: Some(Vec::new()),
                        barrier: None,
                    })
                }
            }
            _ => return None,
        })
    }

    /// RANGE-2 has already selected comparisons and their conjunctions.
    /// Failure to reconstruct one here is an unrepresentable site, not an
    /// unsupported source goal shape.
    pub(super) fn goal_comparisons_with(
        &mut self,
        state: &mut State,
        expression: &super::super::super::goal::GoalExpression,
        function: &CheckedFunction,
        values: &[Value],
        argument_reads: &[Vec<facts::ReadProvenance>],
    ) -> Result<GoalProof, GoalFailure> {
        let previous_arguments = self.goal_argument_reads.replace(argument_reads.to_vec());
        let goal = self.form_goal_comparisons_with(state, expression, function, values);
        self.goal_argument_reads = previous_arguments;
        goal
    }

    fn read_goal_argument(&mut self, ordinal: usize) {
        if let Some(reads) = &mut self.goal_reads
            && let Some(arguments) = &self.goal_argument_reads
            && let Some(argument) = arguments.get(ordinal)
        {
            reads.extend(argument.iter().cloned());
        }
    }

    pub(super) fn record_read_provenance(
        &mut self,
        value: &Linear,
        barrier: Option<&RangeBarrier>,
    ) {
        if let Some(reads) = &mut self.goal_reads {
            reads.extend(value.terms.iter().map(|(atom, _)| facts::ReadProvenance {
                atom: *atom,
                frames: barrier.map_or_else(Vec::new, |barrier| barrier.frames.clone()),
            }));
        }
    }

    fn form_goal_comparisons_with(
        &mut self,
        state: &mut State,
        expression: &super::super::super::goal::GoalExpression,
        function: &CheckedFunction,
        values: &[Value],
    ) -> Result<GoalProof, GoalFailure> {
        use super::super::super::goal::{GoalExpression, GoalOperation};
        match expression {
            GoalExpression::Operation {
                row: GoalOperation::Boolean(CheckedBooleanOperation::And),
                arguments,
                ..
            } if arguments.len() == 2 => {
                let mut goals = GoalProof {
                    literals: Vec::new(),
                    reads: Vec::new(),
                };
                for argument in arguments {
                    let comparison =
                        self.form_goal_comparisons_with(state, argument, function, values)?;
                    goals.literals.extend(comparison.literals);
                    goals.reads.extend(comparison.reads);
                }
                Ok(goals)
            }
            _ => {
                let previous = self.goal_reads.replace(Vec::new());
                let literal = self.goal_literal_with(state, expression, function, values);
                let reads = self.goal_reads.take().unwrap_or_default();
                self.goal_reads = previous;
                literal.map(|literal| GoalProof {
                    literals: vec![literal],
                    reads: vec![reads],
                })
            }
        }
    }

    pub(super) fn has_ordinary(&self, site: &NodePath, subject: &ObligationSubject) -> bool {
        self.dry == 0
            && self.deferred.iter().any(|(index, _)| {
                let record = &self.function.obligations[*index];
                record.site == *site && record.subject == *subject
            })
    }

    /// Each comparison is one conclusion of the ordinary clause.
    pub(super) fn ordinary_goal(
        &mut self,
        state: &State,
        site: &NodePath,
        subject: &ObligationSubject,
        goals: Result<&[Literal], GoalFailure>,
        written: Option<&[WrittenInstance]>,
    ) {
        let reads = self.goal_reads.clone().unwrap_or_default();
        self.ordinary_goal_with_reads(
            state,
            site,
            subject,
            goals,
            written,
            GoalReads::Shared(&reads),
        );
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn ordinary_goal_with_reads(
        &mut self,
        state: &State,
        site: &NodePath,
        subject: &ObligationSubject,
        goals: Result<&[Literal], GoalFailure>,
        written: Option<&[WrittenInstance]>,
        reads: GoalReads<'_>,
    ) {
        if !self.has_ordinary(site, subject) {
            return;
        }
        let goals = match goals {
            Ok(goals) => Some(goals),
            Err(GoalFailure::Unrepresentable) => None,
            Err(GoalFailure::Arithmetic) => {
                self.ordinary_arithmetic_limit(site, subject);
                return;
            }
        };
        let counterexamples =
            goals.map(|goals| goals.iter().map(|goal| vec![negated(goal)]).collect());
        self.ordinary_counterexamples_with_reads(
            state,
            site,
            subject,
            counterexamples,
            written,
            reads,
            goals.unwrap_or_default(),
        );
    }

    pub(super) fn ordinary_counterexamples(
        &mut self,
        state: &State,
        site: &NodePath,
        subject: &ObligationSubject,
        counterexamples: Option<Vec<Vec<Literal>>>,
        written: Option<&[WrittenInstance]>,
    ) {
        let reads = self.goal_reads.clone().unwrap_or_default();
        self.ordinary_counterexamples_with_reads(
            state,
            site,
            subject,
            counterexamples,
            written,
            GoalReads::Shared(&reads),
            &[],
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn ordinary_counterexamples_with_reads(
        &mut self,
        state: &State,
        site: &NodePath,
        subject: &ObligationSubject,
        counterexamples: Option<Vec<Vec<Literal>>>,
        written: Option<&[WrittenInstance]>,
        reads: GoalReads<'_>,
        owed: &[Literal],
    ) {
        if !self.has_ordinary(site, subject) {
            return;
        }
        let proved = match (counterexamples, written) {
            (Some(counterexamples), Some(written)) => {
                let owed = if owed.is_empty() {
                    counterexamples
                        .iter()
                        .flatten()
                        .cloned()
                        .collect::<Vec<_>>()
                } else {
                    owed.to_vec()
                };
                let (units, mut choices) = state.premises(&self.world);
                let units = if super::super::e1::chosen() && super::super::e1::near_obligation() {
                    facts::near_units(&self.world, &units, &counterexamples)
                } else {
                    units
                };
                choices.push(counterexamples);
                let query = Query {
                    units,
                    choices,
                    ..Query::default()
                };
                let counterfactual = (!reads.is_empty()).then(|| query.clone());
                let e1_key = self.e1_records(site, subject);
                let e1_current = super::super::e1::current(e1_key.clone(), &owed);
                let verdict = facts::judge(
                    &mut self.world,
                    &self.facts,
                    &state.facts,
                    &state.guarded,
                    written,
                    query,
                );
                drop(e1_current);
                match &verdict {
                    Err(Capacity::Arithmetic) => super::super::e1::note(e1_key, "arithmetic"),
                    Err(Capacity::Atoms) => super::super::e1::note(e1_key, "ceiling-atoms"),
                    Err(Capacity::Instances) => {
                        super::super::e1::note(e1_key, "ceiling-instances");
                    }
                    Ok(Verdict::Open) if self.imprecise.is_some() => {
                        super::super::e1::note(e1_key, "imprecise");
                    }
                    Ok(_) => {}
                }
                let verdict = match verdict {
                    Ok(Verdict::Open) => Ok((
                        Verdict::Open,
                        self.ordinary_footprint_losses(
                            state,
                            written,
                            reads,
                            &owed,
                            counterfactual,
                        ),
                    )),
                    other => other.map(|verdict| (verdict, false)),
                };
                match verdict {
                    Ok((_, true)) => {
                        super::super::e1::note(self.e1_records(site, subject), "footprint");
                        self.issues.push(RangeIssue::Unsupported {
                            node: site.clone(),
                            feature: UnsupportedSemanticFeature::RangeCallFootprint,
                        });
                        DeferredAnswer::Inconclusive
                    }
                    Ok((Verdict::Refuted, false)) => DeferredAnswer::Proved,
                    Ok((Verdict::Open, false)) if self.imprecise.is_some() => {
                        DeferredAnswer::Inconclusive
                    }
                    Ok((Verdict::Open, false)) => DeferredAnswer::Unproved,
                    Err(Capacity::Arithmetic) => {
                        self.issues.push(RangeIssue::Unsupported {
                            node: site.clone(),
                            feature: UnsupportedSemanticFeature::RangeArithmetic,
                        });
                        DeferredAnswer::Inconclusive
                    }
                    Err(capacity) => {
                        self.issues.push(RangeIssue::Undischarged {
                            node: site.clone(),
                            fact: "the deferred ordinary obligation".to_owned(),
                            site: "an ordinary obligation",
                            relation: None,
                            capacity: Some(capacity.describe()),
                        });
                        DeferredAnswer::Inconclusive
                    }
                }
            }
            _ => {
                super::super::e1::note(self.e1_records(site, subject), "unrepresentable");
                self.issues.push(RangeIssue::Unsupported {
                    node: site.clone(),
                    feature: UnsupportedSemanticFeature::RangeOrdinaryGoal,
                });
                DeferredAnswer::Inconclusive
            }
        };
        self.answer_ordinary(site, subject, proved);
    }

    /// E1: the records posed at `site` with `subject`.
    pub(super) fn e1_records(
        &self,
        site: &NodePath,
        subject: &ObligationSubject,
    ) -> super::super::e1::Key {
        super::super::e1::Key::Records(
            self.deferred
                .iter()
                .filter(|(index, _)| {
                    let record = &self.function.obligations[*index];
                    record.site == *site && record.subject == *subject
                })
                .map(|(index, _)| *index)
                .collect(),
        )
    }

    fn ordinary_footprint_losses(
        &mut self,
        state: &State,
        written: &[WrittenInstance],
        reads: GoalReads<'_>,
        owed: &[Literal],
        query: Option<Query>,
    ) -> bool {
        let Some(mut query) = query else {
            return false;
        };
        let reads = match reads {
            GoalReads::Shared(reads) => {
                return self.ordinary_footprint_loss(state, written, reads, owed, Some(query));
            }
            GoalReads::PerComparison(reads) => reads,
        };
        // The last choice is the OR of the negated comparisons. Keep the
        // accepting query intact; only diagnostic queries isolate its arms.
        let Some(counterexamples) = query.choices.pop() else {
            return false;
        };
        if counterexamples.len() != reads.len() || owed.len() != reads.len() {
            return false;
        }
        let mut restored = false;
        for ((counterexample, reads), goal) in counterexamples.into_iter().zip(reads).zip(owed) {
            let mut comparison = query.clone();
            comparison.support.extend(owed.iter().cloned());
            comparison.choices.push(vec![counterexample]);
            match facts::judge(
                &mut self.world,
                &self.facts,
                &state.facts,
                &state.guarded,
                written,
                comparison.clone(),
            ) {
                Ok(Verdict::Refuted) => continue,
                Ok(Verdict::Open) => {
                    if !self.ordinary_footprint_loss(
                        state,
                        written,
                        reads,
                        std::slice::from_ref(goal),
                        Some(comparison),
                    ) {
                        return false;
                    }
                    restored = true;
                }
                Err(_) => return false,
            }
        }
        restored
    }

    fn ordinary_footprint_loss(
        &mut self,
        state: &State,
        written: &[WrittenInstance],
        reads: &[facts::ReadProvenance],
        owed: &[Literal],
        query: Option<Query>,
    ) -> bool {
        let Some(mut query) = query else {
            return false;
        };
        if !query.restore_call_footprints(&mut self.world, reads, owed) {
            return false;
        }
        // Only this diagnostic query receives restored read definitions.
        // Its capacity is not the source obligation's normative ceiling.
        !matches!(
            facts::judge(
                &mut self.world,
                &self.facts,
                &state.facts,
                &state.guarded,
                written,
                query,
            ),
            Ok(Verdict::Open)
        )
    }

    /// A selected goal can have the right source shape and still exceed the
    /// checker's arithmetic while it is being formed, before the solver runs.
    pub(super) fn ordinary_arithmetic_limit(
        &mut self,
        site: &NodePath,
        subject: &ObligationSubject,
    ) {
        if !self.has_ordinary(site, subject) {
            return;
        }
        super::super::e1::note(self.e1_records(site, subject), "arithmetic");
        self.issues.push(RangeIssue::Unsupported {
            node: site.clone(),
            feature: UnsupportedSemanticFeature::RangeArithmetic,
        });
        self.answer_ordinary(site, subject, DeferredAnswer::Inconclusive);
    }

    fn answer_ordinary(
        &mut self,
        site: &NodePath,
        subject: &ObligationSubject,
        proved: DeferredAnswer,
    ) {
        for (index, answer) in &mut self.deferred {
            let record = &self.function.obligations[*index];
            if record.site == *site && record.subject == *subject {
                *answer = match (*answer, proved) {
                    // A definite failure on any incoming edge remains a
                    // rejection even if another edge cannot be judged.
                    (DeferredAnswer::Unproved, _) | (_, DeferredAnswer::Unproved) => {
                        DeferredAnswer::Unproved
                    }
                    (DeferredAnswer::Inconclusive, _) | (_, DeferredAnswer::Inconclusive) => {
                        DeferredAnswer::Inconclusive
                    }
                    _ => proved,
                };
            }
        }
    }

    pub(super) fn ordinary_bound(
        &mut self,
        state: &State,
        site: &NodePath,
        index: &Linear,
        length: Option<Linear>,
    ) {
        let subject = ObligationSubject::Source {
            family: ObligationFamily::Bounds,
            conjunct: 0,
        };
        if !self.has_ordinary(site, &subject) {
            return;
        }
        let goals = length.map(|length| vec![literal(index.clone(), Relation::Less, length)]);
        self.ordinary_goal(
            state,
            site,
            &subject,
            goals.as_deref().ok_or(GoalFailure::Unrepresentable),
            Some(&[]),
        );
    }

    pub(super) fn ordinary_domain(
        &mut self,
        state: &State,
        site: &NodePath,
        family: ObligationFamily,
        value: &Value,
        ty: CheckedType,
    ) {
        let subject = ObligationSubject::Source {
            family,
            conjunct: 0,
        };
        if !self.has_ordinary(site, &subject) {
            return;
        }
        let goals = match (value, ty) {
            (Value::Int(value), CheckedType::Integer(ty)) => {
                let (low, high) = integer_range(ty);
                Some(vec![
                    literal(value.clone(), Relation::GreaterEqual, Linear::constant(low)),
                    literal(value.clone(), Relation::LessEqual, Linear::constant(high)),
                ])
            }
            _ => None,
        };
        self.ordinary_goal(
            state,
            site,
            &subject,
            goals.as_deref().ok_or(GoalFailure::Unrepresentable),
            Some(&[]),
        );
    }

    pub(super) fn target_length(
        &mut self,
        state: &mut State,
        target: &Target,
        ty: CheckedType,
    ) -> Option<Linear> {
        self.target_measure(state, target, ty, CheckedMeasure::Length)
    }

    pub(super) fn target_measure(
        &mut self,
        state: &mut State,
        target: &Target,
        ty: CheckedType,
        measure: CheckedMeasure,
    ) -> Option<Linear> {
        let observed = match target {
            Target::Run { length, .. } if measure == CheckedMeasure::Length => Some(length.clone()),
            Target::Location(location) => {
                let location = state.resolve(location);
                let arity = if matches!(ty, CheckedType::Segments { .. }) {
                    2
                } else {
                    1
                };
                let container = state.container(&mut self.world, location, arity)?;
                Some(
                    self.world
                        .measure(container, state.generation(container), measure),
                )
            }
            Target::Row { container, row } if measure == CheckedMeasure::Length => Some(
                self.world
                    .segment_length(*container, state.generation(*container), row.clone()),
            ),
            Target::Element {
                container,
                indices,
                projection: Some(projection),
            } => {
                let mut projection = projection.clone();
                projection.push(CheckedRangeProjection::Measure(measure));
                let version = state.version(&mut self.world, *container);
                Some(
                    self.world
                        .read(version, indices.clone(), projection, Some(IntegerType::U64)),
                )
            }
            _ => None,
        };
        if let CheckedType::Array { length, .. } = ty
            && measure == CheckedMeasure::Length
        {
            let fixed = Linear::constant(i128::from(length.value()?));
            if let Some(observed) = observed {
                state
                    .conds
                    .push(literal(observed, Relation::Equal, fixed.clone()));
            }
            Some(fixed)
        } else {
            observed
        }
    }

    pub(super) fn ordinary_invariants(
        &mut self,
        state: &mut State,
        invariants: &[CheckedLoopInvariant],
    ) {
        if self.dry != 0 || self.deferred.is_empty() {
            return;
        }
        for invariant in invariants {
            let subject = self.deferred.iter().find_map(|(index, _)| {
                let record = &self.function.obligations[*index];
                (record.site == invariant.relation.node_path
                    && matches!(record.subject, ObligationSubject::LoopInvariant { .. }))
                .then(|| record.subject.clone())
            });
            if let Some(subject) = subject {
                let (goals, reads) = self.affine_with_provenance(state, &invariant.relation);
                self.ordinary_goal_with_reads(
                    state,
                    &invariant.relation.node_path,
                    &subject,
                    goals.as_deref().map_err(|failure| *failure),
                    Some(&[]),
                    GoalReads::Shared(&reads),
                );
            }
        }
    }

    /// A written premise forms every measure place, even when some other
    /// term of the relation has no representation in the range walk.
    pub(super) fn ordinary_relation_places(
        &mut self,
        state: &mut State,
        relation: &CheckedAffineRelation,
    ) {
        for value in relation.left.postorder().chain(relation.right.postorder()) {
            if let CheckedAffineExpressionKind::Measure(measure) = &value.kind {
                let _ = self.eval(state, measure);
            }
        }
    }

    pub(super) fn assume_affine(&mut self, state: &mut State, invariants: &[CheckedLoopInvariant]) {
        for invariant in invariants {
            if let Ok(goals) = self.affine_relation(state, &invariant.relation) {
                state.conds.extend(goals);
            }
        }
    }

    pub(super) fn written_instances(
        &mut self,
        state: &State,
        uses: &[CheckedProofUse],
    ) -> Option<Written> {
        let mut written = Vec::new();
        for step in uses {
            let CheckedProofUseSource::Range(step) = &step.source else {
                continue;
            };
            let fact = state
                .facts
                .iter()
                .copied()
                .find(|fact| self.facts[*fact as usize].clause.declaration == step.fact)?;
            let frame = self.facts[fact as usize].frame.clone();
            let arguments = step
                .arguments
                .iter()
                .map(|argument| self.certificate_term(state, &frame, argument, &[]))
                .collect::<Option<Vec<_>>>()?;
            written.push((fact, arguments, Vec::new()));
        }
        Some(written)
    }
}

/// Boolean operators keep comparisons intact through arbitrary nesting.
pub(super) fn boolean(operation: CheckedBooleanOperation, parts: Vec<Cond>) -> Option<Cond> {
    match (operation, parts.as_slice()) {
        (CheckedBooleanOperation::And, [_, _]) => Some(Cond::And(parts)),
        (CheckedBooleanOperation::Or, [_, _]) => Some(Cond::Or(parts)),
        (CheckedBooleanOperation::Not, [part]) => Some(Cond::Not(Box::new(part.clone()))),
        (CheckedBooleanOperation::ExclusiveOr, [left, right]) => Some(Cond::Or(vec![
            Cond::And(vec![left.clone(), Cond::Not(Box::new(right.clone()))]),
            Cond::And(vec![Cond::Not(Box::new(left.clone())), right.clone()]),
        ])),
        _ => None,
    }
}

/// Counterexamples to the fixed OP-2 domains whose results RANGE-2 leaves
/// opaque. These domain rows do not introduce written Boolean goals.
pub(super) fn integer_domain(
    operation: CheckedIntegerOperation,
    ty: IntegerType,
    values: &[Linear],
) -> Option<Vec<Vec<Literal>>> {
    let equals =
        |value: &Linear, bound| literal(value.clone(), Relation::Equal, Linear::constant(bound));
    match (operation, values) {
        (
            CheckedIntegerOperation::DivideExact | CheckedIntegerOperation::RemainderExact,
            [dividend, divisor],
        ) => {
            let mut failures = vec![vec![equals(divisor, 0)]];
            if ty.signed() {
                failures.push(vec![
                    equals(dividend, integer_range(ty).0),
                    equals(divisor, -1),
                ]);
            }
            Some(failures)
        }
        (
            CheckedIntegerOperation::NegateExact | CheckedIntegerOperation::AbsoluteExact,
            [value],
        ) => Some(vec![vec![equals(value, integer_range(ty).0)]]),
        (
            CheckedIntegerOperation::ShiftLeftExact | CheckedIntegerOperation::ShiftRightExact,
            [_, amount],
        ) => Some(vec![vec![literal(
            amount.clone(),
            Relation::GreaterEqual,
            Linear::constant(i128::from(ty.width())),
        )]]),
        _ => None,
    }
}
