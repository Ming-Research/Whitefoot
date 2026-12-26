//! Internal proof-route and aggregate-evidence checks. Source verdicts live
//! in conformance; these tests isolate finite normalization from the later
//! affine-result fallback so that bypassing the shared dispatcher fails.

use super::*;

fn with_analyzer(check: impl FnOnce(&mut Analyzer<'_, '_>)) {
    with_integer_parameters(&[], check);
}

fn with_integer_parameters(types: &[IntegerType], check: impl FnOnce(&mut Analyzer<'_, '_>)) {
    let constant_ids = HashMap::new();
    let const_parameter_types = HashMap::new();
    let captured_places = crate::semantic::places::CapturedPlaceTable::default();
    let context = EntailmentContext {
        source_spellings: &HashMap::new(),
        postcondition_clauses: &HashMap::new(),
        postcondition_sources: &HashMap::new(),
        type_spellings: &HashMap::new(),
        captured_places: &captured_places,
        judge_conditions: true,
        declarations: &[],
        callees: &[],
        constants: &[],
        constant_ids: &constant_ids,
        const_parameter_types: &const_parameter_types,
        copy_type_parameters: &[],
        nominals: &[],
        elements: &[],
        contract_queries: &[],
        verified_postconditions: &[],
        verified_postcondition_proofs: &[],
        component_postconditions: &[],
        binding_names: &[],
    };
    with_render_context(&context, types, check);
}

fn with_render_context(
    context: &EntailmentContext<'_>,
    types: &[IntegerType],
    check: impl FnOnce(&mut Analyzer<'_, '_>),
) {
    let function = CheckedFunction {
        formal_hypothesis: false,
        summary_source: None,
        prelude_element: None,
        id: crate::semantic::model::FunctionId(0),
        declaration: crate::DeclarationId::from_index(0).unwrap(),
        module: crate::ModuleId::BUNDLE_ROOT,
        name: String::new(),
        symbol: String::new(),
        function_actuals: Vec::new(),
        region_parameters: Vec::new(),
        parameters: types
            .iter()
            .enumerate()
            .map(|(index, ty)| crate::semantic::model::CheckedParameter {
                name: format!("p{index}"),
                declaration: crate::DeclarationId::from_index(index).unwrap(),
                node_path: crate::NodePath { components: vec![] },
                binding: BindingId(u32::try_from(index).unwrap()),
                mode: CheckedMode::Own,
                ty: CheckedType::Integer(*ty),
                range_element: None,
            })
            .collect(),
        result_mode: CheckedMode::Own,
        result: CheckedType::Unit,
        result_nodes: Vec::new(),
        declared_state_writes: Vec::new(),
        declared_state_reads: Vec::new(),
        requirements: Vec::new(),
        held_parameters: Vec::new(),
        held_calls: Vec::new(),
        requirement_places: Vec::new(),
        routed_requirements: Vec::new(),
        postconditions: Vec::new(),
        moved_clauses: Vec::new(),
        stopped_definition: None,
        range_facts: Default::default(),
        body: None,
        reference_origins: Vec::new(),
        place_sets: std::sync::Arc::default(),
        entry_reference_statements: Vec::new(),
        reference_key_sets: Vec::new(),
        body_disposition: Default::default(),
        allocates: false,
        call_separations: Vec::new(),
        separations: Vec::new(),
        permission_separation_queries: Vec::new(),
        waiting: crate::semantic::model::CheckedWaiting::default(),
        obligations: Vec::new(),
        entailment: FunctionEntailment::default(),
    };
    let mut analyzer = Analyzer::new(context, &function);
    analyzer.input.collect_bindings();
    check(&mut analyzer);
}

#[test]
fn projected_contract_measure_has_the_operation_forms_affine_image() {
    with_analyzer(|analyzer| {
        let integer = CheckedType::Integer(IntegerType::U64);
        let projected = goal_binding_place(
            BindingId(0),
            [GoalProjection::Measure(CheckedMeasure::Length)],
            integer,
        );
        let operation = GoalExpression::Operation {
            row: GoalOperation::ContainerMeasure {
                measure: CheckedMeasure::Length,
                measured: MeasuredKind::KeySet,
                element: None,
                constant: None,
            },
            type_arguments: Vec::new(),
            const_arguments: Vec::new(),
            result: integer,
            arguments: vec![goal_binding_place(BindingId(0), [], CheckedType::KeySet)],
        };
        let state = AffineFlowState::default();
        let expected = analyzer
            .reasoning()
            .affine_goal_value(&operation, &state)
            .expect("the ordinary measure operation has an affine image");
        assert_eq!(
            analyzer.reasoning().affine_goal_value(&projected, &state),
            Some(expected)
        );
    });
}

#[test]
fn aggregate_goal_values_use_const_source_constructors_and_lists() {
    use crate::semantic::model::{CheckedElement, CheckedField, CheckedNominal, NominalId};

    with_analyzer(|outer| {
        let integer = CheckedType::Integer(IntegerType::U64);
        let nominal = CheckedType::Nominal(NominalId(0));
        let array = CheckedType::Array {
            element: CheckedElement(0),
            length: CheckedConst::Value(2),
        };
        let nominals = [CheckedNominal {
            id: NominalId(0),
            name: "internal-instance-name".to_owned(),
            kind: CheckedNominalKind::Struct {
                fields: vec![CheckedField {
                    name: "values".to_owned(),
                    ty: array,
                    readonly: false,
                }],
            },
            linear: false,
            nocopy: false,
            type_invariant: false,
            result_list: false,
        }];
        let spellings = HashMap::from([(nominal, "Bundle<u64>".to_owned())]);
        let elements = [integer, nominal, CheckedType::Integer(IntegerType::U8)];
        let context = EntailmentContext {
            nominals: &nominals,
            type_spellings: &spellings,
            elements: &elements,
            ..*outer.input.context
        };
        with_render_context(&context, &[], |analyzer| {
            let values = CheckedValue::Array {
                ty: array,
                elements: vec![
                    CheckedValue::Integer { ty: IntegerType::U64, bits: 1 },
                    CheckedValue::Integer { ty: IntegerType::U64, bits: 9 },
                ],
            };
            let aggregate = CheckedValue::Struct { ty: nominal, fields: vec![values.clone()] };
            assert_eq!(analyzer.input.render_goal_datum(&GoalDatum::Literal(values)),
                "[1_u64, 9_u64]");
            assert_eq!(analyzer.input.render_goal_datum(&GoalDatum::Literal(aggregate.clone())),
                "Bundle<u64>(values: [1_u64, 9_u64])");
            let nested = CheckedValue::Array {
                ty: CheckedType::Array { element: CheckedElement(1), length: CheckedConst::Value(1) },
                elements: vec![aggregate],
            };
            assert_eq!(analyzer.input.render_goal_datum(&GoalDatum::Literal(nested)),
                "[Bundle<u64>(values: [1_u64, 9_u64])]");
            let empty = CheckedValue::Array {
                ty: CheckedType::Array { element: CheckedElement(2), length: CheckedConst::Value(0) },
                elements: Vec::new(),
            };
            assert_eq!(analyzer.input.render_goal_datum(&GoalDatum::Literal(empty)), "\"\"");
        });
    });
}

#[test]
fn proof_goal_projections_spell_literal_indices_and_enum_payload_names() {
    use crate::semantic::model::{
        CheckedElement, CheckedField, CheckedNominal, CheckedVariant, NominalId,
    };

    with_analyzer(|outer| {
        let nominal = CheckedType::Nominal(NominalId(0));
        let array = CheckedType::Array {
            element: CheckedElement(0),
            length: CheckedConst::Value(4),
        };
        let nominals = [CheckedNominal {
            id: NominalId(0),
            name: "Shape".to_owned(),
            kind: CheckedNominalKind::Enum {
                variants: vec![CheckedVariant {
                    name: "Circle".to_owned(),
                    constructor: CheckedConstructor::Source(
                        crate::DeclarationId::from_index(0).unwrap(),
                    ),
                    tag: 0,
                    fields: vec![CheckedField {
                        name: "radius".to_owned(),
                        ty: CheckedType::Integer(IntegerType::U64),
                        readonly: false,
                    }],
                }],
            },
            linear: false,
            nocopy: false,
            type_invariant: false,
            result_list: false,
        }];
        let elements = [nominal];
        let context = EntailmentContext {
            nominals: &nominals,
            elements: &elements,
            ..*outer.input.context
        };
        with_render_context(&context, &[], |analyzer| {
            let projections = [
                GoalProjection::Subscript(CapturedValue::new(
                    CaptureId::ValueDetermined,
                    CapturedTerm::Literal(3),
                )),
                GoalProjection::Payload { variant: 0, field: 0 },
            ];
            assert_eq!(
                analyzer.input.render_goal_projections(
                    "shapes^".to_owned(),
                    Some(array),
                    &projections,
                ),
                "shapes^[3_u64].Circle.radius"
            );
            assert_eq!(
                analyzer.input.render_goal_projections_at(
                    "slot^".to_owned(),
                    Some(nominal),
                    false,
                    1,
                    &projections,
                ),
                "slot^.Circle.radius"
            );
        });
    });
}

#[test]
fn joined_opaque_views_keep_origin_sign_transport_without_numeric_sources() {
    use crate::semantic::entailment::state::{GoalOrigin, join};
    use crate::semantic::goal::GoalAdmission;
    use crate::semantic::places::{CaptureId, CapturedTerm};

    with_analyzer(|analyzer| {
        let captured = CapturedValue::new(CaptureId::ValueDetermined, CapturedTerm::Literal(0));
        let expression = |admission| {
            GoalExpression::Datum(GoalDatum::Place {
                root: BindingId(0),
                projections: vec![GoalProjection::Subscript(captured)],
                ty: CheckedType::Bool,
                admission,
            })
        };
        let plain_expression = expression(GoalAdmission::plain(CheckedType::Bool));
        let mut indexed_admission = GoalAdmission::plain_range(CheckedType::Bool);
        indexed_admission
            .projections
            .push(GoalProjection::Subscript(captured));
        let indexed_expression = expression(indexed_admission);
        let plain = analyzer
            .reasoning()
            .intern_goal_expression(plain_expression.clone());
        let indexed = analyzer
            .reasoning()
            .intern_goal_expression(indexed_expression);
        assert_ne!(plain, indexed);
        let event = analyzer
            .vocabulary
            .derivations
            .event(FlowEventKind::S1, None);
        let mut left = FactState::new();
        left.establish_goal(
            plain,
            GoalSign::Positive,
            &analyzer.vocabulary.goals,
            &mut analyzer.vocabulary.derivations,
            event,
        );
        let mut right = FactState::new();
        right.establish_goal(
            indexed,
            GoalSign::Positive,
            &analyzer.vocabulary.goals,
            &mut analyzer.vocabulary.derivations,
            event,
        );
        let mut joined = join(
            &[left, right],
            &analyzer.vocabulary.terms,
            &analyzer.vocabulary.goals,
            &mut analyzer.vocabulary.derivations,
        );
        assert!(joined.opaque_sources.is_empty());
        let binding = BindingId(1);
        let origin_event = analyzer
            .vocabulary
            .derivations
            .event(FlowEventKind::LetOrigin, None);
        let proof = analyzer
            .vocabulary
            .derivations
            .intern(DerivationNode::LetOrigin {
                binding,
                value: plain,
                event: origin_event,
            });
        joined
            .goal_origins
            .insert(binding, GoalOrigin { goal: plain, proof });
        let submitted = goal_binding_place(binding, [], CheckedType::Bool);
        let affine = AffineFlowState::default();
        let view = analyzer
            .reasoning()
            .origin_query_view(ProofContext::new(&joined, &affine), Some(&submitted));
        let goal = analyzer
            .vocabulary
            .goals
            .id(&submitted)
            .expect("submitted origin member interned");
        let closed = close(
            &view,
            &analyzer.vocabulary.terms,
            &analyzer.vocabulary.goals,
            &mut analyzer.vocabulary.derivations,
        );
        assert!(closed.holds_opaque(goal, GoalSign::Positive, &analyzer.vocabulary.goals));
        assert!(view.opaque_sources.is_empty());
        assert_eq!(view.live_l0_relations(), joined.live_l0_relations());
    });
}

#[test]
fn joined_opaque_views_project_a_genuine_ordinary_let_origin() {
    use crate::semantic::entailment::state::{GoalOrigin, join};
    use crate::semantic::goal::GoalAdmission;
    use crate::semantic::places::{CaptureId, CapturedTerm};

    with_integer_parameters(&[IntegerType::U8, IntegerType::U8], |analyzer| {
        let ty = CheckedType::Integer(IntegerType::U8);
        let captured = CapturedValue::new(CaptureId::ValueDetermined, CapturedTerm::Literal(0));
        let place = |admission| {
            GoalExpression::Datum(GoalDatum::Place {
                root: BindingId(0),
                projections: vec![GoalProjection::Subscript(captured)],
                ty,
                admission,
            })
        };
        let comparison = |value| GoalExpression::Operation {
            row: GoalOperation::Integer {
                operation: CheckedIntegerOperation::LessEqual,
                operand_type: ty,
            },
            type_arguments: Vec::new(),
            const_arguments: Vec::new(),
            result: CheckedType::Bool,
            arguments: vec![
                value,
                GoalExpression::Datum(GoalDatum::Literal(CheckedValue::Integer {
                    ty: IntegerType::U8,
                    bits: 1,
                })),
            ],
        };
        let plain_value = place(GoalAdmission::plain(ty));
        let mut indexed_admission = GoalAdmission::plain_range(ty);
        indexed_admission
            .projections
            .push(GoalProjection::Subscript(captured));
        let indexed_value = place(indexed_admission);
        let indexed = analyzer
            .reasoning()
            .intern_goal_expression(comparison(indexed_value.clone()));
        let plain = analyzer
            .reasoning()
            .intern_goal_expression(comparison(plain_value));
        assert_ne!(plain, indexed);
        let event = analyzer
            .vocabulary
            .derivations
            .event(FlowEventKind::S1, None);
        let mut left = FactState::new();
        left.establish_goal(
            plain,
            GoalSign::Positive,
            &analyzer.vocabulary.goals,
            &mut analyzer.vocabulary.derivations,
            event,
        );
        let mut right = FactState::new();
        right.establish_goal(
            indexed,
            GoalSign::Positive,
            &analyzer.vocabulary.goals,
            &mut analyzer.vocabulary.derivations,
            event,
        );
        let mut joined = join(
            &[left, right],
            &analyzer.vocabulary.terms,
            &analyzer.vocabulary.goals,
            &mut analyzer.vocabulary.derivations,
        );
        assert!(joined.opaque_sources.is_empty());
        let binding = BindingId(1);
        let definition = analyzer.reasoning().intern_goal_expression(indexed_value);
        let origin_event = analyzer
            .vocabulary
            .derivations
            .event(FlowEventKind::LetOrigin, None);
        let proof = analyzer
            .vocabulary
            .derivations
            .intern(DerivationNode::LetOrigin {
                binding,
                value: definition,
                event: origin_event,
            });
        joined.goal_origins.insert(
            binding,
            GoalOrigin {
                goal: definition,
                proof,
            },
        );
        let submitted = comparison(goal_binding_place(binding, [], ty));
        let affine = AffineFlowState::default();
        let view = analyzer
            .reasoning()
            .origin_query_view(ProofContext::new(&joined, &affine), Some(&submitted));
        let goal = analyzer
            .vocabulary
            .goals
            .id(&submitted)
            .expect("submitted origin member interned");
        let relation = analyzer
            .vocabulary
            .goals
            .projection(goal)
            .cloned()
            .expect("ordinary-let integer binding is admitted");
        let closed = close(
            &view,
            &analyzer.vocabulary.terms,
            &analyzer.vocabulary.goals,
            &mut analyzer.vocabulary.derivations,
        );
        assert!(closed.derives(&relation));
        let entering = close(
            &joined,
            &analyzer.vocabulary.terms,
            &analyzer.vocabulary.goals,
            &mut analyzer.vocabulary.derivations,
        );
        assert!(!entering.derives(&relation));
        let Relation::Bound { left, right, bound } = relation else {
            panic!("one ordinary comparison bound");
        };
        let retained = closed
            .bound_proof(left, right, bound, &mut analyzer.vocabulary.derivations)
            .expect("the transported relation retains its proof");
        let mut pending = vec![retained];
        let mut ancestors = HashSet::new();
        while let Some(parent) = pending.pop() {
            if ancestors.insert(parent) {
                pending
                    .extend(analyzer.vocabulary.derivations.nodes[parent.0 as usize].parent_ids());
            }
        }
        assert!(
            ancestors.contains(&proof),
            "numeric transport retains the live ordinary-let introduction"
        );
        assert!(ancestors.iter().any(|parent| matches!(
            &analyzer.vocabulary.derivations.nodes[parent.0 as usize],
            DerivationNode::OriginTransport { origins, .. } if origins.contains(&proof)
        )));
        assert!(view.opaque_sources.is_empty());
    });
}

#[test]
fn measure_term_forms_pages_only_for_paged() {
    for (measured, has_pages) in [
        (MeasuredKind::RuntimeRing, false),
        (MeasuredKind::RuntimeSlots, false),
        (MeasuredKind::Paged, true),
    ] {
        with_analyzer(|analyzer| {
            let path = ResolvedPlace::binding(BindingId(0));
            analyzer
                .reasoning()
                .measure_term(CheckedMeasure::Length, path.clone(), measured, None);
            for measure in [
                CheckedMeasure::Length,
                CheckedMeasure::Capacity,
                CheckedMeasure::Head,
                CheckedMeasure::Pages,
            ] {
                assert_eq!(
                    analyzer
                        .vocabulary
                        .terms
                        .interned(&TermKind::Measure(measure, path.clone()))
                        .is_some(),
                    measure != CheckedMeasure::Pages || has_pages,
                    "{measured:?}: {measure:?}",
                );
            }
        });
    }
}

/// The oracle is the unchanged full pair enumeration, called without the
/// memo. Compare both ordered witnesses and every exact-vector boundary
/// query, so losing even an image that another AUTO route can recover fails.
fn assert_affine_index_matches_rebuild(
    analyzer: &mut Analyzer<'_, '_>,
    context: ProofContext<'_>,
) -> (Rc<ClosedState>, Rc<LazyAffineL0Index>) {
    let candidates = analyzer.reasoning().affine_l0_candidates(context.affine);
    let closed = context.close(
        &analyzer.vocabulary.terms,
        &analyzer.vocabulary.goals,
        &mut analyzer.vocabulary.derivations,
    );
    let full = affine_l0_index(&candidates, &closed, &mut AffineCheckState::new());
    assert_affine_promotion_matches_rebuild(&candidates, &closed, &full);
    let (actual_closed, actual) = analyzer.reasoning().affine_query_view(context);
    assert!(Rc::ptr_eq(&closed, &actual_closed));
    // Demand exact vectors in reverse order first. The final family's order
    // must still be the full builder's first-occurrence order, not demand order.
    let mut check = AffineCheckState::new();
    for entry in full.entries.iter().rev() {
        assert_eq!(
            actual
                .entry(entry.inequality.terms(), &closed, &mut check)
                .as_deref(),
            Some(entry)
        );
    }
    let mut entries = Vec::new();
    while let Some(entry) = actual.ordered_entry(entries.len(), &closed, &mut check) {
        entries.push(entry.clone());
    }
    assert_eq!(entries, full.entries);
    let by_terms: WordHashMap<Box<[AffineCoefficient]>, usize> = entries
        .iter()
        .enumerate()
        .map(|(ordinal, entry)| (entry.inequality.terms().into(), ordinal))
        .collect();
    assert_eq!(by_terms, full.by_terms);
    let oracle = full_affine_query_index(candidates, &full);
    let (_, repeated) = analyzer.reasoning().affine_query_view(context);
    assert!(
        Rc::ptr_eq(&actual, &repeated),
        "unchanged queries must reuse"
    );
    for entry in &full.entries {
        let coefficients = entry
            .inequality
            .terms()
            .iter()
            .map(|term| (term.term(), term.coefficient()))
            .collect::<Vec<_>>();
        for delta in [-1, 0, 1] {
            let Some(upper) = entry.inequality.upper().checked_add(delta) else {
                continue;
            };
            let target =
                AffineInequality::from_terms(&coefficients, upper, &mut AffineCheckState::new())
                    .unwrap();
            let expected = analyzer
                .vocabulary
                .affine_l0_proof(&target, &oracle, &closed, &mut check);
            let observed = analyzer
                .vocabulary
                .affine_l0_proof(&target, &actual, &closed, &mut check);
            assert_eq!(observed, expected, "{target:?}");
            assert_eq!(observed.unwrap().is_some(), delta >= 0, "{target:?}");
        }
    }
    (closed, actual)
}

/// Each trigger must produce the eager map, even when exact requests visit
/// vectors in a different order, repeat a cached absence, or ask for a new
/// absent residual after promotion. Run this over the same alias, overflow,
/// state-change and inventory fixtures as the memo differential above.
fn assert_affine_promotion_matches_rebuild(
    candidates: &[AffineL0Candidate],
    closed: &ClosedState,
    full: &AffineL0Index,
) {
    let mut check = AffineCheckState::new();
    let absent = AffineForm::term(AffineTermId::from_index(u32::MAX));
    assert!(candidates.iter().all(|candidate| {
        candidate
            .value
            .terms()
            .iter()
            .all(|term| term.term() != absent.unit_term().unwrap())
    }));
    let mut demands = full
        .entries
        .iter()
        .map(|entry| entry.inequality.terms().to_vec())
        .collect::<Vec<_>>();
    // Ensure at least N unique requests, including when aliases leave fewer
    // than N present vectors. Two more guarantee new absences after promotion.
    for factor in 1..=candidates.len() + 2 {
        demands.push(
            absent
                .scale(factor as i128, &mut check)
                .unwrap()
                .terms()
                .to_vec(),
        );
    }
    let forward = (0..demands.len()).collect::<Vec<_>>();
    let reverse = forward.iter().copied().rev().collect::<Vec<_>>();
    let mut interleaved = Vec::new();
    for first in 0..demands.len().div_ceil(2) {
        interleaved.push(first);
        let last = demands.len() - 1 - first;
        if first != last {
            interleaved.push(last);
        }
    }
    for order in [&forward, &reverse, &interleaved] {
        for family_trigger in [false, true] {
            let index = LazyAffineL0Index::new(candidates.to_vec());
            let prefix = if family_trigger {
                candidates.len().saturating_sub(1).min(2)
            } else {
                0
            };
            for (position, &demand) in order.iter().enumerate() {
                if family_trigger && position == prefix {
                    assert!(index.complete.borrow().is_none());
                    assert_eq!(
                        index.ordered_entry(0, closed, &mut check).as_deref(),
                        full.entries.first()
                    );
                    assert!(index.complete.borrow().is_some(), "family entry promotes");
                }
                let terms = &demands[demand];
                let expected = full
                    .by_terms
                    .get(terms.as_slice())
                    .map(|&i| &full.entries[i]);
                assert_eq!(index.entry(terms, closed, &mut check).as_deref(), expected);
                let work = check.used();
                assert_eq!(index.entry(terms, closed, &mut check).as_deref(), expected);
                assert_eq!(check.used(), work, "warm hits must not rebuild witnesses");
                let promoted = if family_trigger {
                    position >= prefix
                } else {
                    position + 1 >= candidates.len()
                };
                assert_eq!(index.complete.borrow().is_some(), promoted);
                if promoted {
                    assert!(
                        index.exact.borrow().is_empty(),
                        "complete misses stay map lookups"
                    );
                } else {
                    assert_eq!(index.exact.borrow().len(), position + 1);
                }
            }
            let complete = index.complete.borrow();
            let complete = complete.as_ref().unwrap();
            assert_eq!(complete.entries, full.entries);
            assert_eq!(complete.by_terms, full.by_terms);
            // Repeated family walks and residual lookups may coexist with a
            // borrowed entry and must not rebuild or mutate the complete map.
            let target = AffineInequality::from_bounded_forms(
                &absent,
                &AffineForm::constant(0),
                0,
                &mut check,
            )
            .unwrap();
            let work = check.used();
            for _ in 0..2 {
                for (ordinal, expected) in full.entries.iter().enumerate() {
                    let entry = index.ordered_entry(ordinal, closed, &mut check).unwrap();
                    assert_eq!(&*entry, expected);
                    let exact = index
                        .entry(entry.inequality.terms(), closed, &mut check)
                        .unwrap();
                    assert!(std::ptr::eq(&*entry, &*exact), "warm entries are borrowed");
                    assert!(index.entry(absent.terms(), closed, &mut check).is_none());
                    // A residual containing the fresh atom cannot be an L0
                    // image. Overflowed residuals keep their ordinary skip.
                    if let Ok(residual) = AffineInequality::residual_after(
                        &target,
                        &entry.inequality,
                        &mut AffineCheckState::new(),
                    ) {
                        assert!(!full.by_terms.contains_key(residual.terms()));
                        assert!(index.entry(residual.terms(), closed, &mut check).is_none());
                        assert!(index.exact.borrow().is_empty());
                    }
                }
                assert!(
                    index
                        .ordered_entry(full.entries.len(), closed, &mut check)
                        .is_none()
                );
            }
            assert_eq!(check.used(), work, "promotion happens only once");
        }
    }
}

/// Inject the original full rebuild into the same proof-family traversal.
/// All lookups (including absent vectors) use that complete result; no lazy
/// pair search is allowed to repair a missing oracle entry.
fn full_affine_query_index(
    candidates: Vec<AffineL0Candidate>,
    full: &AffineL0Index,
) -> LazyAffineL0Index {
    LazyAffineL0Index {
        candidates,
        by_image: WordHashMap::default(),
        exact: RefCell::default(),
        complete: RefCell::new(Some(AffineL0Index {
            postings: std::cell::OnceCell::new(),
            entries: full.entries.clone(),
            by_terms: full.by_terms.clone(),
        })),
    }
}

fn cache_measure(analyzer: &mut Analyzer<'_, '_>, binding: u32) -> TermId {
    analyzer.vocabulary.terms.intern(TermKind::Measure(
        CheckedMeasure::Length,
        ResolvedPlace::binding(BindingId(binding)),
    ))
}

fn cache_bound(
    analyzer: &mut Analyzer<'_, '_>,
    facts: &mut FactState,
    left: TermId,
    right: TermId,
    bound: i128,
) {
    let event = analyzer
        .vocabulary
        .derivations
        .event(FlowEventKind::S1, None);
    facts.establish(
        &Relation::Bound { left, right, bound },
        &mut analyzer.vocabulary.derivations,
        event,
    );
}

fn affine_test_target(left: &AffineForm, right: &AffineForm, upper: i128) -> AffineInequality {
    AffineInequality::from_bounded_forms(left, right, upper, &mut AffineCheckState::new()).unwrap()
}

fn affine_test_datums(
    analyzer: &mut Analyzer<'_, '_>,
    affine: &AffineFlowState,
    images: &[AffineForm],
) -> Vec<TermId> {
    images
        .iter()
        .enumerate()
        .map(|(ordinal, image)| {
            let datum = analyzer.vocabulary.terms.intern(TermKind::CallDatum {
                call_path: vec![u32::try_from(ordinal).unwrap()],
                formal: 0,
                projections: Vec::new(),
                measure: None,
                ty: IntegerType::I32,
            });
            affine
                .measure_atoms
                .borrow_mut()
                .insert(datum, image.clone());
            datum
        })
        .collect()
}

// The old bridge traversal, using the independently allocating AUTO evaluator
// below. It deliberately creates a new query for each residual, with no shared
// interval preparation, and keeps the bridge's appended parent.
fn reference_numeric_bridge(
    analyzer: &mut Analyzer<'_, '_>,
    target: &AffineInequality,
    right: TermId,
    context: ProofContext<'_>,
) -> Option<AffineConsequenceProof> {
    let assumptions = affine_facts(context.affine);
    if let Some(proof) =
        analyzer
            .reasoning()
            .reference_affine_target_proof(target, &assumptions, context)
    {
        return Some(proof);
    }
    let right_value = analyzer
        .vocabulary
        .affine_term_value(right, context.affine)?;
    let candidates = analyzer
        .reasoning()
        .affine_right_bridge_candidates(context.affine);
    let closed = context.close(
        &analyzer.vocabulary.terms,
        &analyzer.vocabulary.goals,
        &mut analyzer.vocabulary.derivations,
    );
    for candidate in candidates {
        let Some(bound) = closed.tight_bound(candidate.term, right) else {
            continue;
        };
        let image = affine_test_target(&candidate.value, &right_value, bound);
        let residual =
            AffineInequality::residual_after(target, &image, &mut AffineCheckState::new()).unwrap();
        if let Some(mut proof) =
            analyzer
                .reasoning()
                .reference_affine_target_proof(&residual, &assumptions, context)
        {
            proof.parents.push(
                closed
                    .bound_proof(
                        candidate.term,
                        right,
                        bound,
                        &mut analyzer.vocabulary.derivations,
                    )
                    .unwrap(),
            );
            return Some(proof);
        }
    }
    None
}

// Uses the production TSV formatter; observer tests do not mutate the process
// environment or the output OnceLock shared with concurrent tests.
pub(super) fn affine_metric_value(rows: &str, metric: &str) -> u64 {
    let matching = rows
        .lines()
        .filter_map(|line| {
            let fields = line.split('\t').collect::<Vec<_>>();
            (fields[3] == "function" && fields[5] == metric)
                .then(|| fields[6].parse::<u64>().unwrap())
        })
        .collect::<Vec<_>>();
    assert_eq!(matching.len(), 1, "exactly one emitted metric {metric}");
    matching[0]
}

fn prepare_failed_auto(
    analyzer: &mut Analyzer<'_, '_>,
    target: &AffineInequality,
    facts: &FactState,
    auto: &mut AffineAutoQuery<'_>,
) {
    assert!(
        analyzer
            .reasoning()
            .prepared_affine_target_proof(target, facts, None, auto)
            .is_none()
    );
    assert!(!auto.prepared.as_ref().unwrap().intervals.is_empty());
}

#[test]
fn affine_preparation_refreshes_intervals_after_changed_facts() {
    with_analyzer(|analyzer| {
        let affine = AffineFlowState::default();
        let [a, b] = [0; 2].map(|_| analyzer.vocabulary.new_affine_atom(IntegerType::I32));
        let datums = affine_test_datums(analyzer, &affine, &[a.clone(), b.clone()]);
        let target = affine_test_target(
            &a.add(&b, &mut AffineCheckState::new()).unwrap(),
            &AffineForm::constant(0),
            -1,
        );
        let mut facts = FactState::new();
        let mut auto = AffineAutoQuery::new(&affine, &[]);
        prepare_failed_auto(analyzer, &target, &facts, &mut auto);
        cache_bound(analyzer, &mut facts, datums[0], ZERO, 0);
        cache_bound(analyzer, &mut facts, datums[1], ZERO, -1);
        let scope = work::AffineTestScope::new();
        let proof = analyzer
            .reasoning()
            .prepared_affine_target_proof(&target, &facts, None, &mut auto)
            .unwrap();
        // Retaining stale intervals incorrectly enters the final L0 family.
        assert_eq!(
            affine_metric_value(&scope.rows(), "affine_final_family_starts"),
            0
        );
        let expected = analyzer
            .reasoning()
            .reference_affine_target_proof(&target, &[], ProofContext::new(&facts, &affine))
            .unwrap();
        assert_eq!(proof.parents, expected.parents);
        assert_eq!(proof.premises, expected.premises);
    });
}

#[test]
fn affine_preparation_refreshes_measure_associations_after_changed_images() {
    with_analyzer(|analyzer| {
        let affine = AffineFlowState::default();
        let [a, b, c] = [0; 3].map(|_| analyzer.vocabulary.new_affine_atom(IntegerType::I32));
        let datums = affine_test_datums(analyzer, &affine, &[a, c.clone()]);
        let target = affine_test_target(
            &b.add(&c, &mut AffineCheckState::new()).unwrap(),
            &AffineForm::constant(0),
            0,
        );
        let mut facts = FactState::new();
        for &datum in &datums {
            cache_bound(analyzer, &mut facts, datum, ZERO, 0);
        }
        let mut auto = AffineAutoQuery::new(&affine, &[]);
        prepare_failed_auto(analyzer, &target, &facts, &mut auto);
        // The FactState and term inventory are unchanged. Interior mutation
        // moves x's bound from a to b; only the prepared candidate images differ.
        affine.measure_atoms.borrow_mut().insert(datums[0], b);
        let scope = work::AffineTestScope::new();
        let proof = analyzer
            .reasoning()
            .prepared_affine_target_proof(&target, &facts, None, &mut auto)
            .unwrap();
        assert_eq!(
            affine_metric_value(&scope.rows(), "affine_final_family_starts"),
            0
        );
        let expected = analyzer
            .reasoning()
            .reference_affine_target_proof(&target, &[], ProofContext::new(&facts, &affine))
            .unwrap();
        assert_eq!(proof.parents, expected.parents);
        assert_eq!(proof.premises, expected.premises);
    });
}

#[test]
fn affine_preparation_invalidates_after_lazy_image_preparation() {
    with_analyzer(|analyzer| {
        let affine = AffineFlowState::default();
        let a = analyzer.vocabulary.new_affine_atom(IntegerType::I32);
        let target = affine_test_target(&a, &AffineForm::constant(0), -1);
        let facts = FactState::new();
        let mut auto = AffineAutoQuery::new(&affine, &[]);
        prepare_failed_auto(analyzer, &target, &facts, &mut auto);
        let previous_index = Rc::clone(&auto.prepared.as_ref().unwrap().l0);
        let fresh = cache_measure(analyzer, 0);
        assert!(!affine.measure_atoms.borrow().contains_key(&fresh));
        // Ordinary candidate formation mints this image before view validation;
        // the enlarged inventory must replace the shared prepared index.
        prepare_failed_auto(analyzer, &target, &facts, &mut auto);
        assert!(affine.measure_atoms.borrow().contains_key(&fresh));
        assert!(!Rc::ptr_eq(
            &previous_index,
            &auto.prepared.as_ref().unwrap().l0
        ));
    });
}

#[test]
fn affine_preparation_keeps_later_distinct_bridge_success_and_parents() {
    with_analyzer(|analyzer| {
        let affine = AffineFlowState::default();
        let [a, b, c, d, e, f] =
            [0; 6].map(|_| analyzer.vocabulary.new_affine_atom(IntegerType::I32));
        let mut check = AffineCheckState::new();
        let cd = c.add(&d, &mut check).unwrap();
        let ef = e.add(&f, &mut check).unwrap();
        let remainder = a
            .subtract(&cd, &mut check)
            .unwrap()
            .subtract(&ef, &mut check)
            .unwrap();
        let datums = affine_test_datums(
            analyzer,
            &affine,
            &[b.clone(), b.clone(), b.clone(), cd, ef, remainder],
        );
        let [r, d1, d2, m, n, p]: [TermId; 6] = datums.try_into().unwrap();
        let mut facts = FactState::new();
        for datum in [d1, d2] {
            cache_bound(analyzer, &mut facts, datum, r, 0);
            cache_bound(analyzer, &mut facts, r, datum, 0);
        }
        cache_bound(analyzer, &mut facts, m, r, 0);
        cache_bound(analyzer, &mut facts, n, ZERO, 0);
        cache_bound(analyzer, &mut facts, p, ZERO, -1);
        let target = affine_test_target(&a, &b, -1);
        let context = ProofContext::new(&facts, &affine);
        let expected = reference_numeric_bridge(analyzer, &target, r, context).unwrap();
        let scope = work::AffineTestScope::new();
        let actual = analyzer
            .reasoning()
            .numeric_affine_proof(&target, Some(r), context)
            .unwrap();
        let rows = scope.rows();
        assert_eq!(affine_metric_value(&rows, "affine_auto_calls_initial"), 1);
        assert_eq!(affine_metric_value(&rows, "affine_auto_calls_bridge"), 4);
        assert_eq!(affine_metric_value(&rows, "affine_direct_initial"), 5);
        assert_eq!(affine_metric_value(&rows, "affine_final_family_starts"), 5);
        assert_eq!(
            affine_metric_value(&rows, "affine_final_family_exhaustions"),
            4
        );
        assert_eq!(actual.premises, expected.premises);
        assert_eq!(actual.parents, expected.parents);
        let closed = context.close(
            &analyzer.vocabulary.terms,
            &analyzer.vocabulary.goals,
            &mut analyzer.vocabulary.derivations,
        );
        let bridge = closed
            .bound_proof(m, r, 0, &mut analyzer.vocabulary.derivations)
            .unwrap();
        assert_eq!(
            actual.parents.last(),
            Some(&bridge),
            "the successful bridge stays appended"
        );
    });
}

#[test]
fn summary_contradiction_observer_keeps_lazy_images_private() {
    with_analyzer(|analyzer| {
        let function = analyzer.input.function.id;
        analyzer.input.restored_summary = Some(RestoredSummary {
            call: super::super::super::ConcreteCallOccurrence {
                caller: function,
                node_path: crate::NodePath { components: vec![] },
                callee: function,
            },
            postconditions: Vec::new(),
            contradiction: std::cell::Cell::new(false),
        });
        let measure = cache_measure(analyzer, 0);
        let mut state = ProofFlowState::default();
        let affine = state.affine.clone();
        let atom_count = analyzer.vocabulary.affine_atoms.len();
        let term_count = analyzer.vocabulary.terms.ids().count();
        let derivation_count = analyzer.vocabulary.derivations.nodes.len();
        analyzer.reasoning().observe_summary_context(&state);
        assert_eq!(state.affine, affine);
        assert_eq!(analyzer.vocabulary.affine_atoms.len(), atom_count);
        assert_eq!(analyzer.vocabulary.terms.ids().count(), term_count);
        assert_eq!(
            analyzer.vocabulary.derivations.nodes.len(),
            derivation_count
        );
        assert!(
            !analyzer
                .input
                .restored_summary
                .as_ref()
                .unwrap()
                .contradiction
                .get()
        );
        analyzer.vocabulary.measure_atom(measure, &state.affine);
        assert_eq!(analyzer.vocabulary.affine_atoms.len(), atom_count + 1);
        assert_eq!(state.affine.measure_atoms.borrow().len(), 1);

        cache_bound(analyzer, &mut state.facts, ZERO, ZERO, -1);
        analyzer.reasoning().observe_summary_context(&state);
        assert!(
            analyzer
                .input
                .restored_summary
                .as_ref()
                .unwrap()
                .contradiction
                .get()
        );
    });
}

#[test]
fn affine_index_cache_matches_full_rebuild_for_ordered_images() {
    with_integer_parameters(&[IntegerType::I32; 3], |analyzer| {
        let mut affine = AffineFlowState::default();
        let [a, b] = [0, 1].map(|_| analyzer.vocabulary.new_affine_atom(IntegerType::I32));
        let mut check = AffineCheckState::new();
        let shifted = a.add(&AffineForm::constant(5), &mut check).unwrap();
        let mixed = a
            .scale(-2, &mut check)
            .unwrap()
            .add(&b, &mut check)
            .unwrap();
        // Insert out of source order; candidate order must remain term order
        // then binding order, including aliases and a multi-atom image.
        for (binding, value) in [(2, mixed), (0, a.clone()), (1, shifted)] {
            affine.values.insert(BindingId(binding), value);
        }
        let measure = cache_measure(analyzer, 10);
        affine.measure_atoms.borrow_mut().insert(measure, b.clone());
        let candidates = analyzer.reasoning().affine_l0_candidates(&affine);
        assert_eq!(candidates.len(), 5);
        assert_eq!(candidates[1].term, measure);
        let [x, alias] = [candidates[2].term, candidates[3].term];
        let mut facts = FactState::new();
        cache_bound(analyzer, &mut facts, x, ZERO, 9);
        cache_bound(analyzer, &mut facts, alias, ZERO, 11);
        let (closed, index) =
            assert_affine_index_matches_rebuild(analyzer, ProofContext::new(&facts, &affine));
        let selected = index.entry(a.terms(), &closed, &mut check).unwrap();
        assert_eq!(selected.inequality.upper(), 6);
        assert_eq!(
            selected.left, alias,
            "later strictly stronger image replaces the first"
        );
        cache_bound(analyzer, &mut facts, x, ZERO, 6);
        let (closed, tied) =
            assert_affine_index_matches_rebuild(analyzer, ProofContext::new(&facts, &affine));
        assert_eq!(
            tied.entry(a.terms(), &closed, &mut check).unwrap().left,
            x,
            "first equal image wins"
        );
        assert!(!Rc::ptr_eq(&index, &tied));

        // A coefficient negation overflows for some ordered pairs. Other
        // representable pairs, including the independent b image, survive.
        affine
            .values
            .insert(BindingId(0), a.scale(i128::MIN, &mut check).unwrap());
        let (closed, overflow) =
            assert_affine_index_matches_rebuild(analyzer, ProofContext::new(&facts, &affine));
        assert!(overflow.entry(b.terms(), &closed, &mut check).is_some());
        // A constant difference of MIN cannot be negated; another shifted
        // alias of the same coefficient vector must still be considered.
        affine.values.insert(
            BindingId(0),
            a.add(&AffineForm::constant(i128::MIN), &mut check).unwrap(),
        );
        assert_affine_index_matches_rebuild(analyzer, ProofContext::new(&facts, &affine));
    });
}

#[test]
fn affine_index_cache_rebuilds_after_facts_kills_and_joins() {
    with_analyzer(|analyzer| {
        let affine = AffineFlowState::default();
        let [x, y] = [0, 1].map(|binding| cache_measure(analyzer, binding));
        let mut facts = FactState::new();
        cache_bound(analyzer, &mut facts, x, y, 3);
        let (_, first) =
            assert_affine_index_matches_rebuild(analyzer, ProofContext::new(&facts, &affine));
        let mut fork = facts.clone();
        let (_, shared) =
            assert_affine_index_matches_rebuild(analyzer, ProofContext::new(&fork, &affine));
        assert!(Rc::ptr_eq(&first, &shared));
        cache_bound(analyzer, &mut fork, x, y, 1);
        let (closed, stronger) =
            assert_affine_index_matches_rebuild(analyzer, ProofContext::new(&fork, &affine));
        assert_eq!(closed.tight_bound(x, y), Some(1));
        assert!(!Rc::ptr_eq(&first, &stronger));
        materialize_closure_before_kill(
            &mut fork,
            &analyzer.vocabulary.terms,
            &analyzer.vocabulary.goals,
            &mut analyzer.vocabulary.derivations,
        );
        let (_, snapshot) =
            assert_affine_index_matches_rebuild(analyzer, ProofContext::new(&fork, &affine));
        assert!(!Rc::ptr_eq(&stronger, &snapshot));
        fork.kill(|term| term == y);
        let (closed, killed) =
            assert_affine_index_matches_rebuild(analyzer, ProofContext::new(&fork, &affine));
        assert!(!closed.derives_bound(x, y, 3));
        assert!(!Rc::ptr_eq(&snapshot, &killed));
        // The sibling keeps the old relation; a cache keyed by the address
        // of a reused local state or by its candidate count gets this wrong.
        let (closed, _) =
            assert_affine_index_matches_rebuild(analyzer, ProofContext::new(&facts, &affine));
        assert_eq!(closed.tight_bound(x, y), Some(3));
        let event = analyzer
            .vocabulary
            .derivations
            .event(FlowEventKind::Join, None);
        let joined = join_at(
            &[facts, fork],
            &analyzer.vocabulary.terms,
            &analyzer.vocabulary.goals,
            &mut analyzer.vocabulary.derivations,
            event,
        );
        let (closed, _) =
            assert_affine_index_matches_rebuild(analyzer, ProofContext::new(&joined, &affine));
        assert!(!closed.derives_bound(x, y, 3));
    });
}

#[test]
fn affine_caches_share_signed_only_views_and_reject_new_numeric_premises() {
    with_analyzer(|analyzer| {
        let affine = AffineFlowState::default();
        let x = cache_measure(analyzer, 0);
        let mut facts = FactState::new();
        cache_bound(analyzer, &mut facts, x, ZERO, 9);
        let a = analyzer.vocabulary.measure_atom(x, &affine);
        let target = AffineInequality::from_bounded_forms(
            &a,
            &AffineForm::constant(0),
            8,
            &mut AffineCheckState::new(),
        )
        .unwrap();
        let (ordinary, index) = analyzer
            .reasoning()
            .affine_query_view(ProofContext::new(&facts, &affine));
        assert!(
            analyzer
                .reasoning()
                .affine_model_refutes(&target, &[], &ordinary, &index)
        );
        assert_eq!(analyzer.vocabulary.affine_models.len(), 1);

        let goal = analyzer
            .reasoning()
            .intern_goal_expression(GoalExpression::Datum(GoalDatum::Literal(
                CheckedValue::Bool(true),
            )));
        let mut view = facts.clone();
        let event = analyzer
            .vocabulary
            .derivations
            .event(FlowEventKind::S1, None);
        view.establish_goal(
            goal,
            GoalSign::Positive,
            &analyzer.vocabulary.goals,
            &mut analyzer.vocabulary.derivations,
            event,
        );
        let (signed, shared) = analyzer
            .reasoning()
            .affine_query_view(ProofContext::new(&view, &affine));
        assert!(
            !Rc::ptr_eq(&ordinary, &signed),
            "the signed view has its own closure"
        );
        assert!(
            Rc::ptr_eq(&index, &shared),
            "signed facts add no numeric premise"
        );
        assert!(
            analyzer
                .reasoning()
                .affine_model_refutes(&target, &[], &signed, &shared)
        );
        assert_eq!(
            analyzer.vocabulary.affine_models.len(),
            1,
            "the same model was reused"
        );

        // A new explicit affine premise must not retain the old falsifying
        // point even though the L0 index is unchanged.
        let assumptions = [affine_premise(target.clone(), 0)];
        assert!(!analyzer.reasoning().affine_model_refutes(
            &target,
            &assumptions,
            &signed,
            &shared
        ));
        assert_eq!(analyzer.vocabulary.affine_models.len(), 2);

        // An origin equality/projection that changes L0 must miss both
        // caches: the old point x = 9 no longer satisfies the view.
        cache_bound(analyzer, &mut view, x, ZERO, 8);
        let (stronger, rebuilt) = analyzer
            .reasoning()
            .affine_query_view(ProofContext::new(&view, &affine));
        assert!(!Rc::ptr_eq(&shared, &rebuilt));
        assert!(
            !analyzer
                .reasoning()
                .affine_model_refutes(&target, &[], &stronger, &rebuilt)
        );
        let observed = analyzer
            .reasoning()
            .affine_target_proof(&target, &[], ProofContext::new(&view, &affine))
            .unwrap();
        analyzer.vocabulary.affine_l0_cache = None;
        analyzer.vocabulary.affine_models.clear();
        let fresh = analyzer
            .reasoning()
            .affine_target_proof(&target, &[], ProofContext::new(&view, &affine))
            .unwrap();
        assert_eq!(observed.parents, fresh.parents);
        assert_eq!(observed.premises, fresh.premises);
    });
}

/// An exclusion shares every L0 store with the state it extends, yet it
/// tightens the closed bounds the lazy index memoizes: excluding the upper
/// endpoint 5 of `x <= 5` closes `x <= 4`. Reusing the index across the two
/// states would answer from the looser bound.
#[test]
fn affine_index_cache_misses_when_only_an_exclusion_differs() {
    with_analyzer(|analyzer| {
        let affine = AffineFlowState::default();
        let x = cache_measure(analyzer, 0);
        let _ = analyzer.vocabulary.measure_atom(x, &affine);
        let mut plain = FactState::new();
        cache_bound(analyzer, &mut plain, x, ZERO, 5);
        let (before, index) =
            assert_affine_index_matches_rebuild(analyzer, ProofContext::new(&plain, &affine));
        assert_eq!(before.tight_bound(x, ZERO), Some(5));

        let expression = analyzer
            .reasoning()
            .intern_goal_expression(GoalExpression::Datum(GoalDatum::Place {
                root: BindingId(0),
                projections: Vec::new(),
                ty: CheckedType::Integer(IntegerType::U64),
                admission: GoalAdmission::default(),
            }));
        let values: std::sync::Arc<[i128]> = [5].into();
        let event = analyzer
            .vocabulary
            .derivations
            .event(FlowEventKind::S17, None);
        let proof = analyzer
            .vocabulary
            .derivations
            .intern(DerivationNode::IntegerExclusion {
                detail: Box::new(ExclusionProof {
                    projection: Some((x, 0)),
                    expression,
                    values: std::sync::Arc::clone(&values),
                    conclusion: ExclusionConclusion::Set,
                    event: Some(event),
                    parents: Vec::new(),
                }),
            });
        let mut excluded = plain.clone();
        excluded.establish_exclusion(Exclusion::from_view(
            expression,
            values,
            Some((x, 0)),
            proof,
            &analyzer.vocabulary.goals,
        ));
        let (after, rebuilt) =
            assert_affine_index_matches_rebuild(analyzer, ProofContext::new(&excluded, &affine));
        assert_eq!(after.tight_bound(x, ZERO), Some(4));
        assert!(
            !Rc::ptr_eq(&index, &rebuilt),
            "the exclusion changes the closed bounds the index memoizes"
        );
    });
}

#[test]
fn affine_cache_reads_current_parents_for_equal_bounds_with_different_proofs() {
    with_analyzer(|analyzer| {
        let affine = AffineFlowState::default();
        let x = cache_measure(analyzer, 0);
        let a = analyzer.vocabulary.measure_atom(x, &affine);
        let target = AffineInequality::from_bounded_forms(
            &a,
            &AffineForm::constant(0),
            9,
            &mut AffineCheckState::new(),
        )
        .unwrap();
        let mut first = FactState::new();
        cache_bound(analyzer, &mut first, x, ZERO, 9);
        let (closed, index) = analyzer
            .reasoning()
            .affine_query_view(ProofContext::new(&first, &affine));
        let parent = closed
            .bound_proof(x, ZERO, 9, &mut analyzer.vocabulary.derivations)
            .unwrap();
        let mut second = FactState::new();
        cache_bound(analyzer, &mut second, x, ZERO, 9);
        let (changed, rebuilt) = analyzer
            .reasoning()
            .affine_query_view(ProofContext::new(&second, &affine));
        let next_parent = changed
            .bound_proof(x, ZERO, 9, &mut analyzer.vocabulary.derivations)
            .unwrap();
        assert_ne!(
            parent, next_parent,
            "equal bounds retain their own source event"
        );
        assert!(
            !Rc::ptr_eq(&index, &rebuilt),
            "different L0 proof stores are not shared"
        );
        let observed = analyzer
            .reasoning()
            .affine_target_proof(&target, &[], ProofContext::new(&second, &affine))
            .unwrap();
        assert!(observed.parents.contains(&next_parent));
        assert!(!observed.parents.contains(&parent));
        analyzer.vocabulary.affine_l0_cache = None;
        let fresh = analyzer
            .reasoning()
            .affine_target_proof(&target, &[], ProofContext::new(&second, &affine))
            .unwrap();
        assert_eq!(observed.parents, fresh.parents);
        assert_eq!(observed.premises, fresh.premises);
    });
}

#[test]
fn affine_index_cache_keys_complete_current_images_even_with_a_closed_context() {
    with_integer_parameters(&[IntegerType::I32; 2], |analyzer| {
        let facts = FactState::new();
        let mut affine = AffineFlowState::default();
        let measure = cache_measure(analyzer, 10);
        let a = analyzer.vocabulary.new_affine_atom(IntegerType::I32);
        let b = analyzer.vocabulary.new_affine_atom(IntegerType::I32);
        affine.values.insert(BindingId(0), a.clone());
        analyzer.vocabulary.terms.intern(TermKind::Place(
            ResolvedPlace::binding(BindingId(1)),
            IntegerType::I32,
        ));
        let _ = analyzer.reasoning().affine_l0_candidates(&affine);
        let closed = ProofClosure::new(
            &facts,
            &analyzer.vocabulary.terms,
            &analyzer.vocabulary.goals,
            &mut analyzer.vocabulary.derivations,
        );
        let mut previous = None;
        let mut check = AffineCheckState::new();
        for image in [
            a.clone(),
            a.add(&AffineForm::constant(7), &mut check).unwrap(),
            a.scale(2, &mut check).unwrap(),
            b,
        ] {
            affine.values.insert(BindingId(0), image);
            let context = ProofContext {
                facts: &facts,
                affine: &affine,
                closed: Some(&closed),
                origin_view: OriginView::Pending,
            };
            let (view, index) = assert_affine_index_matches_rebuild(analyzer, context);
            assert!(
                Rc::ptr_eq(&view, &closed.state),
                "only value images changed"
            );
            if let Some(old) = previous.replace(index.clone()) {
                assert!(!Rc::ptr_eq(&old, &index));
            }
        }
        // A measure kill can replace its atom with unchanged L0 facts and
        // term/goal revisions. The candidate list, not those revisions,
        // distinguishes this current value from the one at the old point.
        affine.measure_atoms.borrow_mut().remove(&measure);
        let (view, reminted) =
            assert_affine_index_matches_rebuild(analyzer, ProofContext::new(&facts, &affine));
        assert!(Rc::ptr_eq(&view, &closed.state));
        assert!(!Rc::ptr_eq(previous.as_ref().unwrap(), &reminted));
        let image = affine.values.remove(&BindingId(0)).unwrap();
        affine.values.insert(BindingId(1), image);
        let (view, renamed) =
            assert_affine_index_matches_rebuild(analyzer, ProofContext::new(&facts, &affine));
        assert!(Rc::ptr_eq(&view, &closed.state));
        assert!(
            !Rc::ptr_eq(&reminted, &renamed),
            "same images, different L0 terms"
        );
        affine.values.remove(&BindingId(1));
        let (_, removed) =
            assert_affine_index_matches_rebuild(analyzer, ProofContext::new(&facts, &affine));
        assert!(!Rc::ptr_eq(&renamed, &removed));
    });
}

#[test]
fn affine_index_cache_rebuilds_on_inventory_revisions_and_contradiction() {
    with_analyzer(|analyzer| {
        let mut facts = FactState::new();
        let affine = AffineFlowState::default();
        let measure = cache_measure(analyzer, 0);
        let (old_closed, old) =
            assert_affine_index_matches_rebuild(analyzer, ProofContext::new(&facts, &affine));
        // A newly registered measure gets an image before closing the view.
        let fresh = cache_measure(analyzer, 1);
        let (view, grown) =
            assert_affine_index_matches_rebuild(analyzer, ProofContext::new(&facts, &affine));
        assert!(!Rc::ptr_eq(&old_closed, &view));
        assert!(!Rc::ptr_eq(&old, &grown));
        let image = analyzer.vocabulary.measure_atom(fresh, &affine);
        assert!(
            grown
                .entry(image.terms(), &view, &mut AffineCheckState::new())
                .is_some()
        );
        let count = analyzer.vocabulary.terms.ids().count();
        analyzer
            .vocabulary
            .terms
            .set_measure_bound(measure, MeasureBound::Constant(7));
        let (_, fixed) =
            assert_affine_index_matches_rebuild(analyzer, ProofContext::new(&facts, &affine));
        assert_eq!(count, analyzer.vocabulary.terms.ids().count());
        assert!(!Rc::ptr_eq(&grown, &fixed));

        let expression = GoalExpression::Datum(GoalDatum::Literal(CheckedValue::Bool(true)));
        let goal = analyzer
            .vocabulary
            .goals
            .intern(expression.clone(), None, None, vec![]);
        let event = analyzer
            .vocabulary
            .derivations
            .event(FlowEventKind::S1, None);
        facts.establish_goal(
            goal,
            GoalSign::Positive,
            &analyzer.vocabulary.goals,
            &mut analyzer.vocabulary.derivations,
            event,
        );
        let (_, before) =
            assert_affine_index_matches_rebuild(analyzer, ProofContext::new(&facts, &affine));
        let count = analyzer.vocabulary.goals.ids().count();
        let same = analyzer.vocabulary.goals.intern(
            expression,
            Some(Relation::Bound {
                left: fresh,
                right: ZERO,
                bound: 2,
            }),
            None,
            vec![],
        );
        assert_eq!(goal, same);
        assert_eq!(count, analyzer.vocabulary.goals.ids().count());
        let (view, projected) =
            assert_affine_index_matches_rebuild(analyzer, ProofContext::new(&facts, &affine));
        // A projection lets L0 prove a signed goal, not the reverse. S1
        // publishes a comparison's relation separately; attaching metadata
        // to an already-established opaque goal cannot establish fresh <= 2.
        assert_eq!(view.tight_bound(fresh, ZERO), Some(i128::from(u64::MAX)));
        assert!(!view.derives_bound(fresh, ZERO, 2));
        assert!(view.derives_goal(goal, GoalSign::Positive, &analyzer.vocabulary.goals));
        assert!(
            Rc::ptr_eq(&before, &projected),
            "goal metadata adds no L0 relation"
        );
        facts.establish_goal(
            goal,
            GoalSign::Negative,
            &analyzer.vocabulary.goals,
            &mut analyzer.vocabulary.derivations,
            event,
        );
        // Contradiction bypasses exact-vector lookup in DIRECT; compare the
        // selected contradiction proof with and without the memo below.
        let (view, index) = analyzer
            .reasoning()
            .affine_query_view(ProofContext::new(&facts, &affine));
        assert!(view.contradictory());
        assert!(!Rc::ptr_eq(&projected, &index));
        let impossible =
            AffineInequality::from_terms(&[], -1, &mut AffineCheckState::new()).unwrap();
        let answer = analyzer
            .reasoning()
            .affine_target_proof(&impossible, &[], ProofContext::new(&facts, &affine))
            .unwrap();
        assert_eq!(answer.parents, vec![view.contradiction_proof().unwrap()]);
        analyzer.vocabulary.affine_l0_cache = None;
        let rebuilt = analyzer
            .reasoning()
            .affine_target_proof(&impossible, &[], ProofContext::new(&facts, &affine))
            .unwrap();
        assert_eq!(answer.parents, rebuilt.parents);
    });
}

#[test]
fn affine_index_cache_preserves_direct_auto_families_and_selected_parents() {
    with_analyzer(|analyzer| {
        let mut facts = FactState::new();
        let affine = AffineFlowState::default();
        let [x, y] = [0, 1].map(|binding| cache_measure(analyzer, binding));
        let [a, b, c, d, p, q] =
            [0; 6].map(|_| analyzer.vocabulary.new_affine_atom(IntegerType::U64));
        let mut check = AffineCheckState::new();
        let ab = a.add(&b, &mut check).unwrap();
        let cd = c.add(&d, &mut check).unwrap();
        affine.measure_atoms.borrow_mut().insert(x, ab.clone());
        affine.measure_atoms.borrow_mut().insert(y, cd.clone());
        cache_bound(analyzer, &mut facts, x, ZERO, 2);
        cache_bound(analyzer, &mut facts, y, ZERO, 3);
        let target = |form: &AffineForm, upper| {
            AffineInequality::from_bounded_forms(
                form,
                &AffineForm::constant(0),
                upper,
                &mut AffineCheckState::new(),
            )
            .unwrap()
        };
        let premise = |inequality, ordinal| ActiveAffineFact {
            inequality,
            evidence: AffineFactEvidence::Source(SourceAffineFactRef::LoopInvariant(
                SourceLoopInvariantRef {
                    loop_id: CheckedLoopId(0),
                    source_ordinal: ordinal,
                },
            )),
        };
        let sum = ab.add(&cd, &mut check).unwrap();
        let pq = p.add(&q, &mut check).unwrap();
        let cases = [
            (target(&ab, 2), vec![], true), // DIRECT exact image.
            (target(&ab, 1), vec![], false),
            (target(&sum, 5), vec![], true), // Final L0 image + DIRECT.
            (target(&sum, 4), vec![], false),
            (target(&p, 4), vec![premise(target(&p, 4), 0)], true),
            (
                target(&pq, 10),
                vec![premise(target(&p, 4), 0), premise(target(&q, 6), 1)],
                true,
            ),
            (
                target(&pq, 9),
                vec![premise(target(&p, 4), 0), premise(target(&q, 6), 1)],
                false,
            ),
            (
                target(&p, 4),
                vec![premise(target(&p.scale(6, &mut check).unwrap(), 27), 0)],
                true,
            ),
        ];
        for (target, assumptions, expected) in cases {
            let context = ProofContext::new(&facts, &affine);
            analyzer.vocabulary.affine_l0_cache = None;
            let (closed, primed) = analyzer.reasoning().affine_query_view(context);
            assert!(primed.exact.borrow().is_empty());
            assert!(primed.complete.borrow().is_none());
            let observed = analyzer
                .reasoning()
                .affine_target_proof(&target, &assumptions, context)
                .map(|proof| (proof.premises, proof.parents));
            assert!(Rc::ptr_eq(
                &primed,
                &analyzer.vocabulary.affine_l0_cache.as_ref().unwrap().index
            ));
            // Force the unchanged full builder, not a second lookup of the
            // same memo. Compare the selected source and L0 parents as well
            // as success; an incomplete final-image family must fail here.
            let full = affine_l0_index(&primed.candidates, &closed, &mut check);
            analyzer.vocabulary.affine_l0_cache = Some(AffineL0Cache {
                l0: AffineL0Content::new(
                    &facts,
                    &analyzer.vocabulary.terms,
                    &analyzer.vocabulary.derivations,
                    &closed,
                ),
                index: Rc::new(full_affine_query_index(primed.candidates.clone(), &full)),
            });
            let rebuilt = analyzer
                .reasoning()
                .affine_target_proof(&target, &assumptions, context)
                .map(|proof| (proof.premises, proof.parents));
            assert_eq!(observed, rebuilt, "{target:?}");
            analyzer.vocabulary.affine_l0_cache = None;
            let reference = analyzer
                .reasoning()
                .reference_affine_target_proof(&target, &assumptions, context)
                .map(|proof| (proof.premises, proof.parents));
            assert_eq!(observed, reference, "allocating route: {target:?}");
            assert_eq!(observed.is_some(), expected, "{target:?}");
        }
    });
}

#[test]
fn affine_scratch_preserves_late_winners_cancellation_and_boundary_routes() {
    with_analyzer(|analyzer| {
        let [a, b] = [0; 2].map(|_| {
            analyzer
                .vocabulary
                .new_affine_atom(IntegerType::I32)
                .unit_term()
                .unwrap()
        });
        let inequality = |terms: &[(AffineTermId, i128)], upper| {
            AffineInequality::from_terms(terms, upper, &mut AffineCheckState::new()).unwrap()
        };
        let source = |ordinal| {
            SourceAffineFactRef::LoopInvariant(SourceLoopInvariantRef {
                loop_id: CheckedLoopId(0),
                source_ordinal: ordinal,
            })
        };
        let cases = [
            (
                "unrepresentable single before first of two successes",
                inequality(&[(a, 1)], 4),
                vec![
                    inequality(&[(a, i128::MIN), (b, 1)], 0),
                    inequality(&[(a, 1)], 4),
                    inequality(&[(a, 1)], 3),
                ],
                Some(vec![(1, 1)]),
            ),
            (
                "failed and overflowing pairs before the successful pair",
                inequality(&[(a, 1), (b, 1)], 10),
                vec![
                    inequality(&[(a, i128::MAX)], 0),
                    inequality(&[(a, 1)], 4),
                    inequality(&[(b, 1)], 6),
                ],
                Some(vec![(1, 1), (2, 1)]),
            ),
            (
                "pair cancellation then zero residual",
                inequality(&[(a, 1)], 0),
                vec![
                    inequality(&[(a, 2), (b, -2)], 0),
                    inequality(&[(a, -1), (b, 2)], 0),
                ],
                Some(vec![(0, 1), (1, 1)]),
            ),
            (
                "MIN coefficient cancellation still fails before addition",
                inequality(&[(a, i128::MIN)], 0),
                vec![inequality(&[(a, i128::MIN)], 0)],
                None,
            ),
            (
                "residual coefficient overflow is not a proof",
                inequality(&[(a, i128::MAX)], 0),
                vec![inequality(&[(a, -1)], 0)],
                None,
            ),
            (
                "upper overflow does not hide the later exact MIN bound",
                inequality(&[(a, 1)], i128::MIN),
                vec![inequality(&[(a, 1)], 1), inequality(&[(a, 1)], i128::MIN)],
                Some(vec![(1, 1)]),
            ),
        ];
        let facts = FactState::new();
        let affine = AffineFlowState::default();
        for (name, target, premises, expected_sources) in cases {
            let assumptions = premises
                .into_iter()
                .enumerate()
                .map(|(ordinal, inequality)| ActiveAffineFact {
                    inequality,
                    evidence: AffineFactEvidence::Source(source(u32::try_from(ordinal).unwrap())),
                })
                .collect::<Vec<_>>();
            let context = ProofContext::new(&facts, &affine);
            analyzer.vocabulary.affine_l0_cache = None;
            let actual = analyzer
                .reasoning()
                .affine_target_proof(&target, &assumptions, context)
                .map(|proof| (proof.premises, proof.parents));
            analyzer.vocabulary.affine_l0_cache = None;
            let expected = analyzer
                .reasoning()
                .reference_affine_target_proof(&target, &assumptions, context)
                .map(|proof| (proof.premises, proof.parents));
            assert_eq!(actual, expected, "{name}");
            assert_eq!(
                actual.as_ref().map(|(premises, _)| premises.clone()),
                expected_sources.map(|selected| selected
                    .into_iter()
                    .map(|(ordinal, factor)| {
                        AffinePremiseUse {
                            source: source(ordinal),
                            factor,
                        }
                    })
                    .collect::<Vec<_>>()),
                "source selection pins the single/pair route: {name}"
            );
        }
    });
}

#[test]
fn canonical_interval_requests_keep_endpoint_ties_and_selected_parents() {
    with_integer_parameters(&[IntegerType::I32; 3], |analyzer| {
        let mut affine = AffineFlowState::default();
        let a = analyzer.vocabulary.new_affine_atom(IntegerType::I32);
        let b = analyzer.vocabulary.new_affine_atom(IntegerType::I32);
        affine.values.insert(BindingId(0), a.clone());
        affine.values.insert(BindingId(1), a.clone());
        affine.values.insert(BindingId(2), b.clone());
        let candidates = analyzer.reasoning().affine_l0_candidates(&affine);
        let mut facts = FactState::new();
        cache_bound(analyzer, &mut facts, candidates[1].term, ZERO, 5);
        cache_bound(analyzer, &mut facts, candidates[2].term, ZERO, 5);
        cache_bound(analyzer, &mut facts, ZERO, candidates[3].term, 2);
        let (closed, l0) = analyzer
            .reasoning()
            .affine_query_view(ProofContext::new(&facts, &affine));
        let mut selected = vec![
            closed
                .bound_proof(
                    candidates[1].term,
                    ZERO,
                    5,
                    &mut analyzer.vocabulary.derivations,
                )
                .unwrap(),
            closed
                .bound_proof(
                    ZERO,
                    candidates[3].term,
                    2,
                    &mut analyzer.vocabulary.derivations,
                )
                .unwrap(),
        ];
        selected.sort_unstable_by_key(|parent| parent.0);
        selected.dedup();
        let mut query = AffineDirectQuery::new(&l0, &affine, &closed);
        let mut reference = AffineDirectQuery::new(&l0, &affine, &closed);
        for upper in [9, 8, 9] {
            let target = AffineInequality::from_terms(
                &[(b.unit_term().unwrap(), -2), (a.unit_term().unwrap(), 1)],
                upper,
                &mut AffineCheckState::new(),
            )
            .unwrap();
            let actual = analyzer.reasoning().affine_interval_proof(
                &target,
                &mut query,
                &mut AffineCheckState::new(),
            );
            let expected = analyzer.reasoning().reference_affine_interval_proof(
                &target,
                &mut reference,
                &mut AffineCheckState::new(),
            );
            assert_eq!(actual, expected);
            assert_eq!(actual, Ok((upper == 9).then(|| selected.clone())));
        }
    });
}

#[test]
fn affine_index_cache_demands_only_requested_vectors_and_memoizes_absence() {
    with_analyzer(|analyzer| {
        let affine = AffineFlowState::default();
        let mut facts = FactState::new();
        let x = cache_measure(analyzer, 0);
        for binding in 1..16 {
            cache_measure(analyzer, binding);
        }
        cache_bound(analyzer, &mut facts, x, ZERO, 7);
        let a = analyzer.vocabulary.measure_atom(x, &affine);
        let target = AffineInequality::from_bounded_forms(
            &a,
            &AffineForm::constant(0),
            7,
            &mut AffineCheckState::new(),
        )
        .unwrap();
        let context = ProofContext::new(&facts, &affine);
        let (closed, index) = analyzer.reasoning().affine_query_view(context);
        assert!(index.exact.borrow().is_empty());
        assert!(
            analyzer
                .reasoning()
                .affine_target_proof(&target, &[], context)
                .is_some()
        );
        assert_eq!(index.exact.borrow().len(), 1);
        assert!(index.complete.borrow().is_none());
        {
            let mut check = AffineCheckState::new();
            let first = index.entry(a.terms(), &closed, &mut check).unwrap();
            let repeated = index.entry(a.terms(), &closed, &mut check).unwrap();
            assert!(
                std::ptr::eq(&*first, &*repeated),
                "lazy warm hits are borrowed"
            );
            assert_eq!(check.used(), 0);
        }
        let absent = analyzer.vocabulary.new_affine_atom(IntegerType::I32);
        for _ in 0..2 {
            assert!(
                index
                    .entry(absent.terms(), &closed, &mut AffineCheckState::new())
                    .is_none()
            );
            assert_eq!(index.exact.borrow().len(), 2);
            assert!(matches!(
                index.exact.borrow().get(absent.terms()),
                Some(None)
            ));
        }
        let (_, repeated) = analyzer.reasoning().affine_query_view(context);
        assert!(Rc::ptr_eq(&index, &repeated));
    });
}

fn compare_final_filter(
    analyzer: &mut Analyzer<'_, '_>,
    target: &AffineInequality,
    affine: &AffineFlowState,
    facts: &FactState,
    succeeds: bool,
) -> String {
    let context = ProofContext::new(facts, affine);
    let expected = analyzer
        .reasoning()
        .reference_affine_target_proof(target, &[], context)
        .map(|proof| (proof.premises, proof.parents));
    let scope = work::AffineTestScope::new();
    // Exercise the final-family filter even when a countermodel could skip AUTO.
    let actual = analyzer
        .reasoning()
        .affine_target_search(target, &[], context, false)
        .map(|proof| (proof.premises, proof.parents));
    assert_eq!(
        actual, expected,
        "the complete reference fixes answers and first parents"
    );
    assert_eq!(actual.is_some(), succeeds);
    scope.rows()
}

#[test]
fn final_l0_filter_skips_feasible_disjoint_images() {
    with_analyzer(|analyzer| {
        let affine = AffineFlowState::default();
        let [a, b] = [0; 2].map(|_| analyzer.vocabulary.new_affine_atom(IntegerType::I32));
        let r = affine_test_datums(analyzer, &affine, &[b])[0];
        let mut facts = FactState::new();
        cache_bound(analyzer, &mut facts, r, ZERO, 0);
        let target = affine_test_target(&a, &AffineForm::constant(0), -1);
        let rows = compare_final_filter(analyzer, &target, &affine, &facts, false);
        assert_eq!(affine_metric_value(&rows, "affine_final_images_total"), 3);
        assert_eq!(
            affine_metric_value(&rows, "affine_final_images_selected"),
            0
        );
        assert_eq!(affine_metric_value(&rows, "affine_final_images_visited"), 0);
        assert_eq!(affine_metric_value(&rows, "affine_final_images_skipped"), 3);
        assert_eq!(
            affine_metric_value(&rows, "affine_final_filter_fallbacks"),
            0
        );
    });
}

#[test]
fn final_l0_filter_rebuilds_infeasible_exceptions_after_changed_facts_or_images() {
    for change_image in [false, true] {
        with_analyzer(|analyzer| {
            let affine = AffineFlowState::default();
            let [a, b, c] = [0; 3].map(|_| analyzer.vocabulary.new_affine_atom(IntegerType::U64));
            // A zero-width structural atom, independent of the sum's opaque L0 name.
            analyzer.vocabulary.affine_atoms[a.unit_term().unwrap().index() as usize].maximum = 0;
            let sum = b.add(&c, &mut AffineCheckState::new()).unwrap();
            let r = affine_test_datums(analyzer, &affine, std::slice::from_ref(&sum))[0];
            let target = affine_test_target(&a, &AffineForm::constant(0), -1);
            let assumptions = Vec::new();
            let mut auto = AffineAutoQuery::new(&affine, &assumptions);
            let mut facts = FactState::new();
            cache_bound(analyzer, &mut facts, r, ZERO, 0);
            // Populate the final-family classification even when a countermodel
            // could otherwise bypass the filter whose invalidation this tests.
            assert!(
                analyzer
                    .reasoning()
                    .prepared_affine_target_search(&target, &facts, None, &mut auto, false)
                    .is_none()
            );
            assert!(
                auto.prepared
                    .as_ref()
                    .unwrap()
                    .final_interval_exceptions
                    .as_ref()
                    .unwrap()
                    .is_empty()
            );
            let previous_closed = Rc::clone(&auto.prepared.as_ref().unwrap().closed);
            if change_image {
                affine.measure_atoms.borrow_mut().insert(
                    r,
                    sum.add(&AffineForm::constant(1), &mut AffineCheckState::new())
                        .unwrap(),
                );
            } else {
                cache_bound(analyzer, &mut facts, r, ZERO, -1);
            }
            let closed = close(
                &facts,
                &analyzer.vocabulary.terms,
                &analyzer.vocabulary.goals,
                &mut analyzer.vocabulary.derivations,
            );
            assert!(
                !closed.contradictory(),
                "L0 cannot see the sum's nonnegative operands"
            );
            let expected = analyzer
                .reasoning()
                .reference_affine_target_proof(&target, &[], ProofContext::new(&facts, &affine))
                .unwrap();
            let scope = work::AffineTestScope::new();
            let actual = analyzer
                .reasoning()
                .prepared_affine_target_search(&target, &facts, None, &mut auto, false)
                .unwrap();
            assert_eq!(actual.parents, expected.parents);
            assert_eq!(actual.premises, expected.premises);
            if change_image {
                assert!(
                    Rc::ptr_eq(&previous_closed, &auto.prepared.as_ref().unwrap().closed),
                    "an image change invalidates classification even with the same closed facts"
                );
            }
            let rows = scope.rows();
            assert_eq!(
                affine_metric_value(&rows, "affine_final_images_selected"),
                1
            );
            assert_eq!(affine_metric_value(&rows, "affine_final_images_visited"), 1);
            assert_eq!(affine_metric_value(&rows, "affine_final_images_skipped"), 2);
            assert!(
                !auto
                    .prepared
                    .as_ref()
                    .unwrap()
                    .final_interval_exceptions
                    .as_ref()
                    .unwrap()
                    .is_empty()
            );
        });
    }
}

#[test]
fn final_l0_filter_keeps_first_overlapping_parent_before_later_winner() {
    with_analyzer(|analyzer| {
        let affine = AffineFlowState::default();
        let [a, b, c, d, e] = [0; 5].map(|_| analyzer.vocabulary.new_affine_atom(IntegerType::U64));
        analyzer.vocabulary.affine_atoms[a.unit_term().unwrap().index() as usize].maximum = 0;
        let mut check = AffineCheckState::new();
        let images = [
            d,
            a.add(&b, &mut check).unwrap(),
            a.add(&c, &mut check).unwrap(),
            e.scale(2, &mut check).unwrap(),
        ];
        let datums = affine_test_datums(analyzer, &affine, &images);
        let mut facts = FactState::new();
        for (term, upper) in [
            (datums[0], 0),
            (datums[1], -1),
            (datums[2], -1),
            (datums[3], -2),
        ] {
            cache_bound(analyzer, &mut facts, term, ZERO, upper);
        }
        let target = affine_test_target(&a, &AffineForm::constant(0), -1);
        let rows = compare_final_filter(analyzer, &target, &affine, &facts, true);
        assert!(affine_metric_value(&rows, "affine_final_images_skipped") > 0);
        assert!(
            affine_metric_value(&rows, "affine_final_images_visited")
                < affine_metric_value(&rows, "affine_final_images_selected"),
            "a later retained winner is not visited after the first proof"
        );
        let (closed, l0) = analyzer
            .reasoning()
            .affine_query_view(ProofContext::new(&facts, &affine));
        let mut query = AffineDirectQuery::new(&l0, &affine, &closed);
        let later = affine_test_target(&images[3], &AffineForm::constant(0), -2);
        assert!(
            analyzer
                .reasoning()
                .affine_candidate_residual_proof(
                    &target,
                    &later,
                    &mut query,
                    &mut AffineCheckState::new(),
                )
                .is_some(),
            "the later disjoint candidate independently succeeds"
        );
        let proof = analyzer
            .reasoning()
            .affine_target_proof(&target, &[], ProofContext::new(&facts, &affine))
            .unwrap();
        let closed = close(
            &facts,
            &analyzer.vocabulary.terms,
            &analyzer.vocabulary.goals,
            &mut analyzer.vocabulary.derivations,
        );
        let first = closed
            .bound_proof(datums[1], ZERO, -1, &mut analyzer.vocabulary.derivations)
            .unwrap();
        assert!(
            proof.parents.contains(&first),
            "the first overlapping winner remains selected"
        );
    });
}

#[test]
fn final_l0_filter_keeps_disjoint_exact_complements_and_gcd_tightenings() {
    for factor in [1, 2] {
        with_analyzer(|analyzer| {
            let affine = AffineFlowState::default();
            let [a, b] = [0; 2].map(|_| analyzer.vocabulary.new_affine_atom(IntegerType::I32));
            let mut check = AffineCheckState::new();
            let images = [
                b.scale(factor, &mut check).unwrap(),
                a.subtract(&b, &mut check).unwrap(),
            ];
            let datums = affine_test_datums(analyzer, &affine, &images);
            let mut facts = FactState::new();
            cache_bound(analyzer, &mut facts, datums[0], ZERO, 0);
            cache_bound(analyzer, &mut facts, datums[1], ZERO, -1);
            let target = affine_test_target(&a, &AffineForm::constant(0), -1);
            let rows = compare_final_filter(analyzer, &target, &affine, &facts, true);
            assert_eq!(
                affine_metric_value(&rows, "affine_final_filter_fallbacks"),
                0
            );
            assert!(affine_metric_value(&rows, "affine_final_images_visited") > 0);
        });
    }
}

#[test]
fn final_l0_filter_falls_back_when_disjoint_terms_repair_interval_prefix_overflow() {
    with_analyzer(|analyzer| {
        let affine = AffineFlowState::default();
        let [a, b, c, d] = [0; 4].map(|_| analyzer.vocabulary.new_affine_atom(IntegerType::I32));
        for form in [&a, &b, &c, &d] {
            let atom =
                &mut analyzer.vocabulary.affine_atoms[form.unit_term().unwrap().index() as usize];
            atom.minimum = 1;
            atom.maximum = 1;
        }
        let r = affine_test_datums(analyzer, &affine, &[b])[0];
        let mut facts = FactState::new();
        cache_bound(analyzer, &mut facts, r, ZERO, 1);
        let target = AffineInequality::from_terms(
            &[
                (a.unit_term().unwrap(), i128::MAX),
                (c.unit_term().unwrap(), 1),
                (d.unit_term().unwrap(), -i128::MAX),
            ],
            1,
            &mut AffineCheckState::new(),
        )
        .unwrap();
        let rows = compare_final_filter(analyzer, &target, &affine, &facts, true);
        assert_eq!(
            affine_metric_value(&rows, "affine_final_filter_fallbacks"),
            1
        );
        assert_eq!(affine_metric_value(&rows, "affine_final_images_skipped"), 0);
        assert_eq!(
            affine_metric_value(&rows, "affine_final_images_total"),
            affine_metric_value(&rows, "affine_final_images_selected")
        );
    });
}

#[test]
fn final_l0_filter_retains_disjoint_images_with_overflowing_interval_minima() {
    with_analyzer(|analyzer| {
        let affine = AffineFlowState::default();
        let [a, b, c, d] = [0; 4].map(|_| analyzer.vocabulary.new_affine_atom(IntegerType::I32));
        for (form, endpoint) in [(&a, 0), (&b, 1), (&c, 1), (&d, 1)] {
            let atom =
                &mut analyzer.vocabulary.affine_atoms[form.unit_term().unwrap().index() as usize];
            atom.minimum = endpoint;
            atom.maximum = endpoint;
        }
        let mut check = AffineCheckState::new();
        // min(R) overflows MAX+1 before cancellation; T-R sums -MAX-1+MAX
        // representably to -1. Unknown feasibility must retain this witness.
        let image = b
            .scale(i128::MAX, &mut check)
            .unwrap()
            .add(&c, &mut check)
            .unwrap()
            .subtract(&d.scale(i128::MAX, &mut check).unwrap(), &mut check)
            .unwrap();
        let r = affine_test_datums(analyzer, &affine, &[image])[0];
        let mut facts = FactState::new();
        cache_bound(analyzer, &mut facts, r, ZERO, 0);
        let target = affine_test_target(&a, &AffineForm::constant(0), -1);
        let rows = compare_final_filter(analyzer, &target, &affine, &facts, true);
        assert_eq!(
            affine_metric_value(&rows, "affine_final_images_selected"),
            1
        );
        assert_eq!(affine_metric_value(&rows, "affine_final_images_visited"), 1);
        assert_eq!(affine_metric_value(&rows, "affine_final_images_skipped"), 2);
        assert_eq!(
            affine_metric_value(&rows, "affine_final_filter_fallbacks"),
            0
        );
    });
}

#[test]
fn final_l0_filter_preserves_checked_coefficient_and_bound_skips() {
    for (coefficient, upper, image_coefficient, image_upper, endpoint, succeeds) in [
        (i128::MIN, -1, i128::MIN, 0, 0, false),
        (i128::MAX, i128::MAX - 1, 2, -2, 1, true),
        (1, i128::MIN, 2, 1, 0, false),
    ] {
        with_analyzer(|analyzer| {
            let affine = AffineFlowState::default();
            let a = analyzer.vocabulary.new_affine_atom(IntegerType::I32);
            let atom_id = a.unit_term().unwrap();
            let atom = &mut analyzer.vocabulary.affine_atoms[atom_id.index() as usize];
            atom.minimum = endpoint;
            atom.maximum = endpoint;
            let image = a
                .scale(image_coefficient, &mut AffineCheckState::new())
                .unwrap();
            let r = affine_test_datums(analyzer, &affine, &[image])[0];
            let mut facts = FactState::new();
            cache_bound(analyzer, &mut facts, r, ZERO, image_upper);
            let target = AffineInequality::from_terms(
                &[(atom_id, coefficient)],
                upper,
                &mut AffineCheckState::new(),
            )
            .unwrap();
            let rows = compare_final_filter(analyzer, &target, &affine, &facts, succeeds);
            let candidate = AffineInequality::from_terms(
                &[(atom_id, image_coefficient)],
                image_upper,
                &mut AffineCheckState::new(),
            )
            .unwrap();
            assert_eq!(
                AffineInequality::residual_after(&target, &candidate, &mut AffineCheckState::new()),
                Err(AffineCheckError::ArithmeticOverflow),
                "the raw residual must retain its original checked-arithmetic skip"
            );
            assert!(affine_metric_value(&rows, "affine_final_images_visited") > 0);
        });
    }
}

#[test]
fn affine_index_cache_promoted_final_family_keeps_disjoint_images_and_late_winners() {
    with_integer_parameters(&[IntegerType::I32; 3], |analyzer| {
        let mut affine = AffineFlowState::default();
        let a = analyzer.vocabulary.new_affine_atom(IntegerType::I32);
        let b = analyzer.vocabulary.new_affine_atom(IntegerType::I32);
        let mut check = AffineCheckState::new();
        affine.values.insert(BindingId(0), b.clone());
        affine
            .values
            .insert(BindingId(1), a.subtract(&b, &mut check).unwrap());
        affine.values.insert(
            BindingId(2),
            b.add(&AffineForm::constant(5), &mut check).unwrap(),
        );
        let candidates = analyzer.reasoning().affine_l0_candidates(&affine);
        let mut facts = FactState::new();
        cache_bound(analyzer, &mut facts, candidates[1].term, ZERO, 0);
        cache_bound(analyzer, &mut facts, candidates[2].term, ZERO, 1);
        // The later alias supplies b <= -1; b <= 0 cannot prove a <= 0.
        cache_bound(analyzer, &mut facts, candidates[3].term, ZERO, 4);
        let context = ProofContext::new(&facts, &affine);
        let (closed, lazy) = analyzer.reasoning().affine_query_view(context);
        let full = affine_l0_index(&candidates, &closed, &mut check);
        for upper in [0, -1] {
            analyzer.vocabulary.affine_l0_cache = Some(AffineL0Cache {
                l0: AffineL0Content::new(
                    &facts,
                    &analyzer.vocabulary.terms,
                    &analyzer.vocabulary.derivations,
                    &closed,
                ),
                index: Rc::clone(&lazy),
            });
            let target = AffineInequality::from_bounded_forms(
                &a,
                &AffineForm::constant(0),
                upper,
                &mut check,
            )
            .unwrap();
            // The exhaustive traversal: a refuting point would end the
            // failing search before the final family promotes the index.
            let observed = analyzer
                .reasoning()
                .affine_target_search(&target, &[], context, false)
                .map(|proof| (proof.premises, proof.parents));
            assert_eq!(observed.is_some(), upper == 0);
            assert!(
                lazy.complete.borrow().is_some(),
                "success and exhaustion promote"
            );
            assert!(lazy.exact.borrow().is_empty());
            analyzer.vocabulary.affine_l0_cache = Some(AffineL0Cache {
                l0: AffineL0Content::new(
                    &facts,
                    &analyzer.vocabulary.terms,
                    &analyzer.vocabulary.derivations,
                    &closed,
                ),
                index: Rc::new(full_affine_query_index(candidates.clone(), &full)),
            });
            let expected = analyzer
                .reasoning()
                .affine_target_search(&target, &[], context, false)
                .map(|proof| (proof.premises, proof.parents));
            assert_eq!(observed, expected);
            let refutable = analyzer
                .reasoning()
                .affine_target_proof(&target, &[], context)
                .map(|proof| (proof.premises, proof.parents));
            assert_eq!(observed, refutable, "a refuting point changes no result");
        }
        assert_eq!(
            lazy.entry(b.terms(), &closed, &mut check).unwrap().left,
            candidates[3].term
        );
    });
}

#[test]
fn affine_refuting_point_ends_only_searches_the_traversal_fails() {
    with_integer_parameters(&[IntegerType::I32; 2], |analyzer| {
        let mut affine = AffineFlowState::default();
        let a = analyzer.vocabulary.new_affine_atom(IntegerType::I32);
        let b = analyzer.vocabulary.new_affine_atom(IntegerType::I32);
        affine.values.insert(BindingId(0), a.clone());
        affine.values.insert(BindingId(1), b.clone());
        let candidates = analyzer.reasoning().affine_l0_candidates(&affine);
        let mut facts = FactState::new();
        // a < b <= 10, so a <= 9 holds and nothing tighter does.
        cache_bound(
            analyzer,
            &mut facts,
            candidates[1].term,
            candidates[2].term,
            -1,
        );
        cache_bound(analyzer, &mut facts, candidates[2].term, ZERO, 10);
        let context = ProofContext::new(&facts, &affine);
        let mut check = AffineCheckState::new();
        let zero = AffineForm::constant(0);
        let a_less_b = a.subtract(&b, &mut check).unwrap();
        let b_less_a = b.subtract(&a, &mut check).unwrap();
        let mut at_most = |form: &AffineForm, upper| {
            AffineInequality::from_bounded_forms(form, &zero, upper, &mut check).unwrap()
        };
        let cases = [
            (at_most(&a, 9), true),
            (at_most(&a, 8), false),
            (at_most(&a_less_b, -1), true),
            (at_most(&a_less_b, -2), false),
            (at_most(&b_less_a, 0), false),
        ];
        for (target, provable) in cases {
            analyzer.vocabulary.affine_l0_cache = None;
            analyzer.vocabulary.affine_models.clear();
            let (_, lazy) = analyzer.reasoning().affine_query_view(context);
            let refuting = analyzer
                .reasoning()
                .affine_target_proof(&target, &[], context)
                .map(|proof| (proof.premises, proof.parents));
            assert_eq!(refuting.is_some(), provable, "{target:?}");
            assert_eq!(
                analyzer
                    .vocabulary
                    .affine_models
                    .iter()
                    .any(|cache| cache.refuted_target() == Some(&target)),
                !provable,
                "a point falsifies exactly the unprovable targets: {target:?}"
            );
            // The exhaustive traversal of an unprovable target always ends
            // in the final family, which promotes the index.
            assert!(
                lazy.complete.borrow().is_none(),
                "a refuted search never enters the final family: {target:?}"
            );
            analyzer.vocabulary.affine_l0_cache = None;
            let (_, exhaustive_index) = analyzer.reasoning().affine_query_view(context);
            let exhaustive = analyzer
                .reasoning()
                .affine_target_search(&target, &[], context, false)
                .map(|proof| (proof.premises, proof.parents));
            assert_eq!(
                exhaustive_index.complete.borrow().is_some(),
                !provable,
                "{target:?}"
            );
            assert_eq!(refuting, exhaustive, "{target:?}");
        }
        // Step 6 over the right term Z reads the bridge images a <= 9 and
        // b <= 10, which hold at the point falsifying a <= 8.
        let unprovable = at_most(&a, 8);
        let provable = at_most(&a, 9);
        assert!(
            analyzer
                .reasoning()
                .numeric_affine_proof(&unprovable, Some(ZERO), context)
                .is_none()
        );
        assert!(
            analyzer
                .reasoning()
                .numeric_affine_proof(&provable, Some(ZERO), context)
                .is_some()
        );
    });
}

/// An explicit affine premise as the source records it.
fn affine_premise(inequality: AffineInequality, ordinal: u32) -> ActiveAffineFact {
    ActiveAffineFact {
        inequality,
        evidence: AffineFactEvidence::Source(SourceAffineFactRef::LoopInvariant(
            SourceLoopInvariantRef {
                loop_id: CheckedLoopId(0),
                source_ordinal: ordinal,
            },
        )),
    }
}

fn affine_target(terms: &[(AffineTermId, i128)], upper: i128) -> AffineInequality {
    AffineInequality::from_terms(terms, upper, &mut AffineCheckState::new()).unwrap()
}

/// What one target does with a fresh cache, with the refutation enabled and
/// as the exhaustive traversal.
struct RefutationObserved {
    /// The refutation-enabled search found a proof.
    found: bool,
    /// Its proof, or its absence, equals the exhaustive traversal's.
    same_as_traversal: bool,
    /// A point falsifying exactly this target is recorded in the view.
    refuted: bool,
    /// The search entered the final family, which promotes the index.
    promoted: bool,
}

fn observe_refutation(
    analyzer: &mut Analyzer<'_, '_>,
    target: &AffineInequality,
    assumptions: &[ActiveAffineFact],
    context: ProofContext<'_>,
) -> RefutationObserved {
    analyzer.vocabulary.affine_l0_cache = None;
    analyzer.vocabulary.affine_models.clear();
    let (_, lazy) = analyzer.reasoning().affine_query_view(context);
    let refuting = analyzer
        .reasoning()
        .affine_target_proof(target, assumptions, context)
        .map(|proof| (proof.premises, proof.parents));
    let refuted = analyzer
        .vocabulary
        .affine_models
        .iter()
        .any(|cache| cache.refuted_target() == Some(target));
    let promoted = lazy.complete.borrow().is_some();
    analyzer.vocabulary.affine_l0_cache = None;
    let exhaustive = analyzer
        .reasoning()
        .affine_target_search(target, assumptions, context, false)
        .map(|proof| (proof.premises, proof.parents));
    RefutationObserved {
        found: refuting.is_some(),
        same_as_traversal: refuting == exhaustive,
        refuted,
        promoted,
    }
}

/// Guard: `ModelView::new` reads the explicit affine premises into `facts`,
/// and every point it searches satisfies them.
///
/// Without the premise `a <= 5` the point `a = i32::MAX` falsifies
/// `a <= 5`; a model that ignored `facts` would keep that point and report
/// the provable target refuted, so the search would skip the traversal that
/// finds the proof. The test fails then at the first assertion, and the
/// premise-free control shows the model does refute the same target when no
/// premise forbids the point.
#[test]
fn affine_refutation_respects_explicit_premises() {
    with_integer_parameters(&[IntegerType::I32; 2], |analyzer| {
        let mut affine = AffineFlowState::default();
        let a = analyzer.vocabulary.new_affine_atom(IntegerType::I32);
        let b = analyzer.vocabulary.new_affine_atom(IntegerType::I32);
        affine.values.insert(BindingId(0), a.clone());
        affine.values.insert(BindingId(1), b);
        let facts = FactState::new();
        let context = ProofContext::new(&facts, &affine);
        let (closed, index) = analyzer.reasoning().affine_query_view(context);
        let a_term = a.unit_term().unwrap();
        let at_most_five = affine_target(&[(a_term, 1)], 5);
        let at_most_four = affine_target(&[(a_term, 1)], 4);
        let premise = vec![affine_premise(at_most_five.clone(), 0)];

        // a <= 5 under the premise a <= 5: no point falsifies it.
        analyzer.vocabulary.affine_models.clear();
        assert!(
            !analyzer
                .reasoning()
                .affine_model_refutes(&at_most_five, &premise, &closed, &index),
            "a point violating the premise a <= 5 must not refute a <= 5"
        );
        assert!(
            !analyzer
                .vocabulary
                .affine_models
                .iter()
                .any(|cache| cache.refuted_target().is_some())
        );
        let observed = observe_refutation(analyzer, &at_most_five, &premise, context);
        assert!(observed.found, "the premise proves its own bound");
        assert!(!observed.refuted);
        assert!(observed.same_as_traversal);

        // a <= 4 under the same premise: a = 5 falsifies it.
        assert!(analyzer.reasoning().affine_model_refutes(
            &at_most_four,
            &premise,
            &closed,
            &index
        ));
        assert!(
            analyzer
                .vocabulary
                .affine_models
                .iter()
                .any(|cache| cache.refuted_target() == Some(&at_most_four))
        );
        let observed = observe_refutation(analyzer, &at_most_four, &premise, context);
        assert!(!observed.found);
        assert!(observed.refuted);

        // Control: with no premise, a = i32::MAX falsifies a <= 5.
        assert!(
            analyzer
                .reasoning()
                .affine_model_refutes(&at_most_five, &[], &closed, &index)
        );
    });
}

/// Guard: step 6 skips its bridge loop only when `bridges_hold` finds the
/// refuting point satisfying every bridge image `candidate - right <= bound`.
///
/// `R` is a term with an affine image `r` that no L0 candidate has, so the
/// view's pair images say nothing of `R`; the L0 fact `a - R <= 0` and the
/// affine premise `r <= 3` prove `a <= 3` only through step 6 (residual
/// `r <= 3`). The recorded point has `a = i32::MAX` and `r = 3`, which
/// violates the bridge image `a - r <= 0`, so `bridges_hold` is `None` and
/// step 6 must run. If the guard were dropped, so that any recorded
/// refutation skipped the loop, `numeric_affine_proof` would return no proof
/// and the last assertion fails. The two direct calls pin the guard from
/// both sides: the same refutation also satisfies every bridge image to
/// the zero term, so a guard that never held would fail the second.
#[test]
fn affine_refutation_does_not_skip_step_six_when_a_bridge_image_fails() {
    with_integer_parameters(&[IntegerType::I32; 2], |analyzer| {
        let mut affine = AffineFlowState::default();
        let a = analyzer.vocabulary.new_affine_atom(IntegerType::I32);
        let b = analyzer.vocabulary.new_affine_atom(IntegerType::I32);
        let r = analyzer.vocabulary.new_affine_atom(IntegerType::I32);
        affine.values.insert(BindingId(0), a.clone());
        affine.values.insert(BindingId(1), b);
        // The function has two parameters, so binding 2 has no integer type
        // and is neither an L0 candidate nor a step-6 candidate, while its
        // image is still the value of the place term `right`.
        affine.values.insert(BindingId(2), r.clone());
        let candidates = analyzer.reasoning().affine_l0_candidates(&affine);
        assert_eq!(candidates.len(), 3, "Z and the two parameters only");
        let right = analyzer.vocabulary.terms.intern(TermKind::Place(
            ResolvedPlace::spelled(PlaceRoot::Binding(BindingId(2)), false, Vec::new()),
            IntegerType::I32,
        ));
        let mut facts = FactState::new();
        cache_bound(analyzer, &mut facts, candidates[1].term, right, 0);
        let mut check = AffineCheckState::new();
        let zero = AffineForm::constant(0);
        let r_at_most_three =
            AffineInequality::from_bounded_forms(&r, &zero, 3, &mut check).unwrap();
        affine.facts.push(affine_premise(r_at_most_three, 0));
        let target = AffineInequality::from_bounded_forms(&a, &zero, 3, &mut check).unwrap();
        let assumptions = affine_facts(&affine);
        let context = ProofContext::new(&facts, &affine);

        analyzer.vocabulary.affine_l0_cache = None;
        analyzer.vocabulary.affine_models.clear();
        assert!(
            analyzer
                .reasoning()
                .affine_target_proof(&target, &assumptions, context)
                .is_none(),
            "only step 6 proves a <= 3"
        );
        assert!(
            analyzer
                .vocabulary
                .affine_models
                .iter()
                .any(|cache| cache.refuted_target() == Some(&target)),
            "a point (a = i32::MAX, r = 3) falsifies the step-1 target"
        );
        let (closed, _) = analyzer.reasoning().affine_query_view(context);
        let bridges = analyzer.reasoning().affine_right_bridge_candidates(&affine);
        assert_eq!(bridges.len(), 2);
        let right_value = analyzer
            .vocabulary
            .affine_term_value(right, &affine)
            .unwrap();
        assert!(
            !analyzer.reasoning().affine_bridges_refuted(
                &target,
                &assumptions,
                &closed,
                right,
                &right_value,
                &bridges
            ),
            "the point violates the bridge image a - r <= 0"
        );
        assert!(
            analyzer.reasoning().affine_bridges_refuted(
                &target,
                &assumptions,
                &closed,
                ZERO,
                &zero,
                &bridges
            ),
            "the same point satisfies every bridge image to Z"
        );
        assert!(
            analyzer
                .reasoning()
                .numeric_affine_proof(&target, Some(right), context)
                .is_some(),
            "step 6 submits the residual r <= 3 and proves it"
        );
    });
}

/// Guard: `refute` gives a target atom outside the view the endpoint of its
/// own range that makes the target's left side largest (the `extension`),
/// and counts that value in the least sum the view's atoms must reach.
///
/// `c` has the range [0, 4] and is read by no candidate or premise. Using its
/// minimum instead of the maximum for a positive factor fails
/// `c <= 3` and `a + c <= i32::MAX + 3`, which only `c = 4` falsifies; treating
/// it as unbounded fails `c <= 4` and `a + c <= i32::MAX + 4`, which hold for
/// every value in its range. A negative factor takes the minimum.
#[test]
fn affine_refutation_values_target_atoms_outside_the_view_at_their_range() {
    with_integer_parameters(&[IntegerType::I32; 2], |analyzer| {
        let mut affine = AffineFlowState::default();
        let a = analyzer.vocabulary.new_affine_atom(IntegerType::I32);
        let b = analyzer.vocabulary.new_affine_atom(IntegerType::I32);
        let c = analyzer
            .vocabulary
            .new_affine_atom_with_interval(IntegerType::I32, 0, 4, false);
        affine.values.insert(BindingId(0), a.clone());
        affine.values.insert(BindingId(1), b);
        let facts = FactState::new();
        let context = ProofContext::new(&facts, &affine);
        let (closed, index) = analyzer.reasoning().affine_query_view(context);
        let (a_term, c_term) = (a.unit_term().unwrap(), c.unit_term().unwrap());
        let max = i128::from(i32::MAX);
        let cases = [
            (affine_target(&[(c_term, 1)], 3), true),
            (affine_target(&[(c_term, 1)], 4), false),
            (affine_target(&[(c_term, -1)], -1), true),
            (affine_target(&[(c_term, -1)], 0), false),
            (affine_target(&[(a_term, 1), (c_term, 1)], 10), true),
            (affine_target(&[(a_term, 1), (c_term, 1)], max + 3), true),
            (affine_target(&[(a_term, 1), (c_term, 1)], max + 4), false),
        ];
        for (target, refuted) in cases {
            assert_eq!(
                analyzer
                    .reasoning()
                    .affine_model_refutes(&target, &[], &closed, &index),
                refuted,
                "{target:?}"
            );
            assert_eq!(
                analyzer
                    .vocabulary
                    .affine_models
                    .iter()
                    .any(|cache| cache.refuted_target() == Some(&target)),
                refuted,
                "{target:?}"
            );
        }
        // The search agrees: c <= 4 is proved by the range, c <= 3 is not.
        let provable = affine_target(&[(c_term, 1)], 4);
        let observed = observe_refutation(analyzer, &provable, &[], context);
        assert!(observed.found);
        assert!(observed.same_as_traversal);
        let unprovable = affine_target(&[(c_term, 1)], 3);
        let observed = observe_refutation(analyzer, &unprovable, &[], context);
        assert!(!observed.found);
        assert!(observed.refuted);
        assert!(observed.same_as_traversal);
    });
}

/// Guard: every arithmetic step of the model is checked `i128`; an overflow
/// finds no point, so the exhaustive traversal decides.
///
/// A coefficient of 2^100 (or 2^64 on a `u64` atom) overflows the target's
/// value at an `i64`/`u64` endpoint, for an atom the view reads and for one it
/// does not. If any of those products wrapped or saturated, the model would
/// report a falsifying point for the unprovable targets and the first
/// assertion of each case fails; the traversal-equality and final-family
/// assertions show the traversal ran. The controls at the ranges' last
/// values show the extreme ranges alone do not disable the model.
#[test]
fn affine_refutation_finds_no_point_when_arithmetic_overflows() {
    with_integer_parameters(&[IntegerType::I64; 2], |analyzer| {
        let mut affine = AffineFlowState::default();
        let a = analyzer.vocabulary.new_affine_atom(IntegerType::I64);
        let b = analyzer.vocabulary.new_affine_atom(IntegerType::I64);
        let c = analyzer.vocabulary.new_affine_atom(IntegerType::U64);
        affine.values.insert(BindingId(0), a.clone());
        affine.values.insert(BindingId(1), b);
        let facts = FactState::new();
        let context = ProofContext::new(&facts, &affine);
        let (closed, index) = analyzer.reasoning().affine_query_view(context);
        let (a_term, c_term) = (a.unit_term().unwrap(), c.unit_term().unwrap());
        let big = 1_i128 << 100;
        let overflowing = [
            affine_target(&[(c_term, 1 << 64)], 0),
            affine_target(&[(a_term, big)], 0),
            affine_target(&[(a_term, -big)], 0),
        ];
        for target in overflowing {
            assert!(
                !analyzer
                    .reasoning()
                    .affine_model_refutes(&target, &[], &closed, &index),
                "{target:?}"
            );
            let observed = observe_refutation(analyzer, &target, &[], context);
            assert!(!observed.refuted, "{target:?}");
            assert!(!observed.found, "{target:?}");
            assert!(observed.same_as_traversal, "{target:?}");
            assert!(observed.promoted, "the full traversal ran: {target:?}");
        }
        let (i64_max, u64_max) = (i128::from(i64::MAX), i128::from(u64::MAX));
        let controls = [
            (affine_target(&[(a_term, 1)], i64_max - 1), true),
            (affine_target(&[(a_term, 1)], i64_max), false),
            (affine_target(&[(c_term, 1)], u64_max - 1), true),
            (affine_target(&[(c_term, 1)], u64_max), false),
        ];
        for (target, refuted) in controls {
            assert_eq!(
                analyzer
                    .reasoning()
                    .affine_model_refutes(&target, &[], &closed, &index),
                refuted,
                "{target:?}"
            );
        }
    });
}

/// Guard: `ModelView::new` returns `None`, and no query in the view is
/// refuted, when the atoms' ranges are empty or the premises have no
/// integer point.
///
/// With the empty range [5, 3] of the first case (minimum above maximum),
/// the search would start from the "minimum" 5 and `a <= 0` would be
/// falsified at it: a point outside the atom's range. Without the range
/// check the model reports the target refuted. In the second case the premises
/// `a <= 0` and `a >= 1` have no point; the upward search from the minimums
/// fails, and the view must record no refutation.
#[test]
fn affine_refutation_needs_a_view_with_a_point() {
    with_integer_parameters(&[IntegerType::I32; 2], |analyzer| {
        let mut affine = AffineFlowState::default();
        let empty =
            analyzer
                .vocabulary
                .new_affine_atom_with_interval(IntegerType::I32, 5, 3, false);
        let b = analyzer.vocabulary.new_affine_atom(IntegerType::I32);
        affine.values.insert(BindingId(0), empty.clone());
        affine.values.insert(BindingId(1), b);
        let facts = FactState::new();
        let context = ProofContext::new(&facts, &affine);
        let (closed, index) = analyzer.reasoning().affine_query_view(context);
        let empty_term = empty.unit_term().unwrap();
        let target = affine_target(&[(empty_term, 1)], 0);
        assert!(
            !analyzer
                .reasoning()
                .affine_model_refutes(&target, &[], &closed, &index)
        );
        assert!(
            analyzer
                .vocabulary
                .affine_models
                .iter()
                .all(|cache| cache.refuted_target().is_none())
        );
        let observed = observe_refutation(analyzer, &target, &[], context);
        assert!(!observed.refuted);
        assert!(observed.same_as_traversal);
    });

    with_integer_parameters(&[IntegerType::I32; 2], |analyzer| {
        let mut affine = AffineFlowState::default();
        let a = analyzer.vocabulary.new_affine_atom(IntegerType::I32);
        let b = analyzer.vocabulary.new_affine_atom(IntegerType::I32);
        affine.values.insert(BindingId(0), a.clone());
        affine.values.insert(BindingId(1), b);
        let facts = FactState::new();
        let context = ProofContext::new(&facts, &affine);
        let (closed, index) = analyzer.reasoning().affine_query_view(context);
        let a_term = a.unit_term().unwrap();
        let contradictory = vec![
            affine_premise(affine_target(&[(a_term, 1)], 0), 0),
            affine_premise(affine_target(&[(a_term, -1)], -1), 1),
        ];
        let target = affine_target(&[(a_term, 1)], -5);
        assert!(!analyzer.reasoning().affine_model_refutes(
            &target,
            &contradictory,
            &closed,
            &index
        ));
        assert!(
            analyzer
                .vocabulary
                .affine_models
                .iter()
                .all(|cache| cache.refuted_target().is_none())
        );
        let observed = observe_refutation(analyzer, &target, &contradictory, context);
        assert!(!observed.refuted);
        assert!(observed.same_as_traversal);
    });
}

/// Guard: `MODEL_ROUNDS` bounds the repair, and a search that does not settle
/// within it finds no point.
///
/// The premises `x0 <= x1 <= ... <= x(n-1)` are listed from the last link to
/// the first, followed by `x0 >= 1`; the repair raises one atom per round, so
/// it settles after `n + 1` rounds. For `n = 3` that is within the limit and
/// the target `x2 <= 100`, which the greatest point falsifies, is refuted.
/// For `n = 12` the upward search from the minimums runs out of rounds, the
/// view has no point, and the search falls back to the exhaustive traversal.
/// If the round limit were removed or raised past 13, the second case would
/// be refuted and its first assertion fails.
#[test]
fn affine_refutation_gives_up_when_the_repair_needs_too_many_rounds() {
    with_integer_parameters(&[IntegerType::I32; 2], |analyzer| {
        let mut affine = AffineFlowState::default();
        let a = analyzer.vocabulary.new_affine_atom(IntegerType::I32);
        let b = analyzer.vocabulary.new_affine_atom(IntegerType::I32);
        affine.values.insert(BindingId(0), a);
        affine.values.insert(BindingId(1), b);
        let facts = FactState::new();
        let context = ProofContext::new(&facts, &affine);
        let (closed, index) = analyzer.reasoning().affine_query_view(context);
        for (length, refuted) in [(3_usize, true), (12, false)] {
            let terms = (0..length)
                .map(|_| {
                    analyzer
                        .vocabulary
                        .new_affine_atom(IntegerType::I32)
                        .unit_term()
                        .unwrap()
                })
                .collect::<Vec<_>>();
            let mut inequalities = (0..length - 1)
                .rev()
                .map(|at| affine_target(&[(terms[at], 1), (terms[at + 1], -1)], 0))
                .collect::<Vec<_>>();
            inequalities.push(affine_target(&[(terms[0], -1)], -1));
            let chain = inequalities
                .into_iter()
                .enumerate()
                .map(|(ordinal, inequality)| {
                    affine_premise(inequality, u32::try_from(ordinal).unwrap())
                })
                .collect::<Vec<_>>();
            let target = affine_target(&[(terms[length - 1], 1)], 100);
            assert_eq!(
                analyzer
                    .reasoning()
                    .affine_model_refutes(&target, &chain, &closed, &index),
                refuted,
                "chain of {length}"
            );
            let observed = observe_refutation(analyzer, &target, &chain, context);
            assert!(!observed.found, "chain of {length}");
            assert_eq!(observed.refuted, refuted, "chain of {length}");
            assert!(observed.same_as_traversal, "chain of {length}");
            if !refuted {
                assert!(
                    observed.promoted,
                    "the full traversal ran: chain of {length}"
                );
            }
        }
    });
}

#[test]
fn finite_arithmetic_components_use_current_images_in_component_order() {
    use CheckedIntegerOperation::{
        AddExact, MultiplyExact, ShiftLeftExact, ShiftRightExact, SubtractExact,
    };
    // Operation, operand type, constant, constant first, current value, bad value.
    let cases = [
        (AddExact, IntegerType::U64, 4, false, 8, u64::MAX as i128),
        (AddExact, IntegerType::U64, 4, true, 8, u64::MAX as i128),
        (SubtractExact, IntegerType::U64, 4, false, 8, 3),
        (SubtractExact, IntegerType::U64, 20, true, 8, 21),
        (
            MultiplyExact,
            IntegerType::U64,
            2,
            false,
            8,
            u64::MAX as i128,
        ),
        (
            MultiplyExact,
            IntegerType::I64,
            -2,
            true,
            8,
            i64::MIN as i128,
        ),
        (
            AddExact,
            IntegerType::I64,
            -4,
            false,
            i64::MIN as i128 + 4,
            i64::MIN as i128 + 3,
        ),
        (
            SubtractExact,
            IntegerType::I64,
            4,
            false,
            i64::MIN as i128 + 4,
            i64::MIN as i128 + 3,
        ),
        (ShiftLeftExact, IntegerType::U64, 1, true, 8, 64),
        (ShiftRightExact, IntegerType::U64, 1, true, 8, 64),
    ];
    for (operation, ty, constant, constant_first, value, bad_value) in cases {
        with_analyzer(|analyzer| {
            let binding = BindingId(0);
            let value_ty = if matches!(operation, ShiftLeftExact | ShiftRightExact) {
                IntegerType::U32
            } else {
                ty
            };
            let term = analyzer
                .vocabulary
                .terms
                .intern(TermKind::Place(ResolvedPlace::binding(binding), value_ty));
            let variable = IntegerDomainOperand {
                term: Some(term),
                constant: None,
            };
            let literal = IntegerDomainOperand {
                term: Some(
                    analyzer
                        .vocabulary
                        .terms
                        .intern(TermKind::Constant(constant)),
                ),
                constant: Some(constant),
            };
            let operands = if constant_first {
                [literal, variable]
            } else {
                [variable, literal]
            };
            let operand_type = CheckedType::Integer(ty);
            let plan = analyzer
                .vocabulary
                .integer_domain_plan(operation, operand_type, &operands)
                .unwrap();
            let goal = IntegerDomainGoal {
                canonical: None,
                operation,
                operand_type,
                components: &plan.components,
                affine_clauses: None,
                affine_product: None,
            };
            let facts = FactState::new();
            let mut affine = AffineFlowState::default();
            affine.values.insert(binding, AffineForm::constant(value));
            let result = analyzer
                .reasoning()
                .prove_integer_domain_finite(ProofContext::new(&facts, &affine), &goal);
            assert_eq!(
                result.disposition,
                ProofDisposition::Proved,
                "{operation:?} {ty:?}"
            );
            assert_eq!(result.route, Some(ProofRoute::Affine));
            let DerivationNode::IntegerDomain { parents, .. } =
                &analyzer.vocabulary.derivations.nodes[result.derivation.unwrap().0 as usize]
            else {
                panic!("finite components must retain one aggregate root");
            };
            assert_eq!(parents.len(), plan.components.len());
            for (parent, request) in parents.iter().zip(&plan.components) {
                if let DerivationNode::AffineConsequence { relation, .. } =
                    &analyzer.vocabulary.derivations.nodes[parent.0 as usize]
                {
                    assert_eq!(relation.as_deref(), request_relation(request).as_ref());
                }
            }
            // A successful query publishes no fact usable with another image.
            affine
                .values
                .insert(binding, AffineForm::constant(bad_value));
            let failed = analyzer
                .reasoning()
                .prove_integer_domain_finite(ProofContext::new(&facts, &affine), &goal);
            assert_ne!(
                failed.disposition,
                ProofDisposition::Proved,
                "{operation:?} {ty:?}"
            );
            assert!(failed.derivation.is_none());
        });
    }
}

#[test]
fn finite_lower_component_uses_the_original_right_term_for_step_six() {
    with_analyzer(|analyzer| {
        let mut affine = AffineFlowState::default();
        let old = analyzer.vocabulary.terms.intern(TermKind::Measure(
            CheckedMeasure::Length,
            ResolvedPlace::binding(BindingId(0)),
        ));
        let current = analyzer.vocabulary.terms.intern(TermKind::Measure(
            CheckedMeasure::Length,
            ResolvedPlace::binding(BindingId(1)),
        ));
        let old_image = analyzer.vocabulary.measure_atom(old, &affine);
        let _ = analyzer.vocabulary.measure_atom(current, &affine);
        let fp = analyzer.vocabulary.new_affine_atom(IntegerType::U64);
        affine.facts.push(ActiveAffineFact {
            inequality: AffineInequality::from_bounded_forms(
                &fp,
                &old_image,
                -4,
                &mut AffineCheckState::new(),
            )
            .unwrap(),
            evidence: AffineFactEvidence::Source(SourceAffineFactRef::LoopInvariant(
                SourceLoopInvariantRef {
                    loop_id: CheckedLoopId(0),
                    source_ordinal: 0,
                },
            )),
        });
        let mut facts = FactState::new();
        let event = analyzer
            .vocabulary
            .derivations
            .event(FlowEventKind::S1, None);
        facts.establish(
            &Relation::Equal {
                left: old,
                right: current,
                difference: 0,
            },
            &mut analyzer.vocabulary.derivations,
            event,
        );
        let four = analyzer.vocabulary.terms.intern(TermKind::Constant(4));
        let operation = CheckedIntegerOperation::SubtractExact;
        let operand_type = CheckedType::Integer(IntegerType::U64);
        let plan = analyzer
            .vocabulary
            .integer_domain_plan(
                operation,
                operand_type,
                &[
                    IntegerDomainOperand {
                        term: Some(current),
                        constant: None,
                    },
                    IntegerDomainOperand {
                        term: Some(four),
                        constant: Some(4),
                    },
                ],
            )
            .unwrap();
        let goal = IntegerDomainGoal {
            canonical: None,
            operation,
            operand_type,
            components: &plan.components,
            affine_clauses: None,
            affine_product: None,
        };
        let result = analyzer
            .reasoning()
            .prove_integer_domain_finite(ProofContext::new(&facts, &affine), &goal);
        assert_eq!(result.disposition, ProofDisposition::Proved);
        let DerivationNode::IntegerDomain { parents, .. } =
            &analyzer.vocabulary.derivations.nodes[result.derivation.unwrap().0 as usize]
        else {
            panic!("one integer-domain root must retain both components");
        };
        assert_eq!(parents.len(), 2);
        assert!(matches!(
            analyzer.vocabulary.derivations.nodes[parents[1].0 as usize],
            DerivationNode::TransitiveBound { left: ZERO, middle, right, bound: -4, .. }
                if middle == old && right == current
        ));
        let mut unavailable = plan.components[1];
        unavailable.left = None;
        let unknown = analyzer
            .reasoning()
            .prove_finite_component(ProofContext::new(&facts, &affine), unavailable);
        assert_eq!(unknown.disposition, ProofDisposition::Unknown);
        assert!(unknown.derivation.is_none());
    });
}

// Before the repair, the first request panics while folding MAX + 1.
// This tests the existing checked-folding policy, not a source verdict.
#[test]
fn offset_request_folding_uses_the_existing_checked_constant_domain() {
    let mut terms = TermTable::new();
    let one = terms.intern(TermKind::Constant(1));
    let x = terms.intern(TermKind::Place(
        ResolvedPlace::binding(BindingId(0)),
        IntegerType::I64,
    ));
    let mut requests = [
        BoundsRequest {
            left: Some(x),
            right: one,
            bound: i128::MAX,
            distinct: true,
        },
        BoundsRequest {
            left: Some(one),
            right: x,
            bound: i128::MIN,
            distinct: true,
        },
        BoundsRequest {
            left: Some(x),
            right: ZERO,
            bound: i128::MIN,
            distinct: true,
        },
    ];
    normalize_distinct_requests(&mut requests, &terms);
    assert!(request_relation(&requests[0]).is_none());
    assert!(request_relation(&requests[1]).is_none());
    assert_eq!(
        request_relation(&requests[2]),
        Some(Relation::Distinct {
            left: ZERO,
            right: x,
            difference: i128::MAX,
        })
    );
}

// The replacement crosses term ordering without changing the mathematical
// relation. Previously both transport helpers evaluated -MIN unchecked.
#[test]
fn offset_extremes_survive_delivery_and_call_term_replacement() {
    let first = TermId(1);
    let second = TermId(2);
    let replacement = TermId(3);
    for (offset, reversed) in [
        (i128::MIN, i128::MAX),
        (i128::MIN + 1, i128::MAX),
        (i128::MAX - 1, i128::MIN + 2),
        (i128::MAX, i128::MIN + 1),
    ] {
        for (left, right, expected) in [
            (
                first,
                second,
                Relation::Distinct {
                    left: second,
                    right: replacement,
                    difference: reversed,
                },
            ),
            (
                second,
                first,
                Relation::Distinct {
                    left: second,
                    right: replacement,
                    difference: offset,
                },
            ),
        ] {
            let relation = Relation::Distinct {
                left,
                right,
                difference: offset,
            };
            assert_eq!(
                sources::substitute_delivery_relation(&relation, first, replacement),
                expected
            );
            assert_eq!(
                postconditions::replace_relation_term(&relation, first, replacement),
                expected
            );
        }
    }
}

/// A judgment window that is rolled back discards the atoms it minted, and the
/// next atom reuses the first discarded index. A power atom or product record
/// that survived the rollback would then name that unrelated value; with the
/// rollback reduced to truncating the atom table, the product-record
/// assertion and the final distinct-atom assertion both fail.
#[test]
fn discarded_atoms_leave_no_record_naming_a_reused_index() {
    with_analyzer(|analyzer| {
        let vocabulary = &mut analyzer.vocabulary;
        let amount = vocabulary.new_affine_atom(IntegerType::U32);
        let start = vocabulary.affine_atoms.len();
        let discarded = vocabulary.power_atom(&amount, IntegerType::U64).unwrap();
        let power = discarded.unit_term().unwrap();
        let shift = amount.unit_term().unwrap();
        vocabulary.product_atoms.insert(power, (shift, shift));
        let affine = AffineFlowState::default();
        affine_test_datums(analyzer, &affine, std::slice::from_ref(&discarded));
        let facts = FactState::new();
        let target = affine_test_target(&discarded, &AffineForm::constant(0), -1);
        let (closed, index) = analyzer
            .reasoning()
            .affine_query_view(ProofContext::new(&facts, &affine));
        assert!(
            analyzer
                .reasoning()
                .affine_model_refutes(&target, &[], &closed, &index)
        );
        assert!(!analyzer.vocabulary.affine_models.is_empty());
        let vocabulary = &mut analyzer.vocabulary;
        vocabulary.discard_atoms_from(start);
        assert!(vocabulary.affine_models.is_empty());
        let unrelated = vocabulary.new_affine_atom(IntegerType::U64);
        assert_eq!(unrelated, discarded);
        assert!(!vocabulary.product_atoms.contains_key(&power));
        let fresh = vocabulary.power_atom(&amount, IntegerType::U64).unwrap();
        assert_ne!(fresh, unrelated);
    });
}

// Allocating traversal retained from the base revision. It deliberately keeps
// the original pair clones, residual formation and sorted atom requests so
// comparisons do not simply run the new scratch path twice.
use crate::semantic::entailment::affine::{
    integer_tightenings, reference_residual_after, sum_explicit_inequalities,
};

impl Reasoning<'_, '_, '_> {
    pub(super) fn reference_affine_interval_proof(
        &mut self,
        inequality: &AffineInequality,
        query: &mut AffineDirectQuery<'_>,
        check: &mut AffineCheckState,
    ) -> Result<Option<Vec<DerivationId>>, AffineCheckError> {
        let mut requested = inequality
            .terms()
            .iter()
            .map(|coefficient| coefficient.term())
            .collect::<Vec<_>>();
        requested.sort_unstable();
        requested.dedup();

        if query.measures.is_none() {
            query.measures = Some(self.vocabulary.measure_terms_by_atom(query.values));
        }
        let measures = query
            .measures
            .as_ref()
            .expect("measure index prepared above");
        for atom_id in requested {
            if query.intervals.contains_key(&atom_id) {
                continue;
            }
            let atom = *self
                .vocabulary
                .affine_atoms
                .get(atom_id.index() as usize)
                .ok_or(AffineCheckError::CoefficientMismatch)?;
            let mut interval = AffineAtomInterval {
                minimum: atom.minimum,
                maximum: atom.maximum,
                minimum_parent: None,
                maximum_parent: None,
            };
            let mut bindings = query
                .values
                .values
                .iter()
                .filter_map(|(binding, value)| {
                    (value.unit_term() == Some(atom_id)).then_some(*binding)
                })
                .collect::<Vec<_>>();
            bindings.sort_by_key(|binding| binding.0);
            let mut terms = bindings
                .into_iter()
                .filter_map(|binding| {
                    if self.input.affine_binding_type(binding) != Some(atom.ty) {
                        return None;
                    }
                    Some(self.vocabulary.terms.intern(TermKind::Place(
                        ResolvedPlace::spelled(PlaceRoot::Binding(binding), false, Vec::new()),
                        atom.ty,
                    )))
                })
                .collect::<Vec<_>>();
            if let Some(measures) = measures.get(&atom_id) {
                terms.extend(measures.iter().copied());
            }
            for term in terms {
                if let Some(upper) = query.closed.tight_bound(term, ZERO)
                    && upper < interval.maximum
                {
                    interval.maximum = upper;
                    interval.maximum_parent = Some((term, ZERO, upper));
                }
                if let Some(negative_lower) = query.closed.tight_bound(ZERO, term)
                    && let Some(lower) = negative_lower.checked_neg()
                    && lower > interval.minimum
                {
                    interval.minimum = lower;
                    interval.minimum_parent = Some((ZERO, term, negative_lower));
                }
            }
            query.intervals.insert(atom_id, interval);
        }

        if query.closed.contradictory() {
            return Ok(query.closed.contradiction_proof().map(|proof| vec![proof]));
        }
        let proved = interval_proves(
            inequality,
            |term| {
                query
                    .intervals
                    .get(&term)
                    .map(|interval| (interval.minimum, interval.maximum))
            },
            check,
        )?;
        if !proved {
            return Ok(None);
        }
        let mut parents = Vec::new();
        for coefficient in inequality.terms() {
            let interval = query
                .intervals
                .get(&coefficient.term())
                .ok_or(AffineCheckError::CoefficientMismatch)?;
            let selected = if coefficient.coefficient() > 0 {
                interval.maximum_parent
            } else {
                interval.minimum_parent
            };
            if let Some((left, right, bound)) = selected {
                let parent = query
                    .closed
                    .bound_proof(left, right, bound, &mut self.vocabulary.derivations)
                    .ok_or(AffineCheckError::CoefficientMismatch)?;
                parents.push(parent);
            }
        }
        parents.sort_unstable_by_key(|parent| parent.0);
        parents.dedup();
        Ok(Some(parents))
    }

    pub(super) fn reference_affine_residual_proof(
        &mut self,
        inequality: &AffineInequality,
        query: &mut AffineDirectQuery<'_>,
        check: &mut AffineCheckState,
    ) -> Result<Option<Vec<DerivationId>>, AffineCheckError> {
        if query.closed.contradictory() {
            return Ok(query.closed.contradiction_proof().map(|proof| vec![proof]));
        }
        if let Some(parents) =
            self.vocabulary
                .affine_l0_proof(inequality, query.l0, query.closed, check)?
        {
            return Ok(Some(parents));
        }
        self.reference_affine_interval_proof(inequality, query, check)
    }

    pub(super) fn reference_affine_candidate_residual_proof(
        &mut self,
        target: &AffineInequality,
        candidate: &AffineInequality,
        query: &mut AffineDirectQuery<'_>,
        check: &mut AffineCheckState,
    ) -> Option<Vec<DerivationId>> {
        let tightenings = integer_tightenings(candidate, target, check);
        for accumulated in std::iter::once(candidate).chain(tightenings.iter()) {
            let Ok(residual) = reference_residual_after(target, accumulated, check) else {
                continue;
            };
            if let Ok(Some(parents)) = self.reference_affine_residual_proof(&residual, query, check)
            {
                return Some(parents);
            }
        }
        None
    }

    pub(super) fn reference_affine_l0_then_direct_proof(
        &mut self,
        target: &AffineInequality,
        query: &mut AffineDirectQuery<'_>,
        check: &mut AffineCheckState,
    ) -> Option<Vec<DerivationId>> {
        super::super::super::work::affine_final_family_start();
        let l0 = query.l0;
        let mut ordinal = 0;
        while let Some(entry) = l0.ordered_entry(ordinal, query.closed, check) {
            ordinal += 1;
            let Some(mut parents) = self.reference_affine_candidate_residual_proof(
                target,
                &entry.inequality,
                query,
                check,
            ) else {
                continue;
            };
            let Some(parent) = query.closed.bound_proof(
                entry.left,
                entry.right,
                entry.bound,
                &mut self.vocabulary.derivations,
            ) else {
                continue;
            };
            parents.push(parent);
            parents.sort_unstable_by_key(|parent| parent.0);
            parents.dedup();
            return Some(parents);
        }
        super::super::super::work::affine_final_family_exhausted();
        None
    }

    pub(super) fn reference_affine_target_proof(
        &mut self,
        target: &AffineInequality,
        assumptions: &[ActiveAffineFact],
        context: ProofContext<'_>,
    ) -> Option<AffineConsequenceProof> {
        let values = context.affine;
        let mut check = AffineCheckState::new();
        let (closed, l0) = self.affine_query_view(context);
        let mut query = AffineDirectQuery::new(&l0, values, &closed);
        if let Ok(Some(parents)) =
            self.reference_affine_residual_proof(target, &mut query, &mut check)
        {
            return Some(AffineConsequenceProof {
                premises: Vec::new(),
                parents,
            });
        }
        let automatic = automatic_affine_premises(assumptions, &mut check).ok()?;

        // Preserve the complete coefficient-one single-premise route. Every
        // premise is tried independently; an arithmetic error in one candidate
        // cannot suppress a later source or value-image fact.
        for (index, assumption) in automatic.iter().enumerate() {
            // A candidate that cannot participate in an i128 residual grants
            // no authority, but it must not hide a later independently
            // representable source fact in the same deterministic order.
            if let Some(parents) = self.reference_affine_candidate_residual_proof(
                target,
                &assumption.inequality,
                &mut query,
                &mut check,
            ) {
                return Some(affine_consequence_from_residual(
                    &[(index, 1)],
                    &automatic,
                    parents,
                ));
            }
        }

        // R2 exhausts the source-shaped set of unordered coefficient-one
        // pairs, including one premise used twice. There is no greedy state,
        // backtracking cutoff, or cumulative work budget: fact order changes
        // only which successful derivation is retained, never acceptance.
        if let Some((first, second, parents)) =
            reference_first_two_premise_candidate(&automatic, &mut check, |sum, check| {
                self.reference_affine_candidate_residual_proof(target, sum, &mut query, check)
            })
        {
            let selected = if first == second {
                vec![(first, 2)]
            } else {
                vec![(first, 1), (second, 1)]
            };
            return Some(affine_consequence_from_residual(
                &selected, &automatic, parents,
            ));
        }

        // Ordinary L0 relations remain outside the affine premise set. This
        // is the specification's final `DIRECT(T - R)` family: subtract each
        // strongest indexed L0 image once, then run the ordinary DIRECT check
        // on the residual. DIRECT may itself close an exact L0 image, but the
        // route never publishes or recursively saturates either relation.
        self.reference_affine_l0_then_direct_proof(target, &mut query, &mut check)
            .map(|parents| AffineConsequenceProof {
                premises: Vec::new(),
                parents,
            })
    }
}

pub(super) fn reference_first_two_premise_candidate<T>(
    premises: &[AutomaticAffinePremise],
    check: &mut AffineCheckState,
    mut prove: impl FnMut(&AffineInequality, &mut AffineCheckState) -> Option<T>,
) -> Option<(usize, usize, T)> {
    for first in 0..premises.len() {
        for second in first..premises.len() {
            let pair = [
                premises[first].inequality.clone(),
                premises[second].inequality.clone(),
            ];
            let Ok(sum) = sum_explicit_inequalities(&pair, check) else {
                continue;
            };
            if let Some(proof) = prove(&sum, check) {
                return Some((first, second, proof));
            }
        }
    }
    None
}

fn condition_not(expression: GoalExpression) -> GoalExpression {
    GoalExpression::Operation {
        row: GoalOperation::Boolean(CheckedBooleanOperation::Not),
        type_arguments: Vec::new(),
        const_arguments: Vec::new(),
        result: CheckedType::Bool,
        arguments: vec![expression],
    }
}

#[test]
fn condition_view_rejects_an_existing_negation_origin_class() {
    use crate::semantic::entailment::state::GoalOrigin;

    with_integer_parameters(&[IntegerType::I32; 2], |analyzer| {
        let ty = CheckedType::Integer(IntegerType::I32);
        let compare = |binding| GoalExpression::Operation {
            row: GoalOperation::Integer {
                operation: CheckedIntegerOperation::LessEqual,
                operand_type: ty,
            },
            type_arguments: Vec::new(),
            const_arguments: Vec::new(),
            result: CheckedType::Bool,
            arguments: vec![
                goal_binding_place(BindingId(binding), [], ty),
                GoalExpression::Datum(GoalDatum::Literal(CheckedValue::Integer {
                    ty: IntegerType::I32,
                    bits: 0,
                })),
            ],
        };
        // z's integer operand is an ordinary-let alias of x's operand.
        // Only x's operand still has an affine image. Numeric term views
        // choose the alias, collected before its definition, so no term
        // view of `bnot z` introduces the absent `bnot x`.
        let x = compare(0);
        let z = compare(1);
        let w = goal_binding_place(BindingId(2), [], CheckedType::Bool);
        let negative_conjunction = GoalExpression::Operation {
            row: GoalOperation::Boolean(CheckedBooleanOperation::And),
            type_arguments: Vec::new(),
            const_arguments: Vec::new(),
            result: CheckedType::Bool,
            arguments: vec![condition_not(z), w.clone()],
        };
        let mut state = ProofFlowState::default();
        state
            .affine
            .values
            .insert(BindingId(0), AffineForm::constant(1));
        let definition = analyzer
            .reasoning()
            .intern_goal_expression(goal_binding_place(BindingId(0), [], ty));
        let event = analyzer
            .vocabulary
            .derivations
            .event(FlowEventKind::LetOrigin, None);
        let proof = analyzer
            .vocabulary
            .derivations
            .intern(DerivationNode::LetOrigin {
                binding: BindingId(1),
                value: definition,
                event,
            });
        state.facts.goal_origins.insert(
            BindingId(1),
            GoalOrigin {
                goal: definition,
                proof,
            },
        );
        let conjunction = analyzer
            .reasoning()
            .intern_goal_expression(negative_conjunction);
        let w_goal = analyzer.reasoning().intern_goal_expression(w);
        let x_goal = analyzer.reasoning().intern_goal_expression(x.clone());
        let event = analyzer
            .vocabulary
            .derivations
            .event(FlowEventKind::S1, None);
        for (goal, sign) in [
            (conjunction, GoalSign::Negative),
            (w_goal, GoalSign::Positive),
        ] {
            state.facts.establish_goal(
                goal,
                sign,
                &analyzer.vocabulary.goals,
                &mut analyzer.vocabulary.derivations,
                event,
            );
        }
        let context = ProofContext::new(&state.facts, &state.affine);
        // Check the class guard independently of the outer guard that also
        // rejects a contradictory enlarged view.
        assert!(
            analyzer
                .reasoning()
                .try_condition_origin_view(context, &condition_not(x.clone()))
                .is_none()
        );
        let expected = analyzer.reasoning().prove(
            context,
            ProofGoal::Signed {
                expression: &x,
                affine: None,
            },
        );
        assert_eq!(expected.disposition, ProofDisposition::Unknown);
        let mut views = HashMap::new();
        let actual = analyzer
            .reasoning()
            .prove_condition_origin(context, x_goal, true, &mut views);
        assert_eq!(actual.disposition, expected.disposition);
        assert_eq!(actual.route, expected.route);
        assert_eq!(actual.derivation, expected.derivation);
        assert!(views.is_empty(), "the old bnot z member prohibits sharing");

        // Demonstrate the fault, rather than merely checking the guard:
        // +bnot x is affine, transports to bnot z, and contradicts the
        // entering -band(bnot z,w) together with +w.
        let wrong = analyzer
            .reasoning()
            .origin_query_view(context, Some(&condition_not(x.clone())));
        let closed = close(
            &wrong,
            &analyzer.vocabulary.terms,
            &analyzer.vocabulary.goals,
            &mut analyzer.vocabulary.derivations,
        );
        assert!(
            closed.contradictory(),
            "unrestricted sharing would decide True"
        );
        let wrong_answer = analyzer.reasoning().prove(
            ProofContext {
                facts: &wrong,
                affine: &state.affine,
                closed: None,
                origin_view: OriginView::Prepared,
            },
            ProofGoal::Signed {
                expression: &x,
                affine: None,
            },
        );
        assert_eq!(wrong_answer.disposition, ProofDisposition::Proved);
        assert_eq!(wrong_answer.route, Some(ProofRoute::Contradiction));

        // True fails on x; False fails on w. The complete judgment admits
        // the condition, whereas using the contradictory view for True
        // would discharge both positive origins and reject it.
        analyzer.judging().judge_condition(
            &crate::NodePath {
                components: Vec::new(),
            },
            &ArmFacts {
                goals: vec![x_goal, w_goal],
                ..ArmFacts::default()
            },
            &state,
        );
        assert_eq!(analyzer.output.conditions.last().unwrap().decided, None);
    });
}

#[test]
fn condition_new_negation_class_keeps_dispositions_and_selected_parents() {
    use crate::semantic::entailment::state::GoalOrigin;

    with_analyzer(|analyzer| {
        let x = goal_binding_place(BindingId(0), [], CheckedType::Bool);
        let y = goal_binding_place(BindingId(1), [], CheckedType::Bool);
        let x_goal = analyzer.reasoning().intern_goal_expression(x.clone());
        let y_goal = analyzer.reasoning().intern_goal_expression(y);
        let event = analyzer
            .vocabulary
            .derivations
            .event(FlowEventKind::LetOrigin, None);
        let proof = analyzer
            .vocabulary
            .derivations
            .intern(DerivationNode::LetOrigin {
                binding: BindingId(0),
                value: y_goal,
                event,
            });
        let mut facts = FactState::new();
        facts.goal_origins.insert(
            BindingId(0),
            GoalOrigin {
                goal: y_goal,
                proof,
            },
        );
        let affine = AffineFlowState::default();
        // Unknown under both truths exercises actual reuse on False; adding
        // +y exercises the retained origin-transport parent on True.
        for established in [false, true] {
            if established {
                let event = analyzer
                    .vocabulary
                    .derivations
                    .event(FlowEventKind::S1, None);
                facts.establish_goal(
                    y_goal,
                    GoalSign::Positive,
                    &analyzer.vocabulary.goals,
                    &mut analyzer.vocabulary.derivations,
                    event,
                );
            }
            let context = ProofContext::new(&facts, &affine);
            let mut views = HashMap::new();
            for truth in [true, false] {
                let expression = if truth {
                    x.clone()
                } else {
                    condition_not(x.clone())
                };
                let expected = analyzer.reasoning().prove(
                    context,
                    ProofGoal::Signed {
                        expression: &expression,
                        affine: None,
                    },
                );
                let actual = analyzer
                    .reasoning()
                    .prove_condition_origin(context, x_goal, truth, &mut views);
                assert_eq!(actual.disposition, expected.disposition);
                assert_eq!(actual.route, expected.route);
                assert_eq!(actual.derivation, expected.derivation);
                assert!(
                    views.contains_key(&x_goal),
                    "a new negation class is shared"
                );
            }
        }
    });
}

#[test]
fn condition_new_negation_class_rejects_a_changed_contradiction_parent() {
    use crate::semantic::entailment::state::GoalOrigin;

    with_integer_parameters(&[IntegerType::I32; 2], |analyzer| {
        let ty = CheckedType::Integer(IntegerType::I32);
        let literal = |bits| {
            GoalExpression::Datum(GoalDatum::Literal(CheckedValue::Integer {
                ty: IntegerType::I32,
                bits,
            }))
        };
        let x_value = goal_binding_place(BindingId(0), [], ty);
        let z_value = goal_binding_place(BindingId(1), [], ty);
        let doubled = GoalExpression::Operation {
            row: GoalOperation::Integer {
                operation: CheckedIntegerOperation::MultiplyExact,
                operand_type: ty,
            },
            type_arguments: Vec::new(),
            const_arguments: Vec::new(),
            result: ty,
            arguments: vec![literal(2), x_value.clone()],
        };
        let x = GoalExpression::Operation {
            row: GoalOperation::Integer {
                operation: CheckedIntegerOperation::LessEqual,
                operand_type: ty,
            },
            type_arguments: Vec::new(),
            const_arguments: Vec::new(),
            result: CheckedType::Bool,
            arguments: vec![doubled, literal(0)],
        };
        let mut state = ProofFlowState::default();
        state
            .affine
            .values
            .insert(BindingId(0), AffineForm::constant(1));
        let definition = analyzer.reasoning().intern_goal_expression(x_value);
        let event = analyzer
            .vocabulary
            .derivations
            .event(FlowEventKind::LetOrigin, None);
        let proof = analyzer
            .vocabulary
            .derivations
            .intern(DerivationNode::LetOrigin {
                binding: BindingId(1),
                value: definition,
                event,
            });
        state.facts.goal_origins.insert(
            BindingId(1),
            GoalOrigin {
                goal: definition,
                proof,
            },
        );
        let z = analyzer.reasoning().goal_side(&z_value).unwrap().0;
        cache_bound(analyzer, &mut state.facts, z, ZERO, 0);
        let x_goal = analyzer.reasoning().intern_goal_expression(x.clone());
        assert!(
            analyzer.vocabulary.goals.projection(x_goal).is_none(),
            "coefficient two excludes the ordinary L0 projection"
        );
        let target = analyzer
            .reasoning()
            .affine_goal_ordering_target(&x, &state.affine)
            .unwrap();
        let context = ProofContext::new(&state.facts, &state.affine);
        let ordinary = analyzer.reasoning().prove(
            ProofContext {
                origin_view: OriginView::Ordinary,
                ..context
            },
            ProofGoal::Signed {
                expression: &x,
                affine: Some(&target),
            },
        );
        assert_eq!(ordinary.disposition, ProofDisposition::Unknown);

        // The origin equality supplies x <= 0. Its affine image is the false
        // constant inequality 1 <= 0, used twice to prove 2*x <= 0. That proof
        // stays a signed affine consequence: it adds no numeric contradiction.
        let original = analyzer.reasoning().origin_query_view(context, Some(&x));
        let closed = close(
            &original,
            &analyzer.vocabulary.terms,
            &analyzer.vocabulary.goals,
            &mut analyzer.vocabulary.derivations,
        );
        assert!(!closed.contradictory());
        let expected = analyzer.reasoning().prove(
            context,
            ProofGoal::Signed {
                expression: &x,
                affine: Some(&target),
            },
        );
        assert_eq!(expected.disposition, ProofDisposition::Proved);
        assert_eq!(expected.route, Some(ProofRoute::OriginTransport));

        // The new negation class has no old alias, but +bnot X is also
        // affine-provable (0 < 2). Alongside +X it makes the enlarged view
        // contradictory and would replace True's retained affine parent.
        let negated = condition_not(x.clone());
        let widened = analyzer
            .reasoning()
            .origin_query_view(context, Some(&negated));
        let widened_closed = close(
            &widened,
            &analyzer.vocabulary.terms,
            &analyzer.vocabulary.goals,
            &mut analyzer.vocabulary.derivations,
        );
        assert!(widened_closed.contradictory());
        let mut views = HashMap::new();
        let actual = analyzer
            .reasoning()
            .prove_condition_origin(context, x_goal, true, &mut views);
        assert_eq!(actual.disposition, expected.disposition);
        assert_eq!(actual.route, expected.route);
        assert_eq!(actual.derivation, expected.derivation);
        assert!(
            views.is_empty(),
            "a contradictory enlarged view cannot be shared"
        );
    });
}
