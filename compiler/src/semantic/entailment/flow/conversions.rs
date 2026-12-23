//! OP-6 domain normalization. All queries use the ordinary signed-goal and
//! numeric proof entry; constant answers inspect exact source bits.

use super::*;
use crate::semantic::constant_conversion::constant_domain;

fn domain_parts(
    expression: &GoalExpression,
) -> Option<(CheckedNumericType, CheckedNumericType, &GoalExpression)> {
    let GoalExpression::Operation {
        row:
            GoalOperation::NumericConversion {
                mode: CheckedConversionMode::Defined,
                source,
                destination,
            },
        arguments,
        result: CheckedType::Bool,
        ..
    } = expression
    else {
        return None;
    };
    let [operand] = arguments.as_slice() else {
        return None;
    };
    Some((*source, *destination, operand))
}

/// The initial automatic range family is sufficient in both cases. The
/// integer-to-integer interval is the exact mathematical domain, but this
/// release deliberately derives its negative only from a signed goal or an
/// exact constant answer, just like the other conversion rows.
fn domain_interval(
    source: CheckedNumericType,
    destination: CheckedNumericType,
) -> Option<(i128, i128)> {
    let CheckedNumericType::Integer(_) = source else {
        return None;
    };
    match destination {
        CheckedNumericType::Integer(integer) => Some(type_range(integer)),
        CheckedNumericType::Float(float) => {
            let precision = match float {
                FloatType::F32 => 24,
                FloatType::F64 => 53,
            };
            let limit = 1_i128 << precision;
            Some((-limit, limit))
        }
        CheckedNumericType::GenericInteger(_) | CheckedNumericType::GenericFloat(_) => None,
    }
}

fn bound_components(operand: Option<TermId>, minimum: i128, maximum: i128) -> Vec<BoundsRequest> {
    vec![
        BoundsRequest {
            left: operand,
            right: ZERO,
            bound: maximum,
            distinct: false,
        },
        BoundsRequest {
            left: operand.map(|_| ZERO),
            right: operand.unwrap_or(ZERO),
            bound: -minimum,
            distinct: false,
        },
    ]
}

impl Reasoning<'_, '_, '_> {
    pub(super) fn conversion_goal_normalization(
        &mut self,
        expression: &GoalExpression,
    ) -> Option<GoalNormalization> {
        let (source, destination, operand) = domain_parts(expression)?;
        let constant = if source.converts_totally_to(destination) {
            Some(true)
        } else {
            self.input
                .conversion_goal_constant(operand)
                .and_then(|value| constant_domain(source, destination, value))
        };
        if let Some(defined) = constant {
            return Some(GoalNormalization::conjunction(vec![Some(
                Relation::Bound {
                    left: ZERO,
                    right: ZERO,
                    bound: if defined { 0 } else { -1 },
                },
            )]));
        }
        let (minimum, maximum) = domain_interval(source, destination)?;
        let operand = self.goal_operand(operand);
        Some(GoalNormalization::sufficient_conjunction(
            bound_components(operand, minimum, maximum)
                .iter()
                .map(request_relation)
                .collect(),
        ))
    }
}

impl Input<'_, '_> {
    fn conversion_goal_constant<'a>(
        &'a self,
        operand: &'a GoalExpression,
    ) -> Option<&'a CheckedValue> {
        match operand {
            GoalExpression::Datum(GoalDatum::Literal(value)) => Some(value),
            GoalExpression::Datum(GoalDatum::NamedConst {
                declaration,
                projections,
                ty,
                ..
            }) if projections.is_empty() => {
                let value = &self.context.constant(*declaration)?.value;
                (value.ty() == *ty).then_some(value)
            }
            _ => None,
        }
    }
}

impl Judging<'_, '_, '_> {
    pub(super) fn judge_conversion_domain_obligation(
        &mut self,
        source: CheckedNumericType,
        destination: CheckedNumericType,
        operand: &CheckedExpression,
        site: &crate::NodePath,
        state: &mut ProofFlowState,
    ) {
        let canonical = GoalExpression::Operation {
            row: GoalOperation::NumericConversion {
                mode: CheckedConversionMode::Defined,
                source,
                destination,
            },
            type_arguments: vec![source.ty(), destination.ty()],
            const_arguments: Vec::new(),
            result: CheckedType::Bool,
            arguments: vec![self.reasoning().obligation_goal_operand(
                site,
                0,
                operand,
                &state.facts,
            )],
        };
        let operand_term = self
            .reasoning()
            .measure_operand(operand)
            .or_else(|| self.reasoning().read_operand(operand));
        let components = domain_interval(source, destination)
            .map_or_else(Vec::new, |(minimum, maximum)| {
                bound_components(operand_term, minimum, maximum)
            });
        let candidate_atom_start = self.vocabulary.affine_atoms.len();
        let mut prepared = state.affine.clone();
        let image = self
            .reasoning()
            .affine_pre_domain_form(operand, &mut prepared);
        let outcome = self.reasoning().prove(
            ProofContext::new(&state.facts, &prepared),
            ProofGoal::ConversionDomain {
                canonical: &canonical,
                operand: operand_term,
                image: image.as_ref(),
            },
        );
        if outcome.route == Some(ProofRoute::Affine) || outcome.route.is_none() {
            state.affine = prepared;
        } else {
            self.vocabulary.discard_atoms_from(candidate_atom_start);
        }
        let discharged = outcome.disposition == ProofDisposition::Proved;
        if let Some(root) = outcome.derivation {
            let ordinal =
                u32::try_from(self.output.obligations.len()).expect("obligation ordinal fits u32");
            self.vocabulary.derivations.add_root(
                DerivationRootKind::ConversionDomainObligation(ordinal),
                root,
            );
        }
        let residual = (!discharged).then(|| self.input.render_concrete_goal(&canonical));
        self.output.obligations.push(ObligationOutcome {
            node_path: site.clone(),
            family: ObligationFamily::ConversionDomain,
            conjunct: 0,
            canonical_goal: Some(canonical),
            components,
            discharged,
            refuted: outcome.disposition == ProofDisposition::Refuted,
            contradictory: outcome.route == Some(ProofRoute::Contradiction),
            residual,
            overlap_targets: None,
            derivation: outcome.derivation,
            affine_index_maps: Vec::new(),
            range_partitions: Vec::new(),
            written_before: state.written_before(discharged),
            killed_by: Vec::new(),
            lost_header: None,
            selected_return: None,
        });
    }
}

impl Reasoning<'_, '_, '_> {
    pub(super) fn prove_conversion_domain(
        &mut self,
        context: ProofContext<'_>,
        canonical: &GoalExpression,
        operand: Option<TermId>,
        image: Option<&AffineForm>,
    ) -> ProofResult {
        let finite = self.prove_signed(context, canonical, None);
        if finite.disposition != ProofDisposition::Unknown {
            return finite;
        }
        let (source, destination, _) = domain_parts(canonical).expect("conversion domain goal");
        let canonical = self.intern_goal_expression(canonical.clone());
        let derivation = domain_interval(source, destination).and_then(|interval| {
            self.conversion_bound_proof(context, canonical, operand, image, interval)
        });
        ProofResult {
            disposition: if derivation.is_some() {
                ProofDisposition::Proved
            } else {
                ProofDisposition::Unknown
            },
            route: derivation.map(|_| ProofRoute::Affine),
            derivation,
            product_interval: None,
        }
    }

    /// FN-8, including conversion leaves in a Boolean requirement, reads
    /// exactly the same upper/lower normalization as a bare conversion.
    pub(super) fn conversion_goal_bound_proof(
        &mut self,
        context: ProofContext<'_>,
        expression: &GoalExpression,
        goal: GoalId,
    ) -> Option<DerivationId> {
        let (source, destination, operand) = domain_parts(expression)?;
        let interval = domain_interval(source, destination)?;
        let term = self.goal_operand(operand);
        let image = self.affine_goal_value(operand, context.affine);
        self.conversion_bound_proof(context, goal, term, image.as_ref(), interval)
    }

    fn conversion_bound_proof(
        &mut self,
        context: ProofContext<'_>,
        goal: GoalId,
        operand: Option<TermId>,
        image: Option<&AffineForm>,
        (minimum, maximum): (i128, i128),
    ) -> Option<DerivationId> {
        let closed = context.close(
            &self.vocabulary.terms,
            &self.vocabulary.goals,
            &mut self.vocabulary.derivations,
        );
        let components = bound_components(operand, minimum, maximum);
        let affine = image.and_then(|value| {
            Some([
                affine_less_equal(value, &AffineForm::constant(maximum))?,
                affine_less_equal(&AffineForm::constant(minimum), value)?,
            ])
        });
        let mut parents = Vec::with_capacity(2);
        let maximum_term = self.vocabulary.terms.intern(TermKind::Constant(maximum));
        for (ordinal, request) in components.iter().enumerate() {
            if let Some(parent) = request_relation(request).and_then(|relation| {
                closed.relation_proof(&relation, &mut self.vocabulary.derivations)
            }) {
                parents.push(parent);
                continue;
            }
            let target = &affine.as_ref()?[ordinal];
            let right = if ordinal == 0 {
                Some(maximum_term)
            } else {
                operand
            };
            let proof = self.numeric_affine_proof(target, right, context)?;
            parents.push(
                self.vocabulary
                    .derivations
                    .intern(DerivationNode::AffineConsequence {
                        relation: None,
                        premises: proof.premises.into_boxed_slice(),
                        parents: proof.parents,
                    }),
            );
        }
        Some(
            self.vocabulary
                .derivations
                .intern(DerivationNode::ConversionDomain { goal, parents }),
        )
    }
}
