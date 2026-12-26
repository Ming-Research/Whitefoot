//! RANGE-2 goal selection uses the terms at the source site, before ordinary
//! entailment expands a live binding into its initializer's goal identity.
use std::collections::BTreeSet;

use crate::NodePath;

mod calls;

use super::super::entailment::ObligationFamily;
use super::super::model::*;
use super::super::obligations::{ObligationRecord, ObligationSubject};
use super::super::places::{PlaceMap, PlaceRoot};

pub(super) fn selected_sites<'a>(
    function: &CheckedFunction,
    functions: &'a [&'a CheckedFunction],
    nominals: &'a [CheckedNominal],
    elements: &'a [CheckedType],
) -> Selection<'a> {
    let mut selection = Selection {
        goals: BTreeSet::new(),
        requirements: BTreeSet::new(),
        functions,
        nominals,
        elements,
        places: PlaceMap::for_function(function),
        aliases: Aliases::new(),
    };
    for place in function.requirement_places.iter().flatten() {
        selection.expression(place);
    }
    selection.statements(function.body.as_deref().unwrap_or_default());
    selection
}

pub(super) struct Selection<'a> {
    goals: BTreeSet<(NodePath, GoalKind)>,
    requirements: BTreeSet<(NodePath, NodePath, Option<u32>)>,
    functions: &'a [&'a CheckedFunction],
    nominals: &'a [CheckedNominal],
    elements: &'a [CheckedType],
    places: PlaceMap,
    /// The reference payload binders whose referent is an element projection
    /// [RANGE-1]: those a `match` binds below a scrutinee that is one.
    aliases: Aliases,
}

/// Bindings whose referent `x^` is an element projection [RANGE-1].
type Aliases = BTreeSet<BindingId>;

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum GoalKind {
    Bounds,
    IntegerDomain,
    ConversionDomain,
    LoopInvariant,
    SourceProof,
}

impl Selection<'_> {
    /// Only a positively classified goal may replace its ordinary verdict.
    /// A new record kind or a site this traversal does not visit stays ordinary.
    pub(super) fn selects(&self, record: &ObligationRecord) -> bool {
        let kind = match &record.subject {
            ObligationSubject::Source {
                family,
                conjunct: 0,
            } => match family {
                ObligationFamily::Bounds => GoalKind::Bounds,
                ObligationFamily::IntegerDomain => GoalKind::IntegerDomain,
                ObligationFamily::ConversionDomain => GoalKind::ConversionDomain,
                _ => return false,
            },
            ObligationSubject::LoopInvariant { .. } => GoalKind::LoopInvariant,
            ObligationSubject::SourceProof => GoalKind::SourceProof,
            ObligationSubject::CallRequirement {
                requires_clause,
                subject,
                route: None,
                ..
            } => {
                return self.requirements.contains(&(
                    record.site.clone(),
                    requires_clause.clone(),
                    *subject,
                ));
            }
            _ => return false,
        };
        self.goals.contains(&(record.site.clone(), kind))
    }

    fn goal(&mut self, site: &NodePath, kind: GoalKind, admitted: bool) {
        if admitted {
            self.goals.insert((site.clone(), kind));
        }
    }

    fn path(&mut self, path: &[CheckedPlaceStep], mut admitted: bool, mut below_element: bool) {
        for step in path {
            if let CheckedPlaceStep::Subscript(index) = step {
                admitted &= term(&index.offset, &self.aliases);
                self.goal(&index.obligation, GoalKind::Bounds, admitted);
                admitted &= element_base(index.base_type, below_element);
                below_element = true;
            }
        }
    }

    /// A storage path below an aliasing payload binder starts below an
    /// element [RANGE-1].
    fn storage(&mut self, root: &CheckedContainerRoot) {
        let below = aliased(root.root, &self.aliases);
        self.path(&root.path, true, below);
    }

    fn element(&mut self, place: &CheckedRangeElementPlace) {
        let admitted = term(&place.offset, &self.aliases);
        self.goal(&place.obligation, GoalKind::Bounds, admitted);
        self.path(&place.path, admitted, true);
    }

    fn affine(&mut self, relation: &CheckedAffineRelation) -> bool {
        let mut admitted = true;
        for value in relation.left.postorder().chain(relation.right.postorder()) {
            if let CheckedAffineExpressionKind::Measure(measure)
            | CheckedAffineExpressionKind::Field(measure) = &value.kind
            {
                admitted &= term(measure, &self.aliases);
                self.expression(measure);
            }
        }
        admitted
    }

    fn expression(&mut self, expression: &CheckedExpression) {
        match expression {
            CheckedExpression::UserCall {
                function,
                call,
                arguments,
                formal_contract,
                requirements,
                ..
            } => {
                // Substitution erases intermediate types and formal-index
                // dependencies. Read the template with its actuals before
                // those details are lost; each requirement stays independent.
                if let Some(callee) = self.functions.get(function.0 as usize) {
                    let boundary = formal_contract
                        .as_ref()
                        .map_or(callee.requirements.as_slice(), |contract| {
                            contract.requirements.as_slice()
                        });
                    let terms = calls::Terms::new(
                        &callee.parameters,
                        arguments,
                        self.nominals,
                        self.elements,
                        &self.places,
                        &self.aliases,
                    );
                    for (template, requirement) in boundary.iter().zip(requirements) {
                        if terms.goal(&template.template.root) {
                            self.requirements.insert((
                                call.clone(),
                                requirement.requires_clause.clone(),
                                requirement.subject,
                            ));
                        }
                    }
                }
            }
            CheckedExpression::IntegerOperation {
                carrier,
                operation,
                operand_type,
                arguments,
                ..
            } if operation.is_exact() => {
                self.goal(
                    carrier,
                    GoalKind::IntegerDomain,
                    matches!(operand_type, CheckedType::Integer(_))
                        && domain(*operation, *operand_type, arguments, &self.aliases),
                );
            }
            CheckedExpression::NumericConversion {
                carrier,
                mode: CheckedConversionMode::Exact,
                source,
                destination,
                value,
                ..
            } => {
                self.goal(
                    carrier,
                    GoalKind::ConversionDomain,
                    matches!(
                        (source, destination),
                        (
                            CheckedNumericType::Integer(_),
                            CheckedNumericType::Integer(_)
                        )
                    ) && term(value, &self.aliases),
                );
            }
            CheckedExpression::ArrayIndex {
                obligation, offset, ..
            } => {
                self.goal(obligation, GoalKind::Bounds, term(offset, &self.aliases));
            }
            CheckedExpression::BufferIndex {
                root,
                obligation,
                offset,
                ..
            } => {
                let below = aliased(PlaceRoot::Binding(root.binding), &self.aliases);
                self.path(&root.path, true, below);
                self.goal(
                    obligation,
                    GoalKind::Bounds,
                    term(offset, &self.aliases) && range_path(&root.path, below, &self.aliases),
                );
                for offset in offsets(&root.path) {
                    self.expression(offset);
                }
            }
            CheckedExpression::ContainerMeasure { root, .. }
            | CheckedExpression::ReadStorage { root, .. }
            | CheckedExpression::BorrowAddressed { root, .. } => self.storage(root),
            CheckedExpression::BufferMeasure { root, .. } => {
                let below = aliased(PlaceRoot::Binding(root.binding), &self.aliases);
                self.path(&root.path, true, below);
                for offset in offsets(&root.path) {
                    self.expression(offset);
                }
            }
            CheckedExpression::BoxTake { binding, path, .. } => {
                let below = aliased(PlaceRoot::Binding(*binding), &self.aliases);
                self.path(path, true, below);
                for offset in offsets(path) {
                    self.expression(offset);
                }
            }
            CheckedExpression::RangeIndex { place, .. }
            | CheckedExpression::BorrowRangeIndex { place, .. }
            | CheckedExpression::RangeElementMeasure { place, .. } => self.element(place),
            CheckedExpression::RangeOf { source, .. } => match source {
                CheckedRangeSource::Storage(root) => self.storage(root),
                CheckedRangeSource::Element(place) => self.element(place),
                CheckedRangeSource::Range(_) => {}
            },
            CheckedExpression::BorrowSegment { root, segment, .. } => {
                match root {
                    CheckedSegmentSource::Storage(root) => self.storage(root),
                    CheckedSegmentSource::Element(place) => self.element(place),
                }
                if let CheckedSegmentSelect::One(index) | CheckedSegmentSelect::Page(index) =
                    segment
                {
                    self.goal(
                        &index.obligation,
                        GoalKind::Bounds,
                        term(&index.offset, &self.aliases)
                            && root
                                .offsets()
                                .all(|offset| source_offset_term(offset, &self.aliases)),
                    );
                }
            }
            _ => {}
        }
        for child in expression_children(expression) {
            self.expression(child);
        }
    }

    fn statements(&mut self, statements: &[CheckedStatement]) {
        for statement in statements {
            match statement {
                CheckedStatement::Let { value, .. }
                | CheckedStatement::DestructuringLet { value, .. }
                | CheckedStatement::Evaluate { value, .. }
                | CheckedStatement::DropExpression { value, .. }
                | CheckedStatement::Return { value, .. }
                | CheckedStatement::Give { value, .. } => self.expression(value),
                CheckedStatement::Set { target, value, .. } => {
                    match target {
                        CheckedSetTarget::Place(_) => {}
                        CheckedSetTarget::RangeIndex(place) => {
                            self.element(place);
                            for offset in place.offsets() {
                                self.expression(offset);
                            }
                        }
                        CheckedSetTarget::Storage(root) => {
                            self.storage(root);
                            for offset in root.offsets() {
                                self.expression(offset);
                            }
                        }
                    }
                    self.expression(value);
                }
                CheckedStatement::PropagateLet { scrutinee, .. } => self.expression(scrutinee),
                CheckedStatement::Match {
                    scrutinee, arms, ..
                }
                | CheckedStatement::ValueMatchLet {
                    scrutinee, arms, ..
                } => {
                    self.expression(scrutinee);
                    // [RANGE-1] below a scrutinee that is an element
                    // projection, each reference payload binder's referent
                    // is that projection followed by its payload step.
                    let aliasing = scrutinee_element(scrutinee, &self.aliases);
                    for arm in arms {
                        if aliasing {
                            self.aliases.extend(
                                arm.binders
                                    .iter()
                                    .filter(|binder| binder.mode.is_reference())
                                    .map(|binder| binder.binding),
                            );
                        }
                        self.statements(&arm.body);
                    }
                }
                CheckedStatement::CountedRange {
                    lower,
                    upper,
                    invariants,
                    body,
                    ..
                } => {
                    self.expression(lower);
                    self.expression(upper);
                    for invariant in invariants {
                        let admitted = self.affine(&invariant.relation);
                        self.goal(
                            &invariant.relation.node_path,
                            GoalKind::LoopInvariant,
                            admitted,
                        );
                    }
                    self.statements(body);
                }
                CheckedStatement::Loop {
                    invariants, body, ..
                } => {
                    for invariant in invariants {
                        let admitted = self.affine(&invariant.relation);
                        self.goal(
                            &invariant.relation.node_path,
                            GoalKind::LoopInvariant,
                            admitted,
                        );
                    }
                    self.statements(body);
                }
                CheckedStatement::Proof(proof) => {
                    if let Some(target) = &proof.target {
                        let admitted = self.affine(target);
                        // The obligation's site is the statement, not its target.
                        self.goal(&proof.node_path, GoalKind::SourceProof, admitted);
                    }
                    for written_use in &proof.uses {
                        if let CheckedProofUseSource::Relation(relation) = &written_use.source {
                            self.affine(relation);
                        }
                    }
                }
                CheckedStatement::Atomic {
                    targets,
                    guard,
                    body,
                    ..
                } => {
                    for target in targets
                        .iter()
                        .flat_map(crate::semantic::CheckedTarget::expressions)
                    {
                        self.expression(target);
                    }
                    if let Some(guard) = guard {
                        self.expression(guard);
                    }
                    self.statements(body);
                }
                CheckedStatement::Break { .. } | CheckedStatement::Continue { .. } => {}
            }
        }
    }
}

fn constant(value: &CheckedExpression) -> bool {
    matches!(
        value,
        CheckedExpression::Constant(CheckedValue::Integer { .. })
            | CheckedExpression::NamedConstant {
                value: CheckedValue::Integer { .. },
                ..
            }
    )
}

fn domain(
    operation: CheckedIntegerOperation,
    ty: CheckedType,
    arguments: &[CheckedExpression],
    aliases: &Aliases,
) -> bool {
    use CheckedIntegerOperation as Op;
    match (operation, arguments) {
        (Op::AddExact | Op::SubtractExact, [left, right]) => {
            term(left, aliases) && term(right, aliases)
        }
        (Op::MultiplyExact, [left, right]) => {
            term(left, aliases) && term(right, aliases) && (constant(left) || constant(right))
        }
        (Op::DivideExact | Op::RemainderExact, [left, right]) => {
            // With a constant operand the signed corner exclusion reduces
            // to a comparison or true. Two variable operands need a disjunction.
            if matches!(ty, CheckedType::Integer(ty) if !ty.signed()) {
                term(right, aliases)
            } else {
                term(left, aliases) && term(right, aliases) && (constant(left) || constant(right))
            }
        }
        (Op::NegateExact | Op::AbsoluteExact, [value]) => term(value, aliases),
        (Op::ShiftLeftExact | Op::ShiftRightExact, [_, amount]) => term(amount, aliases),
        _ => false,
    }
}

/// A direct run contributes its borrow formation to the source operands.
/// Classify the scalar offsets inside that formation, not its reference value.
fn source_offset_term(expression: &CheckedExpression, aliases: &Aliases) -> bool {
    match expression {
        CheckedExpression::BorrowSegment { root, segment, .. } => {
            root.offsets()
                .all(|offset| source_offset_term(offset, aliases))
                && segment.offset().is_none_or(|offset| term(offset, aliases))
        }
        _ => term(expression, aliases),
    }
}

/// Whether `root` is a payload binder whose referent is an element
/// projection, so that a path below it starts below an element [RANGE-1].
fn aliased(root: PlaceRoot, aliases: &Aliases) -> bool {
    matches!(root, PlaceRoot::Binding(binding) if aliases.contains(&binding))
}

/// [RANGE-1] whether a `match` scrutinee is an element projection, so that
/// each reference payload binder's referent is one too. These are the
/// scrutinee forms whose selected storage the walk names as an element: a
/// subscripted place is checked as storage or as a run element, whatever
/// collection it indexes, and the remaining `ArrayIndex` form is a named
/// const's element, which a match copies rather than borrows [OWN-13]. A
/// borrowed scrutinee `&p` matches the storage p names, so it is judged as p.
fn scrutinee_element(expression: &CheckedExpression, aliases: &Aliases) -> bool {
    match expression {
        CheckedExpression::ReadStorage { .. }
        | CheckedExpression::RangeIndex { .. }
        | CheckedExpression::DerefAddressed { .. } => element(expression, aliases),
        CheckedExpression::BorrowAddressed { root, .. } => stored_element(root, aliases),
        CheckedExpression::BorrowRangeIndex { place, .. } => run_element(place, aliases),
        CheckedExpression::ProjectValue { value, .. }
        | CheckedExpression::BoxDeref { value, .. } => scrutinee_element(value, aliases),
        _ => false,
    }
}

fn element(expression: &CheckedExpression, aliases: &Aliases) -> bool {
    match expression {
        CheckedExpression::ArrayIndex { root, offset, .. } => {
            matches!(root, CheckedArrayRoot::Binding { .. }) && term(offset, aliases)
        }
        CheckedExpression::BufferIndex { root, offset, .. } => {
            let below = aliased(PlaceRoot::Binding(root.binding), aliases);
            term(offset, aliases) && range_path(&root.path, below, aliases)
        }
        CheckedExpression::RangeIndex { place, .. } => run_element(place, aliases),
        CheckedExpression::ReadStorage { root, .. } => stored_element(root, aliases),
        CheckedExpression::DerefAddressed { binding, .. } => aliases.contains(binding),
        CheckedExpression::ProjectValue { value, .. }
        | CheckedExpression::BoxDeref { value, .. } => element(value, aliases),
        _ => false,
    }
}

fn run_element(place: &CheckedRangeElementPlace, aliases: &Aliases) -> bool {
    term(&place.offset, aliases) && range_path(&place.path, true, aliases)
}

fn stored_element(root: &CheckedContainerRoot, aliases: &Aliases) -> bool {
    matches!(root.root, PlaceRoot::Binding(_))
        && (aliased(root.root, aliases)
            || root
                .path
                .iter()
                .any(|step| matches!(step, CheckedPlaceStep::Subscript(_))))
        && range_path(&root.path, aliased(root.root, aliases), aliases)
}

/// The written RANGE-1 terms. Binding initializers are deliberately irrelevant:
/// a scalar binding is a term, and a scalar binding is not a literal coefficient.
pub(super) fn term(expression: &CheckedExpression, aliases: &Aliases) -> bool {
    if !matches!(
        expression.ty(),
        CheckedType::Integer(_) | CheckedType::GenericInt(_)
    ) {
        return false;
    }
    match expression {
        CheckedExpression::Constant(_)
        | CheckedExpression::NamedConstant { .. }
        | CheckedExpression::Binding { .. } => true,
        CheckedExpression::ArrayMeasure { measure, root, .. } => {
            *measure != CheckedMeasure::Head && matches!(root, CheckedArrayRoot::Binding { .. })
        }
        CheckedExpression::RangeMeasure { measure, .. } => *measure != CheckedMeasure::Head,
        CheckedExpression::BufferMeasure { measure, root } => {
            let below = aliased(PlaceRoot::Binding(root.binding), aliases);
            *measure != CheckedMeasure::Head && range_path(&root.path, below, aliases)
        }
        CheckedExpression::ContainerMeasure { measure, root } => {
            *measure != CheckedMeasure::Head
                && matches!(root.root, PlaceRoot::Binding(_))
                && range_path(&root.path, aliased(root.root, aliases), aliases)
        }
        CheckedExpression::RangeElementMeasure { measure, place, .. } => {
            *measure != CheckedMeasure::Head
                && term(&place.offset, aliases)
                && range_path(&place.path, true, aliases)
        }
        CheckedExpression::IntegerOperation {
            operation,
            arguments,
            ..
        } => {
            matches!(
                operation,
                CheckedIntegerOperation::AddExact
                    | CheckedIntegerOperation::SubtractExact
                    | CheckedIntegerOperation::MultiplyExact
            ) && domain(*operation, expression.ty(), arguments, aliases)
        }
        _ => element(expression, aliases),
    }
}

fn offsets(path: &[CheckedPlaceStep]) -> impl Iterator<Item = &CheckedExpression> {
    path.iter().filter_map(|step| match step {
        CheckedPlaceStep::Subscript(index) => Some(&index.offset),
        CheckedPlaceStep::Field(_)
        | CheckedPlaceStep::Payload { .. }
        | CheckedPlaceStep::BoxReferent(_)
        | CheckedPlaceStep::Measure(_) => None,
    })
}

fn element_base(ty: CheckedType, below_element: bool) -> bool {
    matches!(
        ty,
        CheckedType::Array { .. }
            | CheckedType::Buffer { .. }
            | CheckedType::Segments { .. }
            | CheckedType::Window {
                shape: WindowShape::Slots | WindowShape::Paged,
                ..
            }
    ) || (below_element
        && matches!(
            ty,
            CheckedType::Window {
                shape: WindowShape::Ring,
                ..
            }
        ))
}

fn range_path(path: &[CheckedPlaceStep], mut below_element: bool, aliases: &Aliases) -> bool {
    path.iter().all(|step| match step {
        CheckedPlaceStep::Subscript(index) => {
            let admitted =
                element_base(index.base_type, below_element) && term(&index.offset, aliases);
            below_element = true;
            admitted
        }
        CheckedPlaceStep::Field(_)
        | CheckedPlaceStep::Payload { .. }
        | CheckedPlaceStep::BoxReferent(_)
        | CheckedPlaceStep::Measure(_) => true,
    })
}

#[cfg(test)]
mod tests {
    use super::super::super::obligations::OwedIn;
    use super::*;

    fn empty_selection() -> Selection<'static> {
        Selection {
            goals: BTreeSet::new(),
            requirements: BTreeSet::new(),
            functions: &[],
            nominals: &[],
            elements: &[],
            places: PlaceMap::default(),
            aliases: Aliases::new(),
        }
    }

    #[test]
    fn unclassified_records_keep_their_ordinary_verdict() {
        let site = NodePath {
            components: vec![0],
        };
        let mut selection = empty_selection();
        let mut record = ObligationRecord {
            rule: crate::SemanticRule::Op4,
            site: site.clone(),
            owed_in: OwedIn::Body,
            subject: ObligationSubject::Source {
                family: ObligationFamily::Bounds,
                conjunct: 0,
            },
            exit: None,
        };
        // Merely belonging to a deferrable family cannot defer an unvisited site.
        assert!(!selection.selects(&record));
        selection.goal(&site, GoalKind::Bounds, false);
        assert!(!selection.selects(&record));
        selection.goal(&site, GoalKind::Bounds, true);
        assert!(selection.selects(&record));
        // Classifying one record cannot select another kind sharing its site.
        for subject in [
            ObligationSubject::Source {
                family: ObligationFamily::IntegerDomain,
                conjunct: 0,
            },
            ObligationSubject::Source {
                family: ObligationFamily::RangeFormation,
                conjunct: 0,
            },
            ObligationSubject::SourceProof,
            ObligationSubject::CallRequirement {
                callee: FunctionId(0),
                requires_clause: site.clone(),
                subject: None,
                route: None,
            },
        ] {
            record.subject = subject;
            assert!(!selection.selects(&record));
        }
    }

    #[test]
    fn box_take_and_written_premise_subscripts_are_classified() {
        let site = NodePath {
            components: vec![1],
        };
        let integer = CheckedType::Integer(IntegerType::U64);
        let row = CheckedType::Array {
            element: CheckedElement(0),
            length: CheckedConst::Value(4),
        };
        let record = ObligationRecord {
            rule: crate::SemanticRule::Op4,
            site: site.clone(),
            owed_in: OwedIn::Body,
            subject: ObligationSubject::Source {
                family: ObligationFamily::Bounds,
                conjunct: 0,
            },
            exit: None,
        };
        let path = vec![CheckedPlaceStep::Subscript(Box::new(
            CheckedPlaceSubscript {
                base_type: CheckedType::Array {
                    element: CheckedElement(1),
                    length: CheckedConst::Value(4),
                },
                element_type: row,
                offset: CheckedExpression::Binding {
                    carrier: site.clone(),
                    binding: BindingId(1),
                    ty: integer,
                    consume_root: false,
                },
                obligation: site.clone(),
                target_domain: CheckedTargetDomainObligation::ElementAddress,
                captured: super::super::super::places::CapturedValue::unknown(),
            },
        ))];
        // Indexed owned takes currently reject at WIN-3 before forming this
        // tree. Its record-bearing representation must still be classified.
        let mut selection = empty_selection();
        selection.expression(&CheckedExpression::BoxTake {
            carrier: NodePath {
                components: vec![0],
            },
            referent: row,
            binding: BindingId(0),
            path: path.clone(),
            cleanup: Vec::new(),
        });
        assert!(selection.selects(&record));

        let zero = CheckedAffineExpression {
            node_path: site.clone(),
            kind: CheckedAffineExpressionKind::Constant {
                value: 0,
                ty: IntegerType::U64,
            },
        };
        let target = CheckedAffineRelation {
            node_path: NodePath {
                components: vec![2],
            },
            left: zero.clone(),
            right: zero,
            bound: 0,
            equality: false,
        };
        let mut premise = target.clone();
        premise.left.kind =
            CheckedAffineExpressionKind::Measure(Box::new(CheckedExpression::ContainerMeasure {
                measure: CheckedMeasure::Length,
                root: CheckedContainerRoot {
                    root: PlaceRoot::Binding(BindingId(0)),
                    path,
                    ty: row,
                    proof_base: None,
                },
            }));
        let mut selection = empty_selection();
        selection.statements(&[CheckedStatement::Proof(CheckedSourceProof {
            node_path: target.node_path.clone(),
            declaration: crate::DeclarationId::from_index(0).unwrap(),
            name: "target".to_owned(),
            target: Some(target),
            uses: vec![CheckedProofUse {
                node_path: site,
                multiplicity: CheckedProofMultiplicity::Literal(1),
                source: CheckedProofUseSource::Relation(premise),
            }],
        })]);
        assert!(selection.selects(&record));
    }
}
