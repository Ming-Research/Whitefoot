//! The walk over a checked body: an expression's direct subexpressions, and
//! the types, elements and calls a whole function names.
use super::{
    CheckedBodyDisposition, CheckedContainerRoot, CheckedElement, CheckedEnumType,
    CheckedExpression, CheckedFunction, CheckedMatchType, CheckedOwnedTakeCleanup,
    CheckedPlaceStep, CheckedRangeSource, CheckedSetTarget, CheckedStatement, CheckedTargetKind,
    CheckedType, FunctionId,
};
use crate::NodePath;

/// Every direct subexpression, for uniform recursion.
pub(crate) fn expression_children(expression: &CheckedExpression) -> Vec<&CheckedExpression> {
    match expression {
        CheckedExpression::Constant(_)
        | CheckedExpression::NamedConstant { .. }
        | CheckedExpression::Binding { .. }
        | CheckedExpression::ArrayMeasure { .. }
        | CheckedExpression::BufferMeasure { .. }
        | CheckedExpression::DerefAddressed { .. }
        | CheckedExpression::Project { .. } => Vec::new(),
        CheckedExpression::RangeMeasure { root, .. } => {
            root.formation.as_deref().into_iter().collect()
        }
        CheckedExpression::BorrowAddressed { root, .. }
        | CheckedExpression::ContainerMeasure { root, .. }
        | CheckedExpression::ReadStorage { root, .. } => root.offsets().collect(),
        CheckedExpression::BorrowSegment { root, segment, .. } => {
            root.offsets().chain(segment.offset()).collect()
        }
        CheckedExpression::UserCall { arguments, .. }
        | CheckedExpression::IntegerOperation { arguments, .. }
        | CheckedExpression::FloatOperation { arguments, .. }
        | CheckedExpression::BooleanOperation { arguments, .. }
        | CheckedExpression::ValueEquality { arguments, .. } => arguments.iter().collect(),
        CheckedExpression::NumericConversion { value, .. }
        | CheckedExpression::Reinterpret { value, .. }
        | CheckedExpression::BoxDeref { value, .. }
        | CheckedExpression::ProjectValue { value, .. } => vec![value.as_ref()],
        CheckedExpression::BoxTake { .. } => Vec::new(),
        CheckedExpression::ArrayIndex { offset, .. } => vec![offset.as_ref()],
        CheckedExpression::BufferIndex { offset, .. } => vec![offset.as_ref()],
        CheckedExpression::RangeElementMeasure { place, .. } => place.offsets().collect(),
        CheckedExpression::RangeIndex { place, .. }
        | CheckedExpression::BorrowRangeIndex { place, .. } => place.offsets().collect(),
        // [REF-4] both endpoints are evaluated once where the range is
        // formed, in written order, and the source place's own offsets are
        // read with them.
        CheckedExpression::RangeOf {
            source, start, end, ..
        } => match source {
            CheckedRangeSource::Storage(root) => root
                .offsets()
                .chain([start.as_ref(), end.as_ref()])
                .collect(),
            CheckedRangeSource::Range(_) => vec![start.as_ref(), end.as_ref()],
            CheckedRangeSource::Element(place) => place
                .offsets()
                .chain([start.as_ref(), end.as_ref()])
                .collect(),
        },
        CheckedExpression::ConstructStruct { fields, .. }
        | CheckedExpression::ConstructEnum { fields, .. } => fields.iter().collect(),
    }
}

/// One call a checked body makes: its callee and the call's node path.
#[derive(Clone)]
pub(crate) struct MentionedCall {
    pub(crate) callee: FunctionId,
    pub(crate) path: NodePath,
}

/// What one checked function's own layout and body name: the type of each
/// parameter, of the result and of every value the body evaluates, binds or
/// releases, the interned elements its range places read, and every call it
/// makes. The [STOR-8] heap judgment and lowering's executable inventory read
/// the same walk.
#[derive(Default)]
pub(crate) struct FunctionMentions {
    pub(crate) types: Vec<CheckedType>,
    pub(crate) elements: Vec<CheckedElement>,
    pub(crate) calls: Vec<MentionedCall>,
}

impl FunctionMentions {
    pub(crate) fn collect(function: &CheckedFunction) -> Self {
        let mut dependencies = Self::default();
        dependencies.types.push(function.result);
        dependencies.elements.extend(function.prelude_element);
        dependencies
            .types
            .extend(function.parameters.iter().map(|parameter| parameter.ty));
        if matches!(function.body_disposition, CheckedBodyDisposition::Inhabited) {
            dependencies.statements(function.body.as_deref().unwrap_or_default());
        }
        dependencies
    }

    fn statements(&mut self, statements: &[CheckedStatement]) {
        for statement in statements {
            match statement {
                CheckedStatement::Let { value, .. }
                | CheckedStatement::Evaluate { value, .. }
                | CheckedStatement::DropExpression { value, .. } => self.expression(value),
                CheckedStatement::DestructuringLet {
                    bindings,
                    nominal,
                    value,
                    ..
                } => {
                    self.types.push(CheckedType::Nominal(*nominal));
                    self.types.extend(bindings.iter().map(|(_, ty, _)| *ty));
                    self.expression(value);
                }
                CheckedStatement::PropagateLet {
                    scrutinee,
                    result_nominal,
                    return_nominal,
                    ok_type,
                    error_type,
                    error_drops,
                    ..
                } => {
                    self.types.extend([
                        CheckedType::Nominal(*result_nominal),
                        CheckedType::Nominal(*return_nominal),
                        *ok_type,
                        *error_type,
                    ]);
                    self.types.extend(error_drops.iter().map(|drop| drop.ty));
                    self.expression(scrutinee);
                }
                CheckedStatement::Set { target, value, .. } => {
                    self.target(target);
                    self.expression(value);
                }
                CheckedStatement::Proof(_) => {}
                CheckedStatement::Return { value, drops, .. }
                | CheckedStatement::Give { value, drops, .. } => {
                    self.expression(value);
                    self.types.extend(drops.iter().map(|drop| drop.ty));
                }
                CheckedStatement::Match {
                    scrutinee,
                    match_type,
                    arms,
                    ..
                }
                | CheckedStatement::ValueMatchLet {
                    scrutinee,
                    match_type,
                    arms,
                    ..
                } => {
                    if let CheckedStatement::ValueMatchLet {
                        result_type,
                        result_range_element,
                        ..
                    } = statement
                    {
                        self.types.push(*result_type);
                        self.elements.extend(result_range_element.iter().copied());
                    }
                    match match_type {
                        CheckedMatchType::Enum(CheckedEnumType::Nominal(nominal)) => {
                            self.types.push(CheckedType::Nominal(*nominal));
                        }
                        CheckedMatchType::Integer(ty) => self.types.push(*ty),
                        CheckedMatchType::Enum(CheckedEnumType::Bool) => {}
                    }
                    self.expression(scrutinee);
                    for arm in arms {
                        self.types
                            .extend(arm.binders.iter().map(|binder| binder.ty));
                        self.types.extend(arm.covered.iter().map(|drop| drop.ty));
                        self.types
                            .extend(arm.fallthrough_drops.iter().map(|drop| drop.ty));
                        self.statements(&arm.body);
                    }
                }
                CheckedStatement::Loop {
                    body,
                    backedge_drops,
                    ..
                }
                | CheckedStatement::CountedRange {
                    body,
                    backedge_drops,
                    ..
                } => {
                    if let CheckedStatement::CountedRange { lower, upper, .. } = statement {
                        self.expression(lower);
                        self.expression(upper);
                    }
                    self.types.extend(backedge_drops.iter().map(|drop| drop.ty));
                    self.statements(body);
                }
                CheckedStatement::Break { drops, .. }
                | CheckedStatement::Continue { drops, .. } => {
                    self.types.extend(drops.iter().map(|drop| drop.ty));
                }
                CheckedStatement::Atomic {
                    targets,
                    guard,
                    body,
                    fallthrough_drops,
                    ..
                } => {
                    self.types.extend(targets.iter().map(|t| t.state));
                    // A key-set target builds an Entries descriptor when it
                    // acquires the map, even if only erased proofs name it.
                    self.types.extend(targets.iter().filter_map(|target| {
                        matches!(target.kind, CheckedTargetKind::MapSet(_))
                            .then_some(target.referent)
                    }));
                    for key in targets
                        .iter()
                        .flat_map(crate::semantic::CheckedTarget::expressions)
                    {
                        self.expression(key);
                    }
                    if let Some(guard) = guard {
                        self.expression(guard);
                    }
                    self.types
                        .extend(fallthrough_drops.iter().map(|drop| drop.ty));
                    self.statements(body);
                }
            }
        }
    }

    fn expression(&mut self, expression: &CheckedExpression) {
        self.types.push(expression.ty());
        match expression {
            CheckedExpression::UserCall {
                function,
                call,
                goal_regions,
                ..
            } => {
                debug_assert!(
                    goal_regions.is_empty(),
                    "[STOR-8] no call carries a region argument"
                );
                self.calls.push(MentionedCall {
                    callee: *function,
                    path: call.clone(),
                });
            }
            CheckedExpression::BoxDeref { nominal, .. }
            | CheckedExpression::ProjectValue { nominal, .. } => {
                self.types.push(CheckedType::Nominal(*nominal));
            }
            CheckedExpression::BoxTake { path, cleanup, .. } => {
                self.steps(path);
                for action in cleanup {
                    match action {
                        CheckedOwnedTakeCleanup::Drop { path, ty } => {
                            self.types.push(*ty);
                            self.steps(path);
                        }
                        CheckedOwnedTakeCleanup::BoxShell {
                            path,
                            nominal,
                            content,
                        } => {
                            self.types
                                .extend([CheckedType::Nominal(*nominal), content.referent()]);
                            self.steps(path);
                        }
                    }
                }
            }
            CheckedExpression::Project { residual_drops, .. } => {
                self.types.extend(residual_drops.iter().map(|drop| drop.ty));
            }
            CheckedExpression::ContainerMeasure { root, .. }
            | CheckedExpression::ReadStorage { root, .. }
            | CheckedExpression::BorrowAddressed { root, .. } => self.root_types(root),
            CheckedExpression::BorrowRangeIndex { place, .. }
            | CheckedExpression::RangeIndex { place, .. } => {
                self.types.push(place.root.element_type);
                self.steps(&place.path);
            }
            CheckedExpression::RangeElementMeasure { place, .. } => {
                self.types.push(place.root.element_type);
                self.types.push(place.ty);
                self.steps(&place.path);
            }
            _ => {}
        }
        for child in expression_children(expression) {
            self.expression(child);
        }
    }

    fn target(&mut self, target: &CheckedSetTarget) {
        self.types.push(target.ty());
        match target {
            CheckedSetTarget::Place(_) => {}
            CheckedSetTarget::RangeIndex(target) => {
                self.types.push(target.root.element_type);
                for offset in target.offsets() {
                    self.expression(offset);
                }
                self.steps(&target.path);
            }
            CheckedSetTarget::Storage(root) => {
                self.root_types(root);
                for offset in root.offsets() {
                    self.expression(offset);
                }
            }
        }
    }

    fn root_types(&mut self, root: &CheckedContainerRoot) {
        self.types.push(root.ty);
        self.steps(&root.path);
    }

    fn steps(&mut self, steps: &[CheckedPlaceStep]) {
        for step in steps {
            match step {
                CheckedPlaceStep::Field(_) | CheckedPlaceStep::Measure(_) => {}
                CheckedPlaceStep::Payload { nominal, .. } => {
                    self.types.push(CheckedType::Nominal(*nominal));
                }
                CheckedPlaceStep::BoxReferent(nominal) => {
                    self.types.push(CheckedType::Nominal(*nominal));
                }
                CheckedPlaceStep::Subscript(subscript) => {
                    self.types
                        .extend([subscript.base_type, subscript.element_type]);
                    self.expression(&subscript.offset);
                }
            }
        }
    }
}
