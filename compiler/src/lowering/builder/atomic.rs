//! The bindings an atomic statement's guard and body reach, which the
//! rewrite's atomic expansion groups and takes, and the builder's map-table
//! and record helpers.
use super::IrBuilder;
use crate::semantic::{
    BindingId, CheckedArrayRoot, CheckedContainerRoot, CheckedExpression, CheckedPlaceStep,
    CheckedRangeElementPlace, CheckedRangeSource, CheckedSetTarget, CheckedStatement,
};
use crate::{IrNominalId, IrNominalKind, IrShared, IrType};
#[derive(Clone, Copy)]
pub(in crate::lowering) struct Root {
    pub(in crate::lowering) binding: BindingId,
}
impl Root {
    fn whole(binding: BindingId) -> Self {
        Self { binding }
    }
    fn path(binding: BindingId, _steps: &[CheckedPlaceStep]) -> Self {
        Self { binding }
    }
}
impl IrBuilder<'_> {
    pub(super) fn table_nominal(&self, ty: IrType) -> Option<IrNominalId> {
        let IrType::Nominal(nominal) = ty else {
            return None;
        };
        matches!(
            self.nominals[nominal.index()].kind,
            IrNominalKind::Shared {
                shape: IrShared::Map { .. },
                ..
            }
        )
        .then_some(nominal)
    }
}
/// The bindings the statements of a block, nested blocks included, reach
/// through their executable uses: the roots an atomic block may take lazily.
pub(in crate::lowering) fn block_bindings(statements: &[CheckedStatement], roots: &mut Vec<Root>) {
    for statement in statements {
        statement_bindings(statement, roots);
        match statement {
            CheckedStatement::Loop { body, .. }
            | CheckedStatement::CountedRange { body, .. } => block_bindings(body, roots),
            CheckedStatement::Match { arms, .. }
            | CheckedStatement::ValueMatchLet { arms, .. } => {
                for arm in arms {
                    block_bindings(&arm.body, roots);
                }
            }
            CheckedStatement::Let { .. }
            | CheckedStatement::DestructuringLet { .. }
            | CheckedStatement::PropagateLet { .. }
            | CheckedStatement::Evaluate { .. }
            | CheckedStatement::DropExpression { .. }
            | CheckedStatement::Set { .. }
            | CheckedStatement::Proof(_)
            | CheckedStatement::Return { .. }
            | CheckedStatement::Give { .. }
            | CheckedStatement::Break { .. }
            | CheckedStatement::Continue { .. }
            | CheckedStatement::Atomic { .. } => {}
        }
    }
}
/// The places a statement's own expressions reach, not those of the blocks
/// it holds.
pub(in crate::lowering) fn statement_bindings(statement: &CheckedStatement, roots: &mut Vec<Root>) {
    match statement {
        CheckedStatement::Let { value, .. }
        | CheckedStatement::DestructuringLet { value, .. }
        | CheckedStatement::Evaluate { value, .. }
        | CheckedStatement::DropExpression { value, .. }
        | CheckedStatement::Return { value, .. }
        | CheckedStatement::Give { value, .. } => expression_bindings(value, roots),
        CheckedStatement::PropagateLet { scrutinee, .. }
        | CheckedStatement::Match { scrutinee, .. }
        | CheckedStatement::ValueMatchLet { scrutinee, .. } => {
            expression_bindings(scrutinee, roots)
        }
        CheckedStatement::Set { target, value, .. } => {
            match target {
                CheckedSetTarget::Place(place) => roots.push(Root {
                    binding: place.binding,
                }),
                CheckedSetTarget::RangeIndex(place) => element_roots(place, roots),
                CheckedSetTarget::Storage(root) => container_roots(root, roots),
            }
            expression_bindings(value, roots);
        }
        CheckedStatement::CountedRange { lower, upper, .. } => {
            expression_bindings(lower, roots);
            expression_bindings(upper, roots);
        }
        CheckedStatement::Loop { .. }
        | CheckedStatement::Proof(_)
        | CheckedStatement::Break { .. }
        | CheckedStatement::Continue { .. }
        | CheckedStatement::Atomic { .. } => {}
    }
}

pub(in crate::lowering) fn expression_bindings(expression: &CheckedExpression, roots: &mut Vec<Root>) {
    match expression {
        CheckedExpression::Constant(_) | CheckedExpression::NamedConstant { .. } => {}
        CheckedExpression::Binding { binding, .. }
        | CheckedExpression::DerefAddressed { binding, .. } => roots.push(Root::whole(*binding)),
        CheckedExpression::Project { binding, .. } => roots.push(Root { binding: *binding }),
        CheckedExpression::BoxTake { binding, path, .. } => {
            roots.push(Root::path(*binding, path));
            steps_roots(path, roots);
        }
        CheckedExpression::UserCall { arguments, .. }
        | CheckedExpression::IntegerOperation { arguments, .. }
        | CheckedExpression::FloatOperation { arguments, .. }
        | CheckedExpression::BooleanOperation { arguments, .. }
        | CheckedExpression::ValueEquality { arguments, .. }
        | CheckedExpression::ConstructStruct {
            fields: arguments, ..
        }
        | CheckedExpression::ConstructEnum {
            fields: arguments, ..
        } => {
            for argument in arguments {
                expression_bindings(argument, roots);
            }
        }
        // A field read through a reference, `s^.f.g`, reaches the place at
        // that path and not the whole referent.
        CheckedExpression::ProjectValue { value, .. } => match projected_root(expression) {
            Some((binding, _fields)) => roots.push(Root { binding }),
            None => expression_bindings(value, roots),
        },
        CheckedExpression::NumericConversion { value, .. }
        | CheckedExpression::Reinterpret { value, .. }
        | CheckedExpression::BoxDeref { value, .. } => expression_bindings(value, roots),
        CheckedExpression::ArrayMeasure { root, .. } => array_roots(root, roots),
        CheckedExpression::ArrayIndex { root, offset, .. } => {
            array_roots(root, roots);
            expression_bindings(offset, roots);
        }
        CheckedExpression::BufferMeasure { root, .. } => {
            roots.push(Root::path(root.binding, &root.path));
            steps_roots(&root.path, roots);
        }
        CheckedExpression::BufferIndex { root, offset, .. } => {
            roots.push(Root::path(root.binding, &root.path));
            steps_roots(&root.path, roots);
            expression_bindings(offset, roots);
        }
        CheckedExpression::RangeOf {
            source, start, end, ..
        } => {
            match source {
                CheckedRangeSource::Storage(root) => container_roots(root, roots),
                CheckedRangeSource::Range(root) => roots.push(Root::whole(root.binding)),
                CheckedRangeSource::Element(place) => element_roots(place, roots),
            }
            expression_bindings(start, roots);
            expression_bindings(end, roots);
        }
        CheckedExpression::RangeMeasure { root, .. } => {
            if let Some(formation) = root.formation.as_deref() {
                expression_bindings(formation, roots);
            } else {
                roots.push(Root::whole(root.binding));
            }
        }
        CheckedExpression::RangeElementMeasure { place, .. }
        | CheckedExpression::RangeIndex { place, .. }
        | CheckedExpression::BorrowRangeIndex { place, .. } => element_roots(place, roots),
        CheckedExpression::ContainerMeasure { root, .. }
        | CheckedExpression::ReadStorage { root, .. }
        | CheckedExpression::BorrowAddressed { root, .. } => container_roots(root, roots),
        CheckedExpression::BorrowSegment { root, segment, .. } => {
            match root {
                crate::semantic::CheckedSegmentSource::Storage(root) => {
                    container_roots(root, roots)
                }
                crate::semantic::CheckedSegmentSource::Element(place) => {
                    element_roots(place, roots)
                }
            }
            if let Some(offset) = segment.offset() {
                expression_bindings(offset, roots);
            }
        }
    }
}

/// The binding and the path of fields a chain of field reads through a
/// reference's referent selects, `s^.f.g`.
fn projected_root(expression: &CheckedExpression) -> Option<(BindingId, Vec<u32>)> {
    match expression {
        CheckedExpression::DerefAddressed { binding, .. } => Some((*binding, Vec::new())),
        CheckedExpression::ProjectValue { value, field, .. } => {
            let (binding, mut fields) = projected_root(value)?;
            fields.push(*field);
            Some((binding, fields))
        }
        _ => None,
    }
}

fn container_roots(root: &CheckedContainerRoot, roots: &mut Vec<Root>) {
    if let Some(binding) = root.binding() {
        roots.push(Root::path(binding, &root.path));
    }
    steps_roots(&root.path, roots);
}

fn element_roots(place: &CheckedRangeElementPlace, roots: &mut Vec<Root>) {
    if let Some(formation) = place.root.formation.as_deref() {
        expression_bindings(formation, roots);
    } else {
        roots.push(Root::whole(place.root.binding));
    }
    expression_bindings(&place.offset, roots);
    steps_roots(&place.path, roots);
}

fn array_roots(root: &CheckedArrayRoot, roots: &mut Vec<Root>) {
    if let CheckedArrayRoot::Binding { binding, .. } = root {
        roots.push(Root { binding: *binding });
    }
}

fn steps_roots(steps: &[CheckedPlaceStep], roots: &mut Vec<Root>) {
    for step in steps {
        if let CheckedPlaceStep::Subscript(subscript) = step {
            expression_bindings(&subscript.offset, roots);
        }
    }
}
