//! The shapes of the checked body that the loop split and the storage ends
//! are read from, and the active checker's permission while it lasts: calls,
//! conditional calls, the places expressions name, and the combining updates
//! [PAR-2] admits. Each is read off the checked tree; none asks for a proof.

use super::{LoopCombine, PlaceMap};
use crate::NodePath;
use crate::semantic::model::{
    BindingId, CheckedArrayRoot, CheckedBooleanOperation, CheckedContainerRoot, CheckedEffects,
    CheckedExpression, CheckedIntegerOperation, CheckedPlaceStep, CheckedStatePath,
    CheckedStatement, CheckedType, FunctionId, expression_children,
};
use crate::semantic::places::{
    CapturedRange, CapturedValue, PlaceRoot, PlaceStep, ResolvedPlace, named_place,
};

/// One call occurrence, reduced to what the [EFF-5] substitution reads.
pub(in crate::semantic) struct CallProjection<'check> {
    pub(in crate::semantic) formal_effects: Option<&'check CheckedEffects>,
    pub(in crate::semantic) call: &'check NodePath,
    pub(in crate::semantic) target: FunctionId,
    pub(in crate::semantic) arguments: &'check [CheckedExpression],
    pub(in crate::semantic) argument_nodes: &'check [NodePath],
}

/// The call one expression is, or `None` for every other expression form.
pub(in crate::semantic) fn call_projection(value: &CheckedExpression) -> Option<CallProjection<'_>> {
    match value {
        CheckedExpression::UserCall {
            function,
            call,
            argument_nodes,
            arguments,
            formal_effects,
            ..
        } => Some(CallProjection {
            formal_effects: formal_effects.as_deref(),
            call,
            target: *function,
            arguments,
            argument_nodes,
        }),
        _ => None,
    }
}

/// A Bool dispatch whose only action can be transported as one guarded call.
/// Permission and lowering share this shape test so argument speculation has
/// exactly the same boundary in both consumers.
pub(crate) struct ConditionalCall<'check> {
    pub(crate) scrutinee: &'check CheckedExpression,
    pub(crate) statement: &'check CheckedStatement,
    pub(crate) site: &'check NodePath,
    pub(crate) tag: u32,
}

pub(crate) fn conditional_call(statement: &CheckedStatement) -> Option<ConditionalCall<'_>> {
    let CheckedStatement::Match {
        scrutinee,
        match_type: crate::semantic::model::CheckedMatchType::Enum(crate::semantic::model::CheckedEnumType::Bool),
        arms,
        ..
    } = statement
    else {
        return None;
    };
    if matches!(scrutinee, CheckedExpression::UserCall { .. }) {
        return None;
    }
    let mut found = None;
    for arm in arms {
        if !arm.binders.is_empty() || !arm.covered.is_empty() || !arm.fallthrough_drops.is_empty() {
            return None;
        }
        if arm.body.is_empty() {
            continue;
        }
        let [
            statement @ CheckedStatement::Evaluate {
                value: CheckedExpression::UserCall {
                    call, arguments, ..
                },
                ..
            },
        ] = arm.body.as_slice()
        else {
            return None;
        };
        if found.is_some() || !arguments.iter().all(unconditional_argument) {
            return None;
        }
        found = Some(ConditionalCall {
            scrutinee,
            statement,
            site: call,
            tag: match arm.selection {
                crate::semantic::model::CheckedMatchSelection::Variant(tag) => tag,
                _ => return None,
            },
        });
    }
    found
}

/// Only total place reads, references to those places, and constants may move
/// outside the arm. Checked own-place reads carry their copy/consume judgment;
/// reference holders do not consume, and non-copy takes of `Box` content or enum
/// payloads have another form.
/// Reject operators and every subscript even when its proof holds in the arm.
fn unconditional_argument(value: &CheckedExpression) -> bool {
    match value {
        CheckedExpression::Constant(_)
        | CheckedExpression::NamedConstant { .. }
        | CheckedExpression::Binding {
            consume_root: false,
            ..
        }
        | CheckedExpression::DerefAddressed { .. } => true,
        CheckedExpression::Project {
            consume_root: false,
            residual_drops,
            ..
        } => residual_drops.is_empty(),
        CheckedExpression::ProjectValue { value, .. }
        | CheckedExpression::BoxDeref { value, .. } => unconditional_argument(value),
        CheckedExpression::ReadStorage { root, .. }
        | CheckedExpression::BorrowAddressed { root, .. } => root.path.iter().all(|step| {
            matches!(
                step,
                crate::semantic::model::CheckedPlaceStep::Field(_)
                    | crate::semantic::model::CheckedPlaceStep::Payload { .. }
                    | crate::semantic::model::CheckedPlaceStep::BoxReferent(_)
                    | crate::semantic::model::CheckedPlaceStep::Measure(_)
            )
        }),
        _ => false,
    }
}

/// Every binding one expression tree mentions, for the counted judgment's
/// accumulator count.
///
/// A range formation's source is left out: neither consumer asks about a
/// binding a range is formed over.
pub(in crate::semantic) fn visit_read_bindings(
    expression: &CheckedExpression,
    note: &mut impl FnMut(BindingId),
) {
    if !matches!(expression, CheckedExpression::RangeOf { .. })
        && let Some(binding) = named_binding(expression)
    {
        note(binding);
    }
    for child in expression_children(expression) {
        visit_read_bindings(child, note);
    }
}

/// The binding one expression's own place is written at, leaving its child
/// expressions to the caller.
///
/// The match is exhaustive so that a new expression form decides whether it
/// names a binding.
pub(in crate::semantic) fn named_binding(expression: &CheckedExpression) -> Option<BindingId> {
    match expression {
        CheckedExpression::Binding { binding, .. }
        | CheckedExpression::Project { binding, .. }
        | CheckedExpression::BoxTake { binding, .. }
        | CheckedExpression::DerefAddressed { binding, .. } => Some(*binding),
        CheckedExpression::BorrowAddressed { root, .. }
        | CheckedExpression::ContainerMeasure { root, .. }
        | CheckedExpression::ReadStorage { root, .. } => root.binding(),
        CheckedExpression::BufferMeasure { root, .. }
        | CheckedExpression::BufferIndex { root, .. } => Some(root.binding),
        CheckedExpression::RangeMeasure { root, .. } => Some(root.binding),
        CheckedExpression::RangeElementMeasure { place, .. }
        | CheckedExpression::RangeIndex { place, .. }
        | CheckedExpression::BorrowRangeIndex { place, .. } => Some(place.root.binding),
        CheckedExpression::BorrowSegment { root, .. } => root.binding(),
        CheckedExpression::RangeOf { source, .. } => source.binding(),
        CheckedExpression::ArrayMeasure { root, .. }
        | CheckedExpression::ArrayIndex { root, .. } => match root {
            CheckedArrayRoot::Binding { binding, .. } => Some(*binding),
            CheckedArrayRoot::Constant(_) => None,
        },
        CheckedExpression::Constant(_)
        | CheckedExpression::NamedConstant { .. }
        | CheckedExpression::UserCall { .. }
        | CheckedExpression::IntegerOperation { .. }
        | CheckedExpression::FloatOperation { .. }
        | CheckedExpression::NumericConversion { .. }
        | CheckedExpression::Reinterpret { .. }
        | CheckedExpression::BooleanOperation { .. }
        | CheckedExpression::ValueEquality { .. }
        | CheckedExpression::BoxDeref { .. }
        | CheckedExpression::ConstructStruct { .. }
        | CheckedExpression::ConstructEnum { .. }
        | CheckedExpression::ProjectValue { .. } => None,
    }
}

pub(in crate::semantic) fn field_steps(fields: &[u32]) -> Vec<PlaceStep> {
    fields.iter().copied().map(PlaceStep::Field).collect()
}

/// The resolved steps of one checked storage path.
pub(in crate::semantic) fn container_steps(root: &crate::semantic::model::CheckedContainerRoot) -> Vec<PlaceStep> {
    root.path.iter().map(CheckedPlaceStep::place_step).collect()
}

/// The caller places one actual names [REF-1].
///
/// A reference argument names a path, so its actual resolves to the path the
/// reference names rather than to any storage of its own; at a join a
/// reference names a set, and every check on it must hold for every member.
pub(in crate::semantic) fn argument_places(
    places: &PlaceMap,
    argument: &CheckedExpression,
) -> Option<Vec<ResolvedPlace>> {
    let resolved = named_place(argument)?.resolve(places, false);
    (!resolved.is_empty()).then_some(resolved)
}

/// The resolved steps of one declared [EFF-1] path below its substituted root.
///
/// An index or range position of a signature names a value parameter of the
/// same callable, and [EFF-5] replaces it with the value that parameter's own
/// argument supplies. This analysis does not hold the call's argument values,
/// so such a position becomes an unknown captured value, which no admitted
/// family separates [checker-facts]. That is conservative in the direction
/// permission must fail in: an unknown index overlaps every index.
pub(in crate::semantic) fn substituted_steps(path: &CheckedStatePath) -> Vec<PlaceStep> {
    path.steps
        .iter()
        .map(|step| match step {
            crate::semantic::model::CheckedEffectStep::Field(field) => PlaceStep::Field(*field),
            crate::semantic::model::CheckedEffectStep::Deref => PlaceStep::Deref,
            crate::semantic::model::CheckedEffectStep::Payload { variant, field } => PlaceStep::Payload {
                variant: *variant,
                field: *field,
            },
            crate::semantic::model::CheckedEffectStep::Index(_) => PlaceStep::Index(CapturedValue::unknown()),
            crate::semantic::model::CheckedEffectStep::Page(_) => PlaceStep::Page(CapturedValue::unknown()),
            crate::semantic::model::CheckedEffectStep::Range { .. } => PlaceStep::Range(CapturedRange {
                start: CapturedValue::unknown(),
                end: CapturedValue::unknown(),
                all: false,
            }),
            crate::semantic::model::CheckedEffectStep::Part(part) => PlaceStep::Part(*part),
            crate::semantic::model::CheckedEffectStep::Measure(measure) => PlaceStep::Measure(*measure),
        })
        .collect()
}

/// Whether two mapped roots positively name the same storage.
///
/// Raw captured-value equality includes the source occurrence even for
/// literals and named constants. [OWN-7]'s positive identity deliberately
/// ignores that occurrence for value-determined indices while retaining it
/// for binding and opaque captures, which is the distinction `contains`
/// already implements. Equal depth keeps this from treating a prefix as the
/// same mapped collection.
pub(in crate::semantic) fn same_element_root(left: &ResolvedPlace, right: &ResolvedPlace) -> bool {
    left.path.len() == right.path.len() && left.contains(right)
}

/// Typed atom identity within a single set statement. Unlike a stored
/// reference capture, both evaluations occur before the same commit and
/// GRAM-9 admits no intervening call. This is not an index injectivity proof.
pub(in crate::semantic) fn same_update_atom(left: &CheckedExpression, right: &CheckedExpression) -> bool {
    match (left, right) {
        (
            CheckedExpression::Binding { binding: a, .. },
            CheckedExpression::Binding { binding: b, .. },
        ) => a == b,
        (CheckedExpression::Constant(a), CheckedExpression::Constant(b)) => a == b,
        (
            CheckedExpression::DerefAddressed { binding: a, .. },
            CheckedExpression::DerefAddressed { binding: b, .. },
        ) => a == b,
        (
            CheckedExpression::ContainerMeasure {
                measure: am,
                root: a,
            },
            CheckedExpression::ContainerMeasure {
                measure: bm,
                root: b,
            },
        ) => am == bm && a.root == b.root && same_update_path(&a.path, &b.path),
        (
            CheckedExpression::ArrayMeasure {
                measure: am,
                root: a,
                ..
            },
            CheckedExpression::ArrayMeasure {
                measure: bm,
                root: b,
                ..
            },
        ) => am == bm && a == b,
        (
            CheckedExpression::RangeMeasure {
                measure: am,
                root: a,
            },
            CheckedExpression::RangeMeasure {
                measure: bm,
                root: b,
            },
        ) => am == bm && a == b,
        (
            CheckedExpression::BufferMeasure {
                measure: am,
                root: a,
            },
            CheckedExpression::BufferMeasure {
                measure: bm,
                root: b,
            },
        ) => am == bm && a.binding == b.binding && same_update_path(&a.path, &b.path),
        (
            CheckedExpression::RangeElementMeasure {
                measure: am,
                place: a,
                ..
            },
            CheckedExpression::RangeElementMeasure {
                measure: bm,
                place: b,
                ..
            },
        ) => {
            am == bm
                && a.root == b.root
                && same_update_atom(&a.offset, &b.offset)
                && same_update_path(&a.path, &b.path)
        }
        (
            CheckedExpression::NamedConstant { declaration: a, .. },
            CheckedExpression::NamedConstant { declaration: b, .. },
        ) => a == b,
        (
            CheckedExpression::Project {
                binding: a,
                fields: ap,
                ..
            },
            CheckedExpression::Project {
                binding: b,
                fields: bp,
                ..
            },
        ) => a == b && ap == bp,
        (
            CheckedExpression::ReadStorage { root: a, .. },
            CheckedExpression::ReadStorage { root: b, .. },
        ) => a.root == b.root && same_update_path(&a.path, &b.path),
        (
            CheckedExpression::ArrayIndex {
                root: a,
                offset: ai,
                ..
            },
            CheckedExpression::ArrayIndex {
                root: b,
                offset: bi,
                ..
            },
        ) => a == b && same_update_atom(ai, bi),
        (
            CheckedExpression::BufferIndex {
                root: a,
                offset: ai,
                ..
            },
            CheckedExpression::BufferIndex {
                root: b,
                offset: bi,
                ..
            },
        ) => {
            a.binding == b.binding && same_update_path(&a.path, &b.path) && same_update_atom(ai, bi)
        }
        (
            CheckedExpression::RangeIndex { place: a, .. },
            CheckedExpression::RangeIndex { place: b, .. },
        ) => {
            a.root == b.root
                && same_update_atom(&a.offset, &b.offset)
                && same_update_path(&a.path, &b.path)
        }
        _ => false,
    }
}

pub(in crate::semantic) fn same_update_path(left: &[CheckedPlaceStep], right: &[CheckedPlaceStep]) -> bool {
    left.len() == right.len()
        && left.iter().zip(right).all(|(a, b)| match (a, b) {
            (CheckedPlaceStep::Subscript(a), CheckedPlaceStep::Subscript(b)) => {
                a.base_type == b.base_type && same_update_atom(&a.offset, &b.offset)
            }
            _ => a == b,
        })
}

/// The value evaluated by a statement; nested blocks are surveyed separately.
pub(in crate::semantic) fn statement_value(statement: &CheckedStatement) -> Option<&CheckedExpression> {
    match statement {
        CheckedStatement::Let { value, .. }
        | CheckedStatement::DestructuringLet { value, .. }
        | CheckedStatement::Set { value, .. }
        | CheckedStatement::Evaluate { value, .. }
        | CheckedStatement::DropExpression { value, .. }
        | CheckedStatement::Return { value, .. }
        | CheckedStatement::Give { value, .. } => Some(value),
        CheckedStatement::PropagateLet { scrutinee, .. }
        | CheckedStatement::Match { scrutinee, .. }
        | CheckedStatement::ValueMatchLet { scrutinee, .. } => Some(scrutinee),
        CheckedStatement::Proof(_)
        | CheckedStatement::Continue { .. }
        | CheckedStatement::Break { .. }
        | CheckedStatement::CountedRange { .. }
        | CheckedStatement::Loop { .. }
        | CheckedStatement::Atomic { .. } => None,
    }
}

pub(in crate::semantic) fn reference_root(value: &CheckedExpression, places: &PlaceMap) -> Option<CheckedContainerRoot> {
    match value {
        CheckedExpression::BorrowAddressed { root, .. } => Some(root.clone()),
        CheckedExpression::Binding { binding, ty, .. } if places.is_reference(*binding) => {
            Some(CheckedContainerRoot {
                root: PlaceRoot::Binding(*binding),
                path: Vec::new(),
                ty: *ty,
                proof_base: None,
            })
        }
        _ => None,
    }
}

pub(in crate::semantic) fn operation_arguments(value: &CheckedExpression) -> Option<&[CheckedExpression]> {
    match value {
        CheckedExpression::IntegerOperation { arguments, .. }
        | CheckedExpression::BooleanOperation { arguments, .. } => Some(arguments),
        _ => None,
    }
}

/// The combine of `set acc = <op>(acc, rest)`, when `op` is one of those
/// [PAR-2] admits and `rest` reaches `acc` nowhere.
pub(in crate::semantic) fn combine_of(accumulator: BindingId, value: &CheckedExpression) -> Option<LoopCombine> {
    let (combine, arguments) = match value {
        CheckedExpression::IntegerOperation {
            operation,
            operand_type,
            arguments,
            ..
        } => (integer_combine(*operation, *operand_type)?, arguments),
        CheckedExpression::BooleanOperation {
            operation,
            arguments,
            ..
        } => (boolean_combine(*operation)?, arguments),
        _ => return None,
    };
    let [left, right] = arguments.as_slice() else {
        return None;
    };
    // Exactly one operand is the accumulator read, and the other reaches it
    // nowhere: `acc = acc + f(acc)` is not a reduction. Both operand
    // positions are accepted, which is sound only because every admitted
    // operation is commutative as well as associative; admitting a
    // non-commutative associative operation would silently turn a right fold
    // into a left fold and must fix the position instead.
    let carried = [(left, right), (right, left)]
        .into_iter()
        .find(|(operand, _)| reads_only(operand, accumulator))?;
    let mut mentioned = false;
    visit_read_bindings(carried.1, &mut |binding| {
        mentioned |= binding == accumulator;
    });
    if mentioned {
        return None;
    }
    Some(combine)
}

/// Whether one operand is exactly a read of this binding.
fn reads_only(operand: &CheckedExpression, binding: BindingId) -> bool {
    matches!(operand, CheckedExpression::Binding { binding: read, .. } if *read == binding)
}

/// The integer operations [PAR-2] admits at this operand type.
///
/// The list is closed and every entry is here for the same stated reason:
/// each is total, associative, and commutative on the complete value set of
/// its type and carries a two-sided identity, so regrouping its applications
/// produces the same bits. `+`, `+defined`, and `+checked` are associative in
/// Z and are still absent, because each application attaches a domain
/// obligation or a `Result` route that regrouping moves. Unsigned `+sat`
/// computes min(sum, max); signed `+sat` can move its clamp under regrouping.
pub(in crate::semantic) const fn integer_combine(
    operation: CheckedIntegerOperation,
    ty: CheckedType,
) -> Option<LoopCombine> {
    Some(match operation {
        CheckedIntegerOperation::AddWrap => LoopCombine::AddWrap,
        CheckedIntegerOperation::AddSaturating if matches!(ty, CheckedType::Integer(integer) if !integer.signed()) => {
            LoopCombine::AddSaturating
        }
        CheckedIntegerOperation::MultiplyWrap => LoopCombine::MultiplyWrap,
        CheckedIntegerOperation::BitAnd => LoopCombine::BitAnd,
        CheckedIntegerOperation::BitOr => LoopCombine::BitOr,
        CheckedIntegerOperation::BitXor => LoopCombine::BitXor,
        CheckedIntegerOperation::Minimum => LoopCombine::Minimum,
        CheckedIntegerOperation::Maximum => LoopCombine::Maximum,
        _ => return None,
    })
}

/// The three boolean operations [PAR-2] admits. `not` is unary and no
/// combine.
pub(in crate::semantic) const fn boolean_combine(operation: CheckedBooleanOperation) -> Option<LoopCombine> {
    Some(match operation {
        CheckedBooleanOperation::And => LoopCombine::And,
        CheckedBooleanOperation::Or => LoopCombine::Or,
        CheckedBooleanOperation::ExclusiveOr => LoopCombine::ExclusiveOr,
        CheckedBooleanOperation::Not => return None,
    })
}

/// Every binding one block and its nested blocks introduce, appended in
/// source order.
pub(in crate::semantic) fn collect_introduced(statements: &[CheckedStatement], out: &mut Vec<BindingId>) {
    for statement in statements {
        match statement {
            CheckedStatement::Let { binding, .. }
            | CheckedStatement::PropagateLet { binding, .. }
            | CheckedStatement::ValueMatchLet { binding, .. } => out.push(*binding),
            CheckedStatement::DestructuringLet { bindings, .. } => {
                out.extend(bindings.iter().map(|(binding, _, _)| *binding));
            }
            CheckedStatement::CountedRange { binder, .. } => out.push(*binder),
            CheckedStatement::Atomic { targets, .. } => {
                out.extend(targets.iter().map(|t| t.binding))
            }
            _ => {}
        }
        if let CheckedStatement::Match { arms, .. } | CheckedStatement::ValueMatchLet { arms, .. } =
            statement
        {
            for arm in arms {
                for arm_binder in &arm.binders {
                    out.push(arm_binder.binding);
                }
            }
        }
        for nested in nested_bodies(statement) {
            collect_introduced(nested, out);
        }
    }
}

/// Every block a statement owns.
pub(in crate::semantic) fn nested_bodies(statement: &CheckedStatement) -> Vec<&[CheckedStatement]> {
    match statement {
        CheckedStatement::Match { arms, .. } | CheckedStatement::ValueMatchLet { arms, .. } => {
            arms.iter().map(|arm| arm.body.as_slice()).collect()
        }
        CheckedStatement::Loop { body, .. }
        | CheckedStatement::CountedRange { body, .. }
        | CheckedStatement::Atomic { body, .. } => vec![body.as_slice()],
        _ => Vec::new(),
    }
}

/// Exactly one subscript, followed only by record fields. Keeping the root
/// separate from its projection makes sibling families share one read policy.
pub(in crate::semantic) fn indexed_parts(
    target: &CheckedContainerRoot,
) -> Option<(usize, &crate::semantic::model::CheckedPlaceSubscript, Vec<u32>)> {
    let position = target
        .path
        .iter()
        .position(|step| matches!(step, CheckedPlaceStep::Subscript(_)))?;
    let CheckedPlaceStep::Subscript(index) = &target.path[position] else {
        return None;
    };
    let fields = target.path[position + 1..]
        .iter()
        .map(|step| match step {
            CheckedPlaceStep::Field(field) => Some(*field),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    Some((position, index, fields))
}
