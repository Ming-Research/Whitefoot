//! Branch conditions [STATE-2]: on the edge a `Bool` test takes when it is
//! true, the relation a comparison, domain-query or truth row states holds,
//! and its negation on the edge it takes when it is false; on the edge a
//! checked row's `Ok` takes, and at an exit that returns the result under a
//! postcondition routed by it, the exact row's domain, the payload's equality
//! with the exact row's value and that row's result facts hold, and for a
//! checked conversion the payload's equality with the operand [OP-17]. A
//! plain `Bool` and an integer match select their scrutinee's value, which
//! the state already holds of the edge.

use std::collections::HashSet;

use super::Walk;
use super::operations::{self, Family, IntegerStep, Mode, domain_atom, relation, sum, with_mode};
use crate::ir::{IrBooleanOperation, IrConversionMode, IrEnumType, IrOperation, IrTerminator};
use crate::semantic::entailment::integer_value;
use crate::semantic::kernel::relation::Written;
use crate::semantic::kernel::state::facts::{Fact, Selected};
use crate::semantic::kernel::state::values::{Node, Step, ValueId};
use crate::semantic::kernel::state::{EdgeId, Point, State, StateFailure};
use crate::semantic::model::{CheckedType, CheckedValue};

/// The comparison that holds where `written` does not.
pub(crate) const fn negated(written: Written) -> Written {
    match written {
        Written::Equal => Written::NotEqual,
        Written::NotEqual => Written::Equal,
        Written::Less => Written::GreaterEqual,
        Written::LessEqual => Written::Greater,
        Written::Greater => Written::LessEqual,
        Written::GreaterEqual => Written::Less,
    }
}

/// The facts each edge of the terminator ending at `end` holds, added on
/// the edges.
pub(crate) fn terminator(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    end: Point,
    terminator: &IrTerminator,
) -> Result<(), StateFailure> {
    let IrTerminator::Match {
        scrutinee,
        enum_type,
        targets,
    } = terminator
    else {
        return Ok(());
    };
    let value = state.class(*scrutinee)?;
    let mut edges = Vec::new();
    for (slot, target) in targets.iter().enumerate() {
        let facts = match enum_type {
            IrEnumType::Bool => truth(state, value, target.tag == 1)?,
            IrEnumType::Nominal(_) | IrEnumType::Source(_) => checked_ok(walk, state, value, target.tag)?,
        };
        if !facts.is_empty() {
            edges.push((slot, facts));
        }
    }
    for (slot, facts) in edges {
        Walk::publish_on_edge(state, EdgeId { from: end.block, slot }, facts)?;
    }
    Ok(())
}

/// What holds where the `Bool` value `value` is `holds`.
pub(crate) fn truth(state: &mut State<'_>, value: ValueId, holds: bool) -> Result<Vec<Fact>, StateFailure> {
    let Some(row) = state.row(value).cloned() else {
        return Ok(Vec::new());
    };
    let operands = state.operands(value).to_vec();
    Ok(match (row, operands.as_slice()) {
        (
            IrOperation::Integer {
                operation,
                operand_type,
                ..
            },
            operands,
        ) => match (operations::integer_row(operation), operands) {
            ((Family::Compare(written), _), [left, right]) => {
                let written = if holds { written } else { negated(written) };
                relation(&sum(&[(*left, 1)], 0), written, &sum(&[(*right, 1)], 0))
                    .into_iter()
                    .map(Fact::Relation)
                    .collect()
            }
            ((_, Mode::Defined), operands) => match state.checked(operand_type) {
                Some(ty) => vec![Fact::Relation(domain_atom(
                    operations::spelling(operation),
                    vec![ty],
                    operands,
                    holds,
                ))],
                None => Vec::new(),
            },
            _ => Vec::new(),
        },
        (
            IrOperation::NumericConversion {
                mode: IrConversionMode::Defined,
                source_type,
                destination_type,
                ..
            },
            [operand],
        ) => match (state.checked(source_type), state.checked(destination_type)) {
            (Some(source), Some(destination)) => vec![Fact::Relation(domain_atom(
                "cvt.defined",
                vec![source, destination],
                &[*operand],
                holds,
            ))],
            _ => Vec::new(),
        },
        (
            IrOperation::Boolean {
                operation: IrBooleanOperation::Not,
                ..
            },
            [inner],
        ) => truth(state, *inner, !holds)?,
        (
            IrOperation::Boolean {
                operation: IrBooleanOperation::And,
                ..
            },
            [left, right],
        ) if holds => {
            let mut facts = truth(state, *left, true)?;
            facts.extend(truth(state, *right, true)?);
            facts
        }
        (
            IrOperation::Boolean {
                operation: IrBooleanOperation::Or,
                ..
            },
            [left, right],
        ) if !holds => {
            let mut facts = truth(state, *left, false)?;
            facts.extend(truth(state, *right, false)?);
            facts
        }
        _ => Vec::new(),
    })
}

/// [OP-17] what holds where `value` holds the variant `tag`, on a match's
/// edge or at an exit a routed postcondition is owed at [REL-6]. A checked
/// result that is an input of the joined value gives its facts under that
/// input's condition, which a probe of the join reads [DER-1]: that input was
/// taken, so a step that gives it ran, and the intervals read before its steps
/// hold. One below a further join gives its facts once, so they grow with the
/// distinct values reached and not with the paths. Their only condition is
/// that the value holds the variant, which a later step of the same row at
/// the same operands meets as well, so they are the facts that hold at every
/// step of the row and read no interval of a step.
pub(crate) fn checked_ok(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    value: ValueId,
    tag: u32,
) -> Result<Vec<Fact>, StateFailure> {
    let Node::Select { join, arms } = state.node(value).clone() else {
        return row_ok(Some(walk), state, value, tag);
    };
    let mut facts = Vec::new();
    let mut below = Vec::new();
    for (arm, input) in arms.iter().enumerate() {
        if let Node::Select { arms, .. } = state.node(*input) {
            below.extend(arms.iter().copied());
            continue;
        }
        let excluded = (0..arms.len()).filter(|other| *other != arm).collect::<Vec<_>>();
        facts.extend(row_ok(Some(walk), state, *input, tag)?.into_iter().map(|fact| Fact::Guarded {
            join,
            excluded: excluded.clone(),
            fact: Box::new(fact),
        }));
    }
    let mut seen = HashSet::new();
    while let Some(input) = below.pop() {
        if !seen.insert(input) {
            continue;
        }
        if let Node::Select { arms, .. } = state.node(input) {
            below.extend(arms.iter().copied());
            continue;
        }
        for fact in row_ok(None, state, input, tag)? {
            // A clause with a condition of its own takes no second one.
            if matches!(fact, Fact::Relation(_)) {
                facts.push(Fact::When {
                    guard: Box::new(Fact::Selection {
                        value: input,
                        selected: Selected::Tag(tag),
                    }),
                    fact: Box::new(fact),
                });
            }
        }
    }
    Ok(facts)
}

/// What holds where the result `value` of a checked row holds its `Ok`: with
/// the intervals `walk` read before the steps that give it, where one of them
/// ran, and with no walk at every step of the row at these operands, where an
/// operand has an interval only if it is a constant.
fn row_ok(
    walk: Option<&Walk<'_>>,
    state: &mut State<'_>,
    value: ValueId,
    tag: u32,
) -> Result<Vec<Fact>, StateFailure> {
    if let Some(IrOperation::NumericConversion {
        mode: IrConversionMode::Checked,
        source_type,
        destination_type,
        ..
    }) = state.row(value).cloned()
    {
        let integers = [source_type, destination_type]
            .iter()
            .all(|ty| matches!(state.checked(*ty), Some(CheckedType::Integer(_))));
        let ok = state.type_of(value).and_then(|ty| state.variant_tag(ty, "Ok"));
        let Some(&operand) = state.operands(value).first() else {
            return Ok(Vec::new());
        };
        if !integers || ok != Some(tag) {
            return Ok(Vec::new());
        }
        let payload = state.sub(value, vec![Step::Payload { variant: tag, field: 0 }])?;
        return Ok(operations::conversion_facts(operand, payload));
    }
    let Some(IrOperation::Integer {
        operation,
        operand_type,
        ..
    }) = state.row(value).cloned()
    else {
        return Ok(Vec::new());
    };
    let (family, Mode::Checked) = operations::integer_row(operation) else {
        return Ok(Vec::new());
    };
    let (Some(CheckedType::Integer(ty)), Some(result)) = (state.checked(operand_type), state.type_of(value)) else {
        return Ok(Vec::new());
    };
    if state.variant_tag(result, "Ok") != Some(tag) {
        return Ok(Vec::new());
    }
    let (Some(exact), Some(query)) = (with_mode(family, Mode::Exact), with_mode(family, Mode::Defined)) else {
        return Ok(Vec::new());
    };
    let operands = state.operands(value).to_vec();
    let intervals = match walk.map(|walk| walk.checked.get(&value)) {
        Some(Some(Some(intervals))) => intervals.clone(),
        // Each step that gives the value was at a point whose row
        // publishes nothing [OP-17].
        Some(Some(None)) => return Ok(Vec::new()),
        Some(None) => vec![None; operands.len()],
        None => operands
            .iter()
            .map(|operand| match state.constant_value(*operand) {
                Some(CheckedValue::Integer { ty, bits }) => {
                    let constant = integer_value(ty, bits);
                    Some((constant, constant))
                }
                _ => None,
            })
            .collect(),
    };
    let exact_value = state.apply_row(
        &IrOperation::Integer {
            operation: exact,
            operand_type,
            arguments: vec![crate::ir::IrValueId(0); operands.len()],
        },
        operands.clone(),
    )?;
    state.note_type(exact_value, CheckedType::Integer(ty))?;
    let payload = state.sub(value, vec![Step::Payload { variant: tag, field: 0 }])?;
    let mut facts = vec![Fact::Relation(domain_atom(
        operations::spelling(query),
        vec![CheckedType::Integer(ty)],
        &operands,
        true,
    ))];
    facts.extend(
        relation(&sum(&[(payload, 1)], 0), Written::Equal, &sum(&[(exact_value, 1)], 0))
            .into_iter()
            .map(Fact::Relation),
    );
    facts.extend(operations::integer_facts(
        state,
        &IntegerStep {
            operation: exact,
            ty,
            operand_type,
            operands: &operands,
            result: exact_value,
            intervals: &intervals,
        },
    )?);
    Ok(facts)
}

