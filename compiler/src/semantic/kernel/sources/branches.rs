//! Branch conditions [STATE-2]: on each edge of a `Bool` test, what the
//! tested value states where it is that edge's truth (`truth::facts`); on
//! the edge a checked row's `Ok` takes, the exact row's domain, the payload's
//! equality with the exact row's value and that row's result facts hold
//! [OP-17]. Every match selects its scrutinee's value, which the state
//! already holds of the edge.

use super::Walk;
use super::operations::{self, Family, IntegerStep, Mode, domain_atom, relation, sum, with_mode};
use crate::ir::{IrEnumType, IrOperation, IrTerminator};
use crate::semantic::kernel::relation::Written;
use crate::semantic::kernel::state::facts::Fact;
use crate::semantic::kernel::state::values::{Step, ValueId};
use crate::semantic::kernel::state::{EdgeId, Point, State, StateFailure};
use crate::semantic::kernel::truth;
use crate::semantic::model::CheckedType;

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
            IrEnumType::Bool => truth::facts(state, value, target.tag == 1)?,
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

/// [OP-17] what holds on the edge selecting `tag` of a checked row's result
/// `value`, where `tag` is its `Ok`: the exact row's domain, the payload's
/// equality with the exact row's value, and that row's result facts over
/// the operands' intervals before the checked step.
fn checked_ok(walk: &Walk<'_>, state: &mut State<'_>, value: ValueId, tag: u32) -> Result<Vec<Fact>, StateFailure> {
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
    let intervals = match walk.checked.get(&value) {
        Some(Some(intervals)) => intervals.clone(),
        // Each step that gives the value was at a point whose row
        // publishes nothing [OP-17].
        Some(None) => return Ok(Vec::new()),
        None => vec![None; operands.len()],
    };
    let exact_value = state.apply_row(
        &IrOperation::Integer {
            operation: exact,
            operand_type,
            arguments: vec![crate::ir::IrValueId(0); operands.len()],
        },
        operands.clone(),
    );
    state.note_type(exact_value, CheckedType::Integer(ty))?;
    let payload = state.sub(value, vec![Step::Payload { variant: tag, field: 0 }])?;
    let mut facts = vec![Fact::Relation(domain_atom(
        operations::spelling(query),
        vec![CheckedType::Integer(ty)],
        &operands,
        true,
    ))];
    facts.push(Fact::Relation(relation(
        &sum(&[(payload, 1)], 0),
        Written::Equal,
        &sum(&[(exact_value, 1)], 0),
    )));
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

