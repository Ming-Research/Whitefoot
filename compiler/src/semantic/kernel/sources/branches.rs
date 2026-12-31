//! Branch conditions [STATE-2]: on each edge of a `Bool` test, what the
//! tested value states where it is that edge's truth (`truth::facts`); on
//! the edge a checked row's `Ok` takes, and at an exit that returns the
//! result under a postcondition routed by it, the exact row's domain, the
//! payload's equality with the exact row's value and that row's result facts
//! hold, and for a checked conversion the payload's equality with the operand
//! [OP-17]; on the edge a routed postcondition's variant takes, and at such an
//! exit, the postcondition holds, a joined value's inputs each giving theirs
//! [CALL-6]. Any other match selects its scrutinee's value, which the state
//! already holds of the edge.

use super::Walk;
use super::operations::{self, IntegerStep, Mode, domain_atom, relation, sum, with_mode};
use crate::ir::{IrConversionMode, IrEnumType, IrOperation, IrTerminator};
use crate::semantic::kernel::relation::Written;
use crate::semantic::kernel::state::facts::{Fact, Selected};
use crate::semantic::kernel::state::values::{Node, Step, ValueId};
use crate::semantic::kernel::state::{EdgeId, Point, State, StateFailure};
use crate::semantic::kernel::truth;
use crate::semantic::model::CheckedType;

/// The facts each edge of the terminator ending at `end` holds, added on
/// the edges.
pub(crate) fn terminator(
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
            IrEnumType::Nominal(_) | IrEnumType::Source(_) => {
                where_variant(state, end, value, target.tag)?
            }
        };
        if !facts.is_empty() {
            edges.push((slot, facts));
        }
    }
    for (slot, facts) in edges {
        Walk::publish_on_edge(
            state,
            EdgeId {
                from: end.block,
                slot,
            },
            facts,
        )?;
    }
    Ok(())
}

/// What holds at `point` where `value` holds the variant `tag`, on a match's
/// edge or at an exit a routed postcondition is owed at [REL-6]: each fact
/// the state holds of `value` under that variant, a routed postcondition's
/// relation [CALL-6, STATE-1] or what a checked row gives of its `Ok`
/// ([`checked_facts`]). An input of a joined value gives those the end of
/// its arm holds under that input's condition, which a probe of the join
/// reads [DER-1]. What an input of a further join gives stays in the state
/// under the variant it holds, once for each step that published it, so the
/// facts grow with those steps and not with the paths.
///
/// A value read back is defined as the written one, so it gives what that one
/// gives. A judgment that opens no definition takes nothing from it: what a
/// joined value's input gives is under the join's condition already, which such
/// a judgment does not decide; each relation any other written value gives
/// stays under the condition that it holds the variant; and such a judgment
/// reads no clause under a condition and no family.
pub(crate) fn where_variant(
    state: &mut State<'_>,
    point: Point,
    value: ValueId,
    tag: u32,
) -> Result<Vec<Fact>, StateFailure> {
    let mut facts = held_where(state, point, value, tag)?;
    let given = written(state, value);
    if given != value {
        // The value read back holds the variant here, and so does the
        // written one: what that gives under a condition of its own, or for
        // each integer, holds with no further one. A relation, a join's
        // bound or a measure's stays under the variant.
        let conditional = held_where(state, point, given, tag)?
            .into_iter()
            .filter(|fact| {
                !matches!(
                    fact,
                    Fact::Relation(_) | Fact::Bound { .. } | Fact::Measured { .. }
                )
            });
        facts.extend(conditional);
    }
    let Node::Select { join, arms } = state.node(given).clone() else {
        return Ok(facts);
    };
    let sources = state.arm_sources(join);
    for (arm, (input, source)) in arms.iter().zip(sources).enumerate() {
        let end = state.end(source);
        let mut holds = held_where(state, end, *input, tag)?;
        let wrote = written(state, *input);
        if wrote != *input {
            holds.extend(held_where(state, end, wrote, tag)?);
        }
        for fact in holds {
            facts.push(state.on_arms(join, vec![arm], fact)?);
        }
    }
    Ok(facts)
}

/// The value `value` is defined as: the written one where it is read back,
/// and itself otherwise.
pub(crate) fn written(state: &State<'_>, mut value: ValueId) -> ValueId {
    while let Node::ReadBack { written, .. } = state.node(value) {
        value = *written;
    }
    value
}

/// What the facts at `point` hold of `value` where it is `tag`, a range clause
/// aside, which the derivation reads under its condition.
fn held_where(
    state: &mut State<'_>,
    point: Point,
    value: ValueId,
    tag: u32,
) -> Result<Vec<Fact>, StateFailure> {
    let selection = Fact::Selection {
        value,
        selected: Selected::Tag(tag),
    };
    Ok(state
        .facts_at(point)?
        .iter()
        .filter_map(|fact| match fact {
            Fact::When { guard, fact }
                if **guard == selection && !matches!(**fact, Fact::Clause { .. }) =>
            {
                Some(fact.as_ref().clone())
            }
            _ => None,
        })
        .collect())
}

/// What the step of a checked row that gives `value` publishes [OP-17], each
/// fact where `value` holds its `Ok`: the row's facts over the operands'
/// `intervals` before the step. One with a condition of its own, or for each
/// integer, is read once the variant is known ([`where_variant`]).
pub(super) fn checked_facts(
    state: &mut State<'_>,
    value: ValueId,
    intervals: &[Option<(i128, i128)>],
) -> Result<Vec<Fact>, StateFailure> {
    let Some(tag) = state
        .type_of(value)
        .and_then(|ty| state.variant_tag(ty, "Ok"))
    else {
        return Ok(Vec::new());
    };
    Ok(where_ok(state, value, tag, intervals)?
        .into_iter()
        .map(|fact| Fact::When {
            guard: Box::new(Fact::Selection {
                value,
                selected: Selected::Tag(tag),
            }),
            fact: Box::new(fact),
        })
        .collect())
}

/// What holds where the result `value` of a checked row holds `tag`, its
/// `Ok`, the operands having the `intervals` given before the row's step.
fn where_ok(
    state: &mut State<'_>,
    value: ValueId,
    tag: u32,
    intervals: &[Option<(i128, i128)>],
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
        let Some(&operand) = state.operands(value).first() else {
            return Ok(Vec::new());
        };
        if !integers {
            return Ok(Vec::new());
        }
        let payload = state.sub(
            value,
            vec![Step::Payload {
                variant: tag,
                field: 0,
            }],
        )?;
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
    let Some(CheckedType::Integer(ty)) = state.checked(operand_type) else {
        return Ok(Vec::new());
    };
    let (Some(exact), Some(query)) = (
        with_mode(family, Mode::Exact),
        with_mode(family, Mode::Defined),
    ) else {
        return Ok(Vec::new());
    };
    let operands = state.operands(value).to_vec();
    let exact_value = state.apply_row(
        &IrOperation::Integer {
            operation: exact,
            operand_type,
            arguments: vec![crate::ir::IrValueId(0); operands.len()],
        },
        operands.clone(),
    )?;
    state.note_type(exact_value, CheckedType::Integer(ty))?;
    let payload = state.sub(
        value,
        vec![Step::Payload {
            variant: tag,
            field: 0,
        }],
    )?;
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
    let mut row = operations::integer_facts(
        state,
        &IntegerStep {
            operation: exact,
            ty,
            operand_type,
            operands: &operands,
            result: exact_value,
            intervals,
        },
    )?;
    // On the Ok edge the exact result is read as the payload. A family
    // selects its index by comparisons with that value, before the theory
    // step can use the equality above. Keep auxiliary results (such as the
    // quotient in a remainder row) under their own names.
    for fact in &mut row {
        if let Fact::Family { then, .. } = fact {
            for (value, _, _) in &mut then.terms {
                if *value == exact_value {
                    *value = payload;
                }
            }
        }
    }
    facts.extend(row);
    Ok(facts)
}
