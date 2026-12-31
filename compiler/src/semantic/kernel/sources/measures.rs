//! Measure reads [MSR-1], reference formations [REF-4] and named-constant
//! reads [CONST-2]: a measure read is the constant its cell fixes; a formed
//! range's length is its upper endpoint less its lower, once both its
//! formation records are proved, and an entries view's is its key set's; a
//! read of a named constant has the bounds its declaration gives.

use super::super::derive::Outcome;
use super::Walk;
use super::obligations::RecordKind;
use super::operations::{relation, sum};
use crate::ir::{IrAnalysisCall, IrPlaceId, IrStep, IrValueId};
use crate::semantic::kernel::relation::{Read, Root, Step as ReadStep, Written};
use crate::semantic::kernel::state::facts::{Fact, Selected};
use crate::semantic::kernel::state::values::ValueId;
use crate::semantic::kernel::state::{Point, State, StateFailure, fixed_measure_const};
use crate::semantic::model::{CheckedConst, CheckedMeasure, CheckedType, IntegerType};

fn holds(
    left: &[(ValueId, i128)],
    written: Written,
    right: &[(ValueId, i128)],
    constant: i128,
) -> Fact {
    Fact::Relation(relation(&sum(left, 0), written, &sum(right, constant)))
}

/// [STATE-2] a measure is at most the one beside it that bounds it. It
/// connects the two and gives a join every form but a state form [STATE-4],
/// so a chain of reads and joins carries nothing for each earlier read.
fn at_most(measure: ValueId, bound: ValueId) -> Fact {
    Fact::Measured {
        relation: relation(
            &sum(&[(measure, 1)], 0),
            Written::LessEqual,
            &sum(&[(bound, 1)], 0),
        ),
    }
}

/// The facts of the read at `point` of `place` into `result`.
pub(crate) fn read(
    state: &mut State<'_>,
    point: Point,
    result: IrValueId,
    place: IrPlaceId,
) -> Result<(), StateFailure> {
    let form = state.form();
    let Some(ir_place) = form.analysis.places.get(place.index()) else {
        return Ok(());
    };
    let value = state.class(result)?;
    let mut facts = constant_facts(state, value);
    if let Some((IrStep::Measure(measure), prefix)) = ir_place.steps.split_last() {
        facts.extend(measure_facts(
            state,
            point,
            place,
            prefix.len(),
            *measure,
            value,
        )?);
        // [STATE-2] the measure's cell states its bound where it is read; a
        // relation's reads take it by [`relation_reads`].
        if let Some(measured) = state
            .place_type(point, place, prefix.len())?
            .and_then(CheckedType::measured)
            && let Some(greater) = measure.bounded_by(measured)
            && let Some(bound) = state.place_measure(point, place, prefix.len(), greater)?
        {
            facts.push(at_most(value, bound));
        }
    }
    let after = Point {
        block: point.block,
        index: point.index + 1,
    };
    Walk::publish(state, after, facts);
    Ok(())
}

/// [STATE-2] what its cell states of each measure among `reads`, those a
/// relation makes, each from the point `at` gives it: what [`read`] gives of
/// a program's read. `value` gives what a read names. A read below a payload,
/// a route's field or one its steps enter, states its bound where the value
/// holds the innermost variant.
pub(crate) fn relation_reads(
    state: &mut State<'_>,
    reads: &[Read],
    at: impl Fn(&Read) -> Point,
    mut value: impl FnMut(&mut State<'_>, &Read) -> Result<Option<ValueId>, StateFailure>,
) -> Result<(), StateFailure> {
    for read in reads {
        let (prefix, measure) = match read.steps.as_slice() {
            [prefix @ .., ReadStep::Pages, ReadStep::Measure(_)] => (prefix, CheckedMeasure::Pages),
            [prefix @ .., ReadStep::Measure(measure)] => (prefix, *measure),
            _ => continue,
        };
        let Some(measured) = value(state, read)? else {
            continue;
        };
        let mut other = Read {
            steps: prefix.to_vec(),
            ..read.clone()
        };
        let Some(greater) = value(state, &other)?
            .and_then(|whole| state.type_of(whole))
            .and_then(CheckedType::measured)
            .and_then(|kind| measure.bounded_by(kind))
        else {
            continue;
        };
        other.steps.push(ReadStep::Measure(greater));
        let Some(bound) = value(state, &other)? else {
            continue;
        };
        let mut below = Vec::new();
        super::contracts::read_reads(read, &mut below);
        let guard = match below.iter().find_map(entered) {
            Some((holder, variant)) => {
                let Some(holder) = value(state, &holder)? else {
                    continue;
                };
                Some((holder, variant))
            }
            None => None,
        };
        let point = at(read);
        if state.first_bounded(point, measured, bound, guard) {
            let fact = at_most(measured, bound);
            state.add(
                point,
                match guard {
                    None => fact,
                    Some((value, variant)) => Fact::When {
                        guard: Box::new(Fact::Selection {
                            value,
                            selected: Selected::Tag(variant),
                        }),
                        fact: Box::new(fact),
                    },
                },
            );
        }
    }
    Ok(())
}

/// The value whose payload `read` enters last, and the variant it must hold.
fn entered(read: &Read) -> Option<(Read, u32)> {
    for (position, step) in read.steps.iter().enumerate().rev() {
        if let ReadStep::Payload { variant, .. } = step {
            let holder = Read {
                steps: read.steps[..position].to_vec(),
                ..read.clone()
            };
            return Some((holder, *variant));
        }
    }
    let Root::Routed {
        ordinal, variant, ..
    } = read.root
    else {
        return None;
    };
    let holder = Read {
        root: Root::Result(ordinal),
        steps: Vec::new(),
        ..read.clone()
    };
    Some((holder, variant))
}

/// [STATE-2] a read of a named constant lies between the least and greatest
/// integer its declaration gives at the positions the read may select. The
/// derivation gives the same bounds of a read a relation makes.
fn constant_facts(state: &mut State<'_>, value: ValueId) -> Vec<Fact> {
    match state.declared_bounds(value) {
        None => Vec::new(),
        Some((least, greatest)) if least == greatest => {
            vec![holds(&[(value, 1)], Written::Equal, &[], least)]
        }
        Some((least, greatest)) => vec![
            Fact::Relation(relation(
                &sum(&[], least),
                Written::LessEqual,
                &sum(&[(value, 1)], 0),
            )),
            holds(&[(value, 1)], Written::LessEqual, &[], greatest),
        ],
    }
}

/// [MSR-1] a measure read of the place's first `keep` steps: the constant
/// its cell fixes. Its bound by the measure beside it is [`at_most`]'s.
fn measure_facts(
    state: &mut State<'_>,
    point: Point,
    place: IrPlaceId,
    keep: usize,
    measure: CheckedMeasure,
    value: ValueId,
) -> Result<Vec<Fact>, StateFailure> {
    let Some(ty) = state.place_type(point, place, keep)? else {
        return Ok(Vec::new());
    };
    let is = |constant: &[(ValueId, i128)], more| Fact::Measured {
        relation: relation(&sum(&[(value, 1)], 0), Written::Equal, &sum(constant, more)),
    };
    Ok(match fixed_measure_const(ty, measure) {
        Some(CheckedConst::Value(constant)) => vec![is(&[], i128::from(constant))],
        // At the symbolic instance the argument may name const generics.
        Some(argument) => {
            let fixed = state.const_argument(argument, IntegerType::U64)?;
            vec![is(&[(fixed, 1)], 0)]
        }
        None => Vec::new(),
    })
}

/// [STATE-2] the facts a read of a length has, for each window whose measures
/// the storage row of `call` changes, at `after`, the point behind the call:
/// the length is no less than 0 and at most the capacity. Neither is the
/// row's own [OP-17], so neither gives a join a state form [STATE-4]. The
/// derivation gives them of a length that is an atom of its own; the length a
/// row gives is a sum, whose bounds hold only where the call ran. A measure
/// read through a reference that may name several windows is no sum itself,
/// and equals the one the row's Result cell names over what the call's own
/// arguments read.
pub(crate) fn stored(
    state: &mut State<'_>,
    call: &IrAnalysisCall,
    (before, after): (Point, Point),
) -> Result<Vec<Fact>, StateFailure> {
    let mut facts = Vec::new();
    for (measure, given) in state.measures_given(call, (before, after))? {
        facts.push(holds(&[(measure, 1)], Written::Equal, &[(given, 1)], 0));
    }
    for (length, capacity) in state.measures_after(call, after)? {
        facts.push(Fact::Measured {
            relation: relation(&sum(&[], 0), Written::LessEqual, &sum(&[(length, 1)], 0)),
        });
        facts.push(at_most(length, capacity));
    }
    Ok(facts)
}

/// The length of a reference formed at `point` into `result`, a value of the
/// reference [REF-4]: a range's is `hi - lo`, once both its formation
/// records are proved; an entries view's over a key set is the set's
/// [PRE-1].
pub(crate) fn borrow(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    result: IrValueId,
    place: IrPlaceId,
) -> Result<(), StateFailure> {
    let form = state.form();
    let Some(ir_place) = form.analysis.places.get(place.index()) else {
        return Ok(());
    };
    let after = Point {
        block: point.block,
        index: point.index + 1,
    };
    let facts = match ir_place.steps.last() {
        Some(IrStep::Range { start, end }) => {
            let proved = [0, 1].iter().all(|conjunct| {
                let outcomes = walk.guarded(point, RecordKind::RangeFormation(*conjunct));
                !outcomes.is_empty() && outcomes.iter().all(|outcome| *outcome == Outcome::Proved)
            });
            if !proved {
                return Ok(());
            }
            let Some(length) = state.reference_measure(result, CheckedMeasure::Length)? else {
                return Ok(());
            };
            let (start, end) = (state.class(*start)?, state.class(*end)?);
            vec![holds(
                &[(length, 1)],
                Written::Equal,
                &[(end, 1), (start, -1)],
                0,
            )]
        }
        Some(IrStep::Index { offset, .. })
            if form
                .values
                .get(offset.index())
                .cloned()
                .and_then(|ty| state.checked(ty))
                == Some(CheckedType::KeySet) =>
        {
            let Some(length) = state.reference_measure(result, CheckedMeasure::Length)? else {
                return Ok(());
            };
            let Some(keys) = state.key_set_length(point, *offset)? else {
                return Ok(());
            };
            vec![holds(&[(length, 1)], Written::Equal, &[(keys, 1)], 0)]
        }
        _ => return Ok(()),
    };
    Walk::publish(state, after, facts);
    Ok(())
}
