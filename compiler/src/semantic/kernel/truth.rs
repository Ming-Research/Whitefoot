//! What a computed truth value states [STATE-2]: the relation of a
//! comparison, of a domain query or of a value equality's parts [OP-16], or
//! the combination of a truth row's operands. An edge that tests the value
//! publishes it as facts (`sources::branches`), and the derivation adds it
//! as the definition of the value's variant number [DER-1]
//! (`derive::problem`).

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::number::Num;
use super::relation::{
    DomainSide, Linear, Read, Relation, Root, Step as ReadStep, Sum, Version, Written, compare, equality_parts,
};
use super::sources::operations::{self, Family, Mode, domain_atom};
use super::state::facts::{Fact, Selected, relation_keys};
use super::state::values::{Node, ValueId};
use super::state::{ReadBase, State, StateFailure, truth_tag};
use crate::ir::{IrBooleanOperation, IrConversionMode, IrOperation};
use crate::semantic::model::CheckedType;

/// One relation a truth value states.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Part {
    pub(crate) relation: Relation<ValueId>,
    pub(crate) negation: Relation<ValueId>,
    /// The tag comparisons under which the part is stated: those of the
    /// variant a payload part lies in.
    pub(crate) guards: Vec<Relation<ValueId>>,
}

impl Part {
    fn plain(relation: Relation<ValueId>, negation: Relation<ValueId>) -> Self {
        Self {
            relation,
            negation,
            guards: Vec::new(),
        }
    }
}

/// What a truth value states.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Stated {
    /// The value is `agrees` where every part holds, and its negation where
    /// some part does not.
    Parts { parts: Vec<Part>, agrees: bool },
    /// A truth row over the truth values of its operands [OP-7].
    Row {
        operation: IrBooleanOperation,
        operands: Vec<ValueId>,
    },
    /// A value equality whose parts are not listed: a compiler limit, since
    /// the program compares only values of an equality type [OP-16].
    Unlisted,
    /// Nothing but its own truth.
    Nothing,
}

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

/// What the `Bool` value `value` states, formed once for each value.
pub(crate) fn stated(state: &mut State<'_>, value: ValueId) -> Result<Rc<Stated>, StateFailure> {
    if let Some(known) = state.known_truth(value) {
        return Ok(known);
    }
    let formed = Rc::new(form(state, value)?);
    state.keep_truth(value, Rc::clone(&formed));
    Ok(formed)
}

fn form(state: &mut State<'_>, value: ValueId) -> Result<Stated, StateFailure> {
    let Some(row) = state.row(value).cloned() else {
        return Ok(Stated::Nothing);
    };
    let operands = state.operands(value).to_vec();
    let one = |part: Option<Part>| {
        part.map_or(Stated::Nothing, |part| Stated::Parts {
            parts: vec![part],
            agrees: true,
        })
    };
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
                let (left, right) = (Sum::term(*left), Sum::term(*right));
                one(Some(Part::plain(
                    compare(&left, written, &right),
                    compare(&left, negated(written), &right),
                )))
            }
            ((_, Mode::Defined), operands) => one(state
                .checked(operand_type)
                .map(|ty| query(operations::spelling(operation), &[ty], operands))),
            _ => Stated::Nothing,
        },
        (
            IrOperation::NumericConversion {
                mode: IrConversionMode::Defined,
                source_type,
                destination_type,
                ..
            },
            operands @ [_],
        ) => one(state
            .checked(source_type)
            .zip(state.checked(destination_type))
            .map(|(source, destination)| query("cvt.defined", &[source, destination], operands))),
        (IrOperation::Boolean { operation, .. }, operands) => Stated::Row {
            operation,
            operands: operands.to_vec(),
        },
        (
            IrOperation::ValueEquality {
                equal, operand_type, ..
            },
            [left, right],
        ) => {
            let listed = match state.checked(operand_type) {
                Some(ty) => parts(state, *left, *right, ty)?,
                None => None,
            };
            listed.map_or(Stated::Unlisted, |parts| Stated::Parts { parts, agrees: equal })
        }
        _ => Stated::Nothing,
    })
}

/// A domain query's part: the atom of the row `family`, and its negation.
fn query(family: &'static str, types: &[CheckedType], operands: &[ValueId]) -> Part {
    Part::plain(
        domain_atom(family, types.to_vec(), operands, true),
        domain_atom(family, types.to_vec(), operands, false),
    )
}

/// The parts of `left == right` at type `ty`, over the values the state
/// reads at each of them; `None` where they are not listed or the state has
/// no value at one.
fn parts(
    state: &mut State<'_>,
    left: ValueId,
    right: ValueId,
    ty: CheckedType,
) -> Result<Option<Vec<Part>>, StateFailure> {
    let side = |position: u32| Read {
        root: Root::Parameter(position),
        steps: Vec::new(),
        version: Version::AtPoint,
        domain: DomainSide::ProvedBefore,
    };
    let types = state.types();
    let Ok(listed) = equality_parts(&side(0), &side(1), ty, &|ty| types.parts(ty)) else {
        return Ok(None);
    };
    let mut values = HashMap::new();
    let mut parts = Vec::with_capacity(listed.len());
    for part in listed {
        let mut reads = Vec::new();
        for relation in part.guards.iter().chain([&part.relation]) {
            relation_keys(relation, &mut reads);
        }
        for read in reads {
            if values.contains_key(&read) {
                continue;
            }
            let operand = if read.root == Root::Parameter(0) { left } else { right };
            let Some(value) = part_value(state, operand, &read)? else {
                return Ok(None);
            };
            values.insert(read, value);
        }
        // Every read of the parts is in `values`.
        let mut over = |relation: &Relation<Read>| {
            relation.map_keys(&mut |read| values.get(read).map_or_else(|| Linear::constant(0), |value| Linear::term(*value)))
        };
        let relation = over(&part.relation);
        let guards = part.guards.iter().map(&mut over).collect();
        parts.push(Part {
            negation: relation.denied(),
            relation,
            guards,
        });
    }
    Ok(Some(parts))
}

/// The value one part's `read` selects of `operand`.
fn part_value(state: &mut State<'_>, operand: ValueId, read: &Read) -> Result<Option<ValueId>, StateFailure> {
    let mut subscripts = Vec::new();
    for step in &read.steps {
        if let ReadStep::Index(offset) = step {
            let Some(index) = offset.constant.small() else {
                return Ok(None);
            };
            subscripts.push(state.subscript_constant(index)?);
        }
    }
    state.read_from(ReadBase::Value(operand), &read.steps, &subscripts)
}

/// What a `Bool` value gives where it has one truth, read through its truth
/// rows.
enum Given {
    /// A relation that holds there.
    Relation(Relation<ValueId>),
    /// A value of this truth that states no relation there, or not all it
    /// states as one.
    Rest { value: ValueId, holds: bool, stated: Rc<Stated> },
}

/// What holds where the `Bool` value `value` is `holds`: the relations it
/// states, and through its truth rows those of its operands, each operand
/// read once for each truth.
fn given(state: &mut State<'_>, value: ValueId, holds: bool) -> Result<Vec<Given>, StateFailure> {
    let mut found = Vec::new();
    let mut pending = vec![(value, holds)];
    let mut seen = HashSet::new();
    while let Some((at, holds)) = pending.pop() {
        if !seen.insert((at, holds)) {
            continue;
        }
        let stated = stated(state, at)?;
        let gives = match stated.as_ref() {
            Stated::Row { operation, operands } => match (operation, operands.as_slice()) {
                (IrBooleanOperation::Not, [inner]) => {
                    pending.push((*inner, !holds));
                    true
                }
                (IrBooleanOperation::And, [left, right]) if holds => {
                    pending.extend([(*right, true), (*left, true)]);
                    true
                }
                (IrBooleanOperation::Or, [left, right]) if !holds => {
                    pending.extend([(*right, false), (*left, false)]);
                    true
                }
                _ => false,
            },
            Stated::Parts { parts, agrees } if holds == *agrees => {
                found.extend(
                    parts
                        .iter()
                        .filter(|part| part.guards.is_empty())
                        .map(|part| Given::Relation(part.relation.clone())),
                );
                parts.iter().all(|part| part.guards.is_empty())
            }
            Stated::Parts { parts, .. } => match parts.as_slice() {
                [part] if part.guards.is_empty() => {
                    found.push(Given::Relation(part.negation.clone()));
                    true
                }
                _ => false,
            },
            Stated::Unlisted | Stated::Nothing => false,
        };
        if !gives {
            found.push(Given::Rest { value: at, holds, stated });
        }
    }
    Ok(found)
}

/// The facts that hold where the `Bool` value `value` is `holds` [STATE-2]:
/// the relations it states, and through its truth rows those of its
/// operands. A value that states no relation there, or not all it states as
/// one, gives the selection of its truth, its variant atom.
pub(crate) fn facts(state: &mut State<'_>, value: ValueId, holds: bool) -> Result<Vec<Fact>, StateFailure> {
    let mut facts = Vec::new();
    for given in given(state, value, holds)? {
        match given {
            Given::Relation(relation) => facts.push(Fact::Relation(relation)),
            // A truth literal's truth is a constant: where it is `holds` the
            // selection states nothing, and where it is not, a contradiction.
            Given::Rest { value, holds, .. } => {
                let tag = state.tag(value)?;
                let selected = truth_tag(holds);
                if *state.node(tag) != Node::Constant(i128::from(selected)) {
                    facts.push(Fact::Selection {
                        value,
                        selected: Selected::Tag(selected),
                    });
                }
            }
        }
    }
    Ok(facts)
}

/// The relations that hold wherever the `Bool` value `value` is `holds`, as
/// the basis asks for the literals of a condition's relation or of its
/// negation [DER-3, OP-5]: a value that states nothing gives its variant
/// atom, and one that is `holds` in one of several ways gives no more than
/// what is common to them. `None` where a value's parts are not listed, a
/// compiler limit.
pub(crate) fn literals(state: &mut State<'_>, value: ValueId, holds: bool) -> Result<Option<Vec<Relation<ValueId>>>, StateFailure> {
    let mut literals = Vec::new();
    for given in given(state, value, holds)? {
        match given {
            Given::Relation(relation) => literals.push(relation),
            Given::Rest { value, holds, stated } => match stated.as_ref() {
                Stated::Unlisted => return Ok(None),
                Stated::Nothing => {
                    let tag = Sum::term(state.tag(value)?);
                    let selected = Sum::constant(Num::from(i128::from(truth_tag(holds))));
                    literals.push(compare(&tag, Written::Equal, &selected));
                }
                Stated::Row { .. } | Stated::Parts { .. } => {}
            },
        }
    }
    Ok(Some(literals))
}
