//! A trial of the redundancy judgment of branch conditions [OP-5] on the
//! facts of the formal sources, beside the active checker's answers.

use super::derive::{basis, basis_with};
use super::redundancy::{conditions, deciding, spell_fact};
use super::relation::{Relation, Sum, Written, compare};
use super::state::facts::Fact;
use super::state::values::ValueId;
use super::state::{Point, State, StateFailure, truth_tag};
use super::truth::{Stated, stated};
use crate::ir::{IrBooleanOperation, IrFunction, IrTerminator};
use crate::semantic::model::CheckedFunction;
use crate::semantic::obligations::ObligationSubject;

/// What each reading decides of one condition: `None` where it is admitted.
#[derive(Clone, Debug)]
pub(crate) struct Trial {
    /// The index of the condition's record.
    pub(crate) record: usize,
    pub(crate) contradictory: bool,
    /// With a combination split into its ways, as `basis_with` does.
    pub(crate) split: Option<bool>,
    /// With a combination left out of the theory step's literals.
    pub(crate) unsplit: Option<bool>,
    /// By the value's own variant atom.
    pub(crate) atom: Option<bool>,
    pub(crate) unlisted: bool,
    pub(crate) literals: usize,
    pub(crate) relation: String,
    pub(crate) facts: Vec<String>,
}

/// The size past which the trial forms no combination.
const MOST: usize = 16;

struct Former {
    parts: usize,
    unlisted: bool,
}

impl Former {
    /// The relation the `Bool` value `value` states [STATE-2].
    fn relation(&mut self, state: &mut State<'_>, value: ValueId) -> Result<Relation<ValueId>, StateFailure> {
        self.parts += 1;
        if self.parts > MOST {
            return atom(state, value);
        }
        Ok(match stated(state, value)?.as_ref() {
            Stated::Parts { parts, agrees } => {
                self.parts += parts.len();
                if let [part] = parts.as_slice()
                    && part.guards.is_empty()
                {
                    return Ok(if *agrees { part.relation.clone() } else { part.negation.clone() });
                }
                let all = Relation::And(
                    parts
                        .iter()
                        .map(|part| {
                            if part.guards.is_empty() {
                                part.relation.clone()
                            } else {
                                let mut ways = part.guards.iter().map(Relation::denied).collect::<Vec<_>>();
                                ways.push(part.relation.clone());
                                Relation::Or(ways)
                            }
                        })
                        .collect(),
                );
                if *agrees { all } else { Relation::Not(Box::new(all)) }
            }
            Stated::Row { operation, operands } => {
                let mut formed = Vec::new();
                for operand in operands {
                    formed.push(self.relation(state, *operand)?);
                }
                match (operation, formed.as_slice()) {
                    (IrBooleanOperation::Not, [inner]) => Relation::Not(Box::new(inner.clone())),
                    (IrBooleanOperation::And, _) => Relation::And(formed),
                    (IrBooleanOperation::Or, _) => Relation::Or(formed),
                    (IrBooleanOperation::ExclusiveOr, [left, right]) => Relation::Or(vec![
                        Relation::And(vec![left.clone(), Relation::Not(Box::new(right.clone()))]),
                        Relation::And(vec![Relation::Not(Box::new(left.clone())), right.clone()]),
                    ]),
                    _ => return Err(StateFailure("a truth row has another arity".to_owned())),
                }
            }
            Stated::Unlisted => {
                self.unlisted = true;
                atom(state, value)?
            }
            Stated::Nothing => atom(state, value)?,
        })
    }
}

/// The variant atom that `value` holds `True`.
fn atom(state: &mut State<'_>, value: ValueId) -> Result<Relation<ValueId>, StateFailure> {
    let tag = state.tag(value)?;
    Ok(compare(
        &Sum::term(tag),
        Written::Equal,
        &Sum::constant(super::number::Num::from(i128::from(truth_tag(true)))),
    ))
}

/// The literals that hold where `relation` is `positive`; a combination
/// that holds in one of several ways gives none.
fn literals(relation: &Relation<ValueId>, positive: bool, out: &mut Vec<Relation<ValueId>>) {
    match (relation, positive) {
        (Relation::Not(inner), _) => literals(inner, !positive, out),
        (Relation::And(parts), true) | (Relation::Or(parts), false) => {
            for part in parts {
                literals(part, positive, out);
            }
        }
        (Relation::And(parts), false) | (Relation::Or(parts), true) => {
            if let [part] = parts.as_slice() {
                literals(part, positive, out);
            }
        }
        (Relation::True, true) | (Relation::False, false) => {}
        (Relation::True, false) | (Relation::False, true) => out.push(Relation::False),
        (Relation::Atom(_), _) => out.push(if positive {
            relation.clone()
        } else {
            Relation::Not(Box::new(relation.clone()))
        }),
    }
}

/// Whether the literals of `relation`'s negation contradict the facts.
fn unsplit(state: &mut State<'_>, point: Point, facts: &[Fact], relation: &Relation<ValueId>, holds: bool) -> Result<bool, StateFailure> {
    let mut left = Vec::new();
    literals(relation, !holds, &mut left);
    let goal = Relation::Not(Box::new(Relation::And(left)));
    Ok(basis_with(state, point, facts, Some(&goal))?.0)
}

/// Judges every condition of `function` over the facts its sources left.
pub(crate) fn trials(state: &mut State<'_>, form: &IrFunction, function: &CheckedFunction) -> Result<Vec<Trial>, StateFailure> {
    let mut found = Vec::new();
    for at in conditions(form, function) {
        let Some(record) = function
            .obligations
            .iter()
            .position(|record| record.subject == ObligationSubject::Condition && record.site == at.site)
        else {
            continue;
        };
        let IrTerminator::Match { scrutinee, .. } = &form.blocks[at.block.index()].terminator else {
            continue;
        };
        let point = state.end(at.block);
        let value = state.class(*scrutinee)?;
        let mut former = Former { parts: 0, unlisted: false };
        let relation = former.relation(state, value)?;
        let denied = Relation::Not(Box::new(relation.clone()));
        let own = atom(state, value)?;
        let other = Relation::Not(Box::new(own.clone()));
        let facts = state.facts(point)?;
        let mut trial = Trial {
            record,
            contradictory: basis(state, point, None)?,
            split: None,
            unsplit: None,
            atom: None,
            unlisted: former.unlisted,
            literals: former.parts,
            relation: String::new(),
            facts: Vec::new(),
        };
        if !trial.contradictory {
            for (holds, relation_of, own_of) in [(true, &relation, &own), (false, &denied, &other)] {
                if trial.split.is_none() && basis_with(state, point, &facts, Some(relation_of))?.0 {
                    trial.split = Some(holds);
                    trial.facts = deciding(state, point, relation_of)?
                        .iter()
                        .map(|fact| spell_fact(state, form, function, fact))
                        .collect();
                }
                if trial.unsplit.is_none() && unsplit(state, point, &facts, &relation, holds)? {
                    trial.unsplit = Some(holds);
                }
                if trial.atom.is_none() && basis_with(state, point, &facts, Some(own_of))?.0 {
                    trial.atom = Some(holds);
                }
            }
        }
        trial.relation = spell_fact(state, form, function, &Fact::Relation(relation)).chars().take(300).collect();
        found.push(trial);
    }
    Ok(found)
}
