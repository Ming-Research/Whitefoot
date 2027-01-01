//! The corpus test's audit of one function's fact sources: every record of
//! this block's kinds answered, a postcondition's once per exit, a
//! subscript's a postcondition reads at its own exit and a loop header
//! invariant's at least at its base input, or, except for a postcondition's
//! subscript, listed as an unsupported stop; no judgment of places without a
//! record; each of the checker's own records answered; one key per obligation; and every fact naming only
//! values the state interned, comparing integers and the whole values that
//! an equality does not list the parts of.

use std::collections::{HashMap, HashSet};

use super::obligations::{self, ObligationKey, OwnKind, RecordKind};
use super::{Claim, ExitAnswer, Slot, Sources, Unsupported};
use super::{own, separations};
use crate::NodePath;
use crate::semantic::kernel::invariant::boundary;
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::relation::{Atom, RangeClause, Read, Relation};
use crate::semantic::kernel::state::facts::{Fact, Instance};
use crate::semantic::kernel::state::values::ValueId;
use crate::semantic::kernel::state::{Point, State, StateFailure};
use crate::semantic::model::{CheckedFunction, CheckedType};
use crate::semantic::obligations::ObligationSubject;

/// What the audit of one function's sources found.
#[derive(Clone, Debug, Default)]
pub(crate) struct Audit {
    /// Each defect, in words.
    pub(crate) defects: Vec<String>,
    /// Each record listed as an unsupported stop, with why.
    pub(crate) unsupported: Vec<Unsupported>,
    /// How many records of this block's kinds were answered.
    pub(crate) answered: usize,
    /// How many of them were invariant records: a loop header's, a local
    /// one's, or a type invariant's at a call, an exit or a formation.
    pub(crate) invariants: usize,
    /// How many of them were questions about places [EFF-5, REF-2, OP-11].
    pub(crate) separations: usize,
    /// How many of the checker's own records were carried invariants'.
    pub(crate) carried: usize,
    /// How many of the checker's own records the walk judged.
    pub(crate) own: usize,
    /// How many facts a source could not form, and goals owed with no
    /// record that the walk could not form or does not judge yet.
    pub(crate) unformed: usize,
}

/// The audit of `sources`, formed over `state` for `function`.
pub(crate) fn audit(
    state: &mut State<'_>,
    function: &CheckedFunction,
    sources: &Sources,
) -> Result<Audit, StateFailure> {
    let mut audit = Audit::default();
    let form = state.form();
    let owed = obligations::exits_owed(state)?;
    let listed = sources
        .unanswered
        .iter()
        .map(|(record, why)| (*record, why))
        .collect::<HashMap<_, _>>();
    for (index, record) in function.obligations.iter().enumerate() {
        let number =
            u32::try_from(index).map_err(|_| StateFailure("too many records".to_owned()))?;
        let kind = obligations::kind(function, record);
        let answered = match (kind, sources.answers.get(index)) {
            // [OP-5] a condition is judged, or judged elsewhere, and owes no
            // goal.
            (RecordKind::Condition, Some(Slot::Condition(_) | Slot::Unowed)) => continue,
            (
                RecordKind::Postcondition | RecordKind::CarriedPostcondition,
                Some(Slot::Exits(exits)),
            ) => exits.len() == owed.get(&number).copied().unwrap_or(0),
            // [STATE-5] a header invariant is answered at its base input
            // first, and at each next-header input the walk reaches.
            (RecordKind::HeaderInvariant, Some(Slot::Inputs(inputs))) => {
                !inputs.is_empty() && !listed.contains_key(&number)
            }
            // [REL-3, OP-11] the specification's rules do not owe it.
            (RecordKind::CarriedRequirement, Some(Slot::Unowed)) => continue,
            (RecordKind::Postcondition | RecordKind::CarriedPostcondition, _)
            | (
                _,
                Some(Slot::Condition(_) | Slot::Exits(_) | Slot::Inputs(_) | Slot::Unowed) | None,
            ) => {
                audit.defects.push(format!(
                    "record {index} of kind {kind:?} has a slot of another kind"
                ));
                continue;
            }
            (_, Some(Slot::One(_))) => true,
            (_, Some(Slot::Unanswered)) => false,
        };
        if answered {
            audit.answered += 1;
            if matches!(
                kind,
                RecordKind::CarriedRequirement
                    | RecordKind::CarriedPostcondition
                    | RecordKind::Construction
                    | RecordKind::AtomicExit
                    | RecordKind::HeaderInvariant
                    | RecordKind::LocalInvariant
            ) {
                audit.invariants += 1;
            }
            audit.separations += usize::from(kind.separation());
        } else if let Some(why) = listed.get(&number) {
            audit.unsupported.push((*why).clone());
        } else {
            audit.defects.push(format!(
                "record {index} of kind {kind:?} is not answered: {:?}",
                listed.get(&number)
            ));
        }
    }
    for judgment in separations::unrecorded(function) {
        let site = &function.separations[judgment as usize].site;
        audit.defects.push(format!(
            "the judgment {judgment} of places at {site:?} has no record"
        ));
    }
    for (record, why) in sources.unanswered_own() {
        match why {
            Some(why) => audit.unsupported.push(why.clone()),
            None => audit.defects.push(format!(
                "the {:?} record in block {} is not answered",
                record.kind, record.key.point.block.0
            )),
        }
    }
    for own_goal in sources.own_goals() {
        // The shared list has a record of every obligation of the other kinds.
        if own::stands_for(
            own_goal.kind,
            own_goal.carried.as_ref().map(|carried| carried.position),
        )
        .is_none()
        {
            audit.defects.push(format!(
                "a {:?} goal in block {} has no record of the shared list",
                own_goal.kind, own_goal.point.block.0
            ));
        }
        // The goal of a requirement's ranges is the one clause that states
        // ranges alone [REL-4].
        match (own_goal.kind, &own_goal.answer.goal.claim) {
            (OwnKind::RangeEndpoints, Claim::Clause { clause, at, .. }) => {
                check_read(state, *at, &mut audit.defects);
                if !clause.conclusions.is_empty() || clause.endpoints.is_empty() {
                    audit.defects.push(
                        "a goal of a requirement's ranges states other than their reads".to_owned(),
                    );
                }
            }
            (_, claim) => check_claim(state, claim, &mut audit.defects),
        }
    }
    audit.own = sources.own_goals().count();
    audit.carried = sources
        .own_goals()
        .filter(|own_goal| own_goal.kind == OwnKind::CarriedInvariant)
        .count();
    audit.unformed = sources.unformed.len();
    for answer in sources.answers.iter().flat_map(Slot::answers) {
        check_claim(state, &answer.goal.claim, &mut audit.defects);
    }
    if sources.keys.len() != function.obligations.len() {
        audit.defects.push(format!(
            "{} keys for {} records",
            sources.keys.len(),
            function.obligations.len()
        ));
    }
    audit.defects.extend(shared_keys(state, function, sources));
    audit.defects.extend(carried_records(function, sources));
    for block in state.order().to_vec() {
        let length = form
            .blocks
            .get(block)
            .map_or(0, |block| block.instructions.len());
        for fact in &state.facts_at(Point::at(block, length)?)? {
            check_fact(state, fact, &mut audit.defects);
        }
    }
    Ok(audit)
}

/// Each record of a type's invariant that no goal of the carried set answers
/// [REL-3, INV-2]: one no member of its identity is owed at its site for, and
/// one with an answer that is not the answer of a goal under its key.
fn carried_records(function: &CheckedFunction, sources: &Sources) -> Vec<String> {
    let mut defects = sources
        .unmatched
        .iter()
        .map(|record| format!("the type invariant of record {record} is not owed at its site"))
        .collect::<Vec<_>>();
    let members = sources
        .own_goals()
        .filter_map(|goal| Some((&goal.carried.as_ref()?.key, goal.answer.order)))
        .collect::<HashSet<_>>();
    for ((record, key), slot) in function
        .obligations
        .iter()
        .zip(&sources.keys)
        .zip(&sources.answers)
    {
        if !obligations::kind(function, record).carried() {
            continue;
        }
        let orders = match slot {
            Slot::One(answer) => vec![answer.order],
            Slot::Exits(exits) => exits
                .iter()
                .filter_map(|exit| match exit {
                    ExitAnswer::Judged { answer, .. } => Some(answer.order),
                    ExitAnswer::NotSelected { .. } => None,
                })
                .collect(),
            _ => Vec::new(),
        };
        if orders.iter().any(|order| !members.contains(&(key, *order))) {
            defects.push(format!(
                "the record of {key:?} has an answer no goal of its identity gives"
            ));
        }
    }
    defects
}

/// Each key two obligations share [DIAG-2]: two records, or two goals the walk
/// formed. A carried record and the goal that answers it are one obligation,
/// so a goal shares a key with such a record alone. An obligation owed at several edges
/// has one key and one answer for each edge, so there the key and the edge
/// together are met once: the edges that leave an atomic block, each of which
/// has its record, and the function's exits, at each of which a carried
/// invariant has its goal.
fn shared_keys(state: &State<'_>, function: &CheckedFunction, sources: &Sources) -> Vec<String> {
    let mut defects = Vec::new();
    let mut recorded: HashSet<(&ObligationKey, Option<NodePath>)> = HashSet::new();
    let mut keys: HashSet<&ObligationKey> = HashSet::new();
    for (key, record) in sources.keys.iter().zip(&function.obligations) {
        let edge = match record.subject {
            ObligationSubject::AtomicExit { .. } => Some(record.site.clone()),
            _ => None,
        };
        if !recorded.insert((key, edge)) {
            defects.push(format!("two records share the key {key:?}"));
        }
        if !obligations::kind(function, record).carried() {
            keys.insert(key);
        }
    }
    for (key, slot) in sources.keys.iter().zip(&sources.answers) {
        if let Slot::Exits(exits) = slot {
            let mut left = HashSet::new();
            for exit in exits {
                if !left.insert(boundary::leaving(state, exit.point())) {
                    defects.push(format!(
                        "the obligation {key:?} is answered twice at one exit"
                    ));
                }
            }
        }
    }
    let mut seen = HashSet::new();
    for goal in sources.own_goals() {
        match &goal.carried {
            Some(carried) => {
                if keys.contains(&carried.key) || !seen.insert((&carried.key, &carried.exit)) {
                    defects.push(format!(
                        "two goals or a goal and another record share the key {carried:?}"
                    ));
                }
            }
            None if goal.kind == OwnKind::CarriedInvariant => {
                defects.push("a carried invariant's goal has no identity".to_owned());
            }
            None => {}
        }
    }
    defects
}

fn check_fact(state: &State<'_>, fact: &Fact, defects: &mut Vec<String>) {
    for value in fact.values() {
        if !state.interned(value) {
            defects.push(format!(
                "a fact names the value {} the state never interned",
                value.0
            ));
        }
    }
    match fact {
        Fact::Relation(relation) | Fact::Bound { relation } | Fact::Measured { relation } => {
            check_relation(state, relation, defects)
        }
        Fact::Guarded { fact, .. } => check_fact(state, fact, defects),
        Fact::When { guard, fact } => {
            check_fact(state, guard, defects);
            check_fact(state, fact, defects);
        }
        Fact::Clause { clause, at, .. } | Fact::Instance(Instance { clause, at, .. }) => {
            check_clause(state, clause, *at, defects);
        }
        Fact::Selection { .. } | Fact::Family { .. } => {}
    }
}

/// A goal's claim: a relation over integers, or a range clause read at a
/// reachable point that concludes something.
fn check_claim(state: &State<'_>, claim: &Claim, defects: &mut Vec<String>) {
    match claim {
        Claim::Relation(relation) => check_relation(state, relation, defects),
        Claim::Defined(check) => {
            if !check
                .selection
                .steps
                .last()
                .is_some_and(|step| step.conditions().contains(&check.condition))
            {
                defects.push("a read obligation does not match its selection".to_owned());
            }
        }
        Claim::Clause { clause, at, .. } | Claim::Instance(Instance { clause, at, .. }) => {
            check_clause(state, clause, *at, defects);
        }
        Claim::Separation(_) => {}
    }
}

fn check_clause(
    state: &State<'_>,
    clause: &RangeClause<Read>,
    at: Point,
    defects: &mut Vec<String>,
) {
    check_read(state, at, defects);
    if clause.conclusions.is_empty() {
        defects.push("a range clause concludes nothing".to_owned());
    }
}

/// A range clause is read where the walk arrives.
fn check_read(state: &State<'_>, at: Point, defects: &mut Vec<String>) {
    if !state.reachable(at.block) {
        defects.push(format!(
            "a range clause is read at block {}, which is not reached",
            at.block.0
        ));
    }
}

fn check_relation(state: &State<'_>, relation: &Relation<ValueId>, defects: &mut Vec<String>) {
    match relation {
        Relation::True | Relation::False | Relation::Atom(Atom::Domain(_)) => {}
        Relation::Not(inner) => check_relation(state, inner, defects),
        Relation::And(parts) | Relation::Or(parts) => {
            for part in parts {
                check_relation(state, part, defects);
            }
        }
        Relation::Xor(sides) => {
            for side in sides.iter() {
                check_relation(state, side, defects);
            }
        }
        Relation::Atom(Atom::Compare(atom)) => {
            for (value, _) in atom.terms() {
                // A value of an integer type parameter is an integer of the
                // type the instance gives it, and one of any other type
                // parameter is taken as an integer [REL-3].
                if let Some(ty) = state.type_of(*value)
                    && !matches!(
                        ty,
                        CheckedType::Integer(_)
                            | CheckedType::GenericInt(_)
                            | CheckedType::Generic(_)
                    )
                {
                    defects.push(format!("a comparison reads a value of type {ty:?}"));
                }
            }
        }
        Relation::Atom(Atom::Whole(atom)) => {
            for operand in atom.operands() {
                let value = match operand.terms.as_slice() {
                    [(value, coefficient)]
                        if *coefficient == Num::ONE && operand.constant.is_zero() =>
                    {
                        *value
                    }
                    _ => {
                        defects.push(format!(
                            "a whole equality compares {operand:?}, which is no one value"
                        ));
                        continue;
                    }
                };
                // Only an array is compared whole, but where the parts are
                // past the ceiling [REL-1, DER-2].
                if let Some(ty) = state.type_of(value)
                    && !atom.unlisted()
                    && !matches!(ty, CheckedType::Array { .. })
                {
                    defects.push(format!("a whole equality compares a value of type {ty:?}"));
                }
            }
        }
    }
}
