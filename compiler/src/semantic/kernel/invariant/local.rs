//! [REL-3, PRF-1] a local invariant: owed at its point, its instance over
//! the current values derived in the entering state, and a fact from the
//! next point on once derived. One with a written certificate that is not
//! derived without it stops: the certificate block judges its steps
//! (`certificate::judge`), and the walk hands it no certificate.

use super::super::derive::Outcome;
use super::super::relation::Formed as FormedRelation;
use super::super::sources::contracts::Binder;
use super::super::sources::derivation::Derivation;
use super::super::sources::obligations::{Formed, RecordKind};
use super::super::sources::{Claim, Goal, Slot, Unsupported, Walk, payloads};
use super::super::state::facts::Fact;
use super::super::state::{Point, State, StateFailure};
use crate::semantic::SemanticRule;

/// Answers the local invariant record `record` owed at `point`, and adds
/// its relation from the next point where it is derived.
pub(crate) fn record(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    point: Point,
    record: u32,
) -> Result<(), StateFailure> {
    let (function, contracts) = (walk.context.function, walk.context.contracts);
    let Some(entry) = function.obligations.get(record as usize) else {
        return Err(StateFailure(format!("record {record} is not the function's")));
    };
    let Some(contract) = contracts.local_invariant(function.id, &entry.site) else {
        walk.stop(record, Unsupported::NoContract);
        return Ok(());
    };
    let relation = match &contract.formed {
        Ok(relation) => relation,
        Err(why) => {
            walk.stop(record, Unsupported::Unformed(why.clone()));
            return Ok(());
        }
    };
    let (claim, fact) = match relation {
        FormedRelation::Plain(relation) => match (Binder::Body { at: point, results: None }).instance(state, relation)? {
            Ok(instance) => (Claim::Relation(instance.clone()), Fact::Relation(instance)),
            Err(unsupported) => {
                walk.stop(record, unsupported);
                return Ok(());
            }
        },
        FormedRelation::Forall(clause) => (
            Claim::Clause {
                clause: clause.clone(),
                at: point,
                roots: Vec::new(),
            },
            Fact::Clause {
                clause: clause.clone(),
                at: point,
                roots: Vec::new(),
            },
        ),
    };
    let formed = Formed {
        kind: RecordKind::LocalInvariant,
        goal: Goal {
            claim,
            assuming: Vec::new(),
        },
        guarded: None,
        site: Some(entry.site.clone()),
        clause: Some(contract.spelling.clone()),
        drafts: Vec::new(),
    };
    let Some(judged) = derivation.judge(state, point, &formed.goal)? else {
        walk.stop(record, Unsupported::RangeClause);
        return Ok(());
    };
    let proved = judged.outcome == Outcome::Proved;
    if !proved && entry.rule == SemanticRule::Prf1 {
        walk.stop(record, Unsupported::Certificate);
        return Ok(());
    }
    let payload = payloads::payload(walk, state, point, &formed, &judged)?;
    let answer = walk.answer(state, derivation, point, formed.goal, judged.outcome, payload)?;
    if let Some(slot) = walk.sources.answers.get_mut(record as usize) {
        *slot = Slot::One(Box::new(answer));
    }
    if proved {
        let after = Point {
            block: point.block,
            index: point.index + 1,
        };
        Walk::publish(state, derivation, point, after, vec![fact])?;
    }
    Ok(())
}
