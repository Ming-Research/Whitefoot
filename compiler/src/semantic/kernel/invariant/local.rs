//! [REL-3, PRF-1] a local invariant: owed at its point, its instance over
//! the current values derived in the entering state, and a fact from the
//! next point on once derived. One with a written certificate is derived
//! with its steps instead (`certificate::judge`): it holds where its
//! certificate holds, and the walk keeps the certificate's verdict.
//!
//! The bound of each subscript the invariant reads is owed at the same
//! point, before the invariant [REL-3, REL-4, REL-6]. A certificate's own
//! judgment owes those its comparison steps read [PRF-1], so its verdict
//! answers their records; one with no verdict leaves them unanswered.

use super::super::certificate::recording::NotPosed;
use super::super::certificate::{self, Outcome as Certificate, Target};
use super::super::derive::Outcome;
use super::super::relation::{Formed as FormedRelation, Relation};
use super::super::sources::contracts::{Binder, Contract, clause_measures, owed_reads, relation_bounds, selection_goal};
use super::super::sources::derivation::Derivation;
use super::super::sources::obligations::{Formed, RecordKind};
use super::super::sources::own::OwnKey;
use super::super::sources::{Certified, Claim, Goal, Slot, Unsupported, Walk, payloads};
use super::super::state::facts::{ClauseName, Fact};
use super::super::state::{Point, State, StateFailure};
use crate::NodePath;
use crate::semantic::obligations::OwedIn;
use crate::semantic::{RelationPlace, SemanticRule};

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
    let binder = Binder::Body { at: point, results: None };
    let mut bounded = true;
    for (read, subscript) in owed_reads(function, contract, RelationPlace::LocalInvariant, &entry.site) {
        let formed = relation_bounds(walk, state, &binder, RelationPlace::LocalInvariant, contract, subscript, &[])?;
        let answer = walk.answered(state, derivation, point, read, formed)?;
        bounded &= answer.as_ref().is_some_and(|answer| answer.outcome == Outcome::Proved);
        if let Some(answer) = answer {
            walk.sources.answers[read as usize] = Slot::One(Box::new(answer));
        }
    }
    // One the active checker has no form of has no record of its reads.
    let moved = if contract.moved { contract.selections() } else { Vec::new() };
    for (read, selection) in moved.into_iter().enumerate() {
        let formed = selection_goal(walk, state, &binder, RelationPlace::LocalInvariant, contract, selection, &[])?;
        bounded &= walk.draft_bound(state, derivation, OwnKey::read(point, &contract.node, read), formed)?;
    }
    let (claim, fact) = match relation {
        FormedRelation::Plain(relation) => match binder.instance(state, relation)? {
            Ok(instance) => {
                payloads::name_reads(walk, state, point, &contract.reads)?;
                (Claim::Relation(instance.clone()), Fact::Relation(instance))
            }
            Err(unsupported) => {
                walk.stop(record, unsupported);
                return Ok(());
            }
        },
        FormedRelation::Forall(clause) => {
            binder.state_measures(state, clause_measures(clause))?;
            (
                Claim::Clause {
                    clause: clause.clone(),
                    at: point,
                    roots: Vec::new(),
                },
                Fact::Clause {
                    name: ClauseName::Unnamed,
                    clause: clause.clone(),
                    at: point,
                    roots: Vec::new(),
                },
            )
        }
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
        relation: None,
        stated: None,
    };
    // [INV-1, PRF-1] a local invariant with a written `use` block is a
    // certificate. Its record is not PRF-1's where every step names a fact
    // only the draft's checker forms.
    let written = entry.rule == SemanticRule::Prf1 || walk.context.contracts.certificate(function.id, &entry.site).is_some();
    let (outcome, payload) = if written {
        match certified(walk, state, derivation, point, record, (&entry.site, contract), &formed)? {
            Some(answered) => {
                for (slot, record) in walk.sources.answers.iter_mut().zip(&function.obligations) {
                    if record.owed_in == OwedIn::CertificateStep
                        && record.site.components().starts_with(entry.site.components())
                    {
                        *slot = Slot::Certified;
                    }
                }
                answered
            }
            None => return Ok(()),
        }
    } else {
        let Some(judged) = derivation.judge(state, point, &formed.goal)? else {
            walk.stop(record, Unsupported::RangeClause);
            return Ok(());
        };
        let payload = payloads::payload(walk, state, point, &formed, &judged)?;
        (judged.outcome, payload)
    };
    let proved = outcome == Outcome::Proved;
    let answer = walk.answer(state, derivation, point, formed.goal, outcome, payload)?;
    if let Some(slot) = walk.sources.answers.get_mut(record as usize) {
        *slot = Slot::One(Box::new(answer));
    }
    // [PAR-1] in a member judged alone the fact rests on its bounds too.
    if proved && (bounded || !walk.context.judged_alone(state, point)) {
        let after = Point {
            block: point.block,
            index: point.index + 1,
        };
        Walk::publish(state, after, vec![fact]);
    }
    Ok(())
}

/// A local invariant's outcome and payload.
type Answered = (Outcome, Option<payloads::Payload>);

/// The outcome and payload of a local invariant whose certificate is
/// judged at `point` [PRF-1], the certificate's verdict kept: proved where
/// the certificate holds, the target's outcome and REL-6's payload where
/// the steps hold and do not derive it, and open, with no payload of its
/// own, where the certificate is rejected. In a member judged alone a
/// step that names a range fact the member does not have leaves the
/// invariant open, with no verdict kept. `None`, the record stopped, where
/// the certificate is not judged.
fn certified(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    point: Point,
    record: u32,
    (site, contract): (&NodePath, &Contract),
    formed: &Formed,
) -> Result<Option<Answered>, StateFailure> {
    let stop = |walk: &mut Walk<'_>, why: String| -> Result<Option<Answered>, StateFailure> {
        walk.stop(record, Unsupported::Certificate(why));
        Ok(None)
    };
    let Claim::Relation(goal) = &formed.goal.claim else {
        return stop(walk, "its target is a range clause".to_owned());
    };
    let (function, contracts) = (walk.context.function, walk.context.contracts);
    let Some(written) = contracts.certificate(function.id, site) else {
        return stop(walk, "the unit's contract table holds no certificate for it".to_owned());
    };
    let verdict = match contracts.steps(function.id, written) {
        // A step that names a fact the member judged alone does not have
        // is not derived in it. A fact missing because a source could not
        // form it is listed there with why.
        Ok(steps)
            if walk.context.judged_alone(state, point) && certificate::names_absent_fact(state, point, &steps)? =>
        {
            return Ok(Some((Outcome::Open { undecided: Vec::new() }, None)));
        }
        Ok(steps) => {
            // Each part of a conjunction spelled by the one renderer of
            // relations, as REL-6's payload names the first not derived.
            let parts = match goal {
                Relation::And(parts) => parts
                    .iter()
                    .map(|part| payloads::spell_relation(walk, state, point, part))
                    .collect::<Result<_, _>>()?,
                _ => vec![contract.spelling.clone()],
            };
            let target = Target {
                node: written.invariant.clone(),
                spelling: contract.spelling.clone(),
                parts,
                goal: goal.clone(),
            };
            Ok(certificate::judge(state, derivation, point, &target, &steps, walk.context.names.judged_at_template)?)
        }
        Err(not_posed) => Err(not_posed),
    };
    walk.sources.certificates.push(Certified {
        name: written.name.clone(),
        node: written.invariant.clone(),
        verdict: verdict.clone(),
    });
    Ok(Some(match verdict {
        Ok(Certificate::Holds) => (Outcome::Proved, None),
        Ok(Certificate::TargetNotDerived(judged)) => {
            let payload = payloads::payload(walk, state, point, formed, &judged)?;
            (judged.outcome, payload)
        }
        Ok(Certificate::Rejected(_)) => (Outcome::Open { undecided: Vec::new() }, None),
        Ok(Certificate::Unsupported { stage, why }) => return stop(walk, format!("{why}, {}", stage.words())),
        Err(NotPosed::Retired(retired)) => {
            return stop(walk, format!("a step written {retired:?}, which the draft's grammar does not admit"));
        }
    }))
}
