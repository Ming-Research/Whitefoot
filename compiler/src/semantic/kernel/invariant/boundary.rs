//! [REL-3, INV-2] a type's invariants at a function's boundary and at a
//! formation: each invariant a parameter's type, or its referent, carries
//! is a requirement after the written ones, a fact from the entry and a goal
//! at each call; each one a result's type or a written reference's referent
//! carries is a postcondition after the written ones, a goal at each exit
//! and a fact after each call of a function whose definition the build does
//! not supply; each one a formed value's type carries is a goal at its
//! formation; and each one a shared object's state carries is a fact where an
//! atomic statement holds it, a goal at each edge that leaves the statement's
//! block [SHARE-2], and a fact where a close hands the state back [STATE-2].
//! At a boundary they are in parameter or result order, then in
//! the carried set's order.
//!
//! One list drives every goal: [`super::positions`] gives a site's positions, and each invariant
//! the type at one carries is a member ([`Owed`]) with an identity of its own
//! ([`super::identity`]), judged where the site is reached as a record of the checker's own
//! ([`super::super::sources::own`]), which is formed from the positions apart from the walk. The
//! front end forms a shared record for some of the members: a struct's own plain invariants, and an
//! enum's payload struct's at a call and an exit. Such a record poses no goal; the member of its
//! identity gives its answer, and a record no member answers stops the compile.

use std::sync::Arc;

use super::super::relation::{Formed as FormedRelation, Read, Relation, Root, Step, Version};
use super::super::sources::branches::where_variant;
use super::super::sources::contracts::{Binder, Results, clause_roots, may_hold, next_call};
use super::super::sources::derivation::Derivation;
use super::super::sources::obligations::{Formed, RecordKind, Stated, exit_statement};
use super::super::sources::own::{OwnKey, OwnSlot};
use super::super::sources::payloads;
use super::super::sources::{Answer, CarriedAt, Claim, ExitAnswer, Goal, Slot, Unsupported, Walk};
use super::super::state::facts::{ClauseName, Fact, Selected};
use super::super::state::values::ValueId;
use super::super::state::{Point, State, StateFailure};
use super::identity::{self, CarriedIdentity, Position};
use super::limit::CarriedSet;
use super::limit::Owner;
use super::positions::{self, Handed, Taken};
use super::{Carried, Subject, lift, naming, part};
use crate::NodePath;
use crate::diagnostic_repairs::DESCRIBED_OPEN;
use crate::ir::{
    IrAnalysisCall, IrAnalysisInstruction, IrBlock, IrInstruction, IrProof, IrRegionId, IrRootId,
    IrValueId,
};
use crate::lowering::{WaitSiteKind, wait_sites};
use crate::semantic::calls::EntailmentCallee;
use crate::semantic::model::{
    CheckedFunction, CheckedNominalKind, CheckedType, FunctionId, NominalId,
};

/// One carried invariant a site owes or gives: the value it is read of, and
/// which obligation of the site it is.
#[derive(Clone, Debug)]
pub(crate) struct Owed {
    pub(crate) subject: Subject,
    pub(crate) carried: Carried,
    pub(crate) identity: CarriedIdentity,
    /// What carries it at the position.
    owner: Owner,
}

/// Each invariant `owner` carries, read of `subject` through `within`, the steps
/// from the subject to the value at `position`.
fn owed_of(
    walk: &Walk<'_>,
    state: &State<'_>,
    owner: impl Into<Owner>,
    subject: &Subject,
    position: Position,
    within: &[Step],
) -> Result<Vec<Owed>, StateFailure> {
    let owner = owner.into();
    match &*walk.context.contracts.carried(owner, state.types()) {
        CarriedSet::Within(carried) => Ok(carried
            .iter()
            .map(|carried| Owed {
                subject: subject.clone(),
                owner,
                identity: CarriedIdentity {
                    position,
                    path: carried.path.clone(),
                    ordinal: carried.ordinal,
                },
                carried: Carried {
                    path: within.iter().chain(&carried.path).cloned().collect(),
                    ..carried.clone()
                },
            })
            .collect()),
        // The limit is judged at each position before any source is formed.
        CarriedSet::Over(_) => Err(StateFailure(
            "a type at a position is over INV-2's limit".to_owned(),
        )),
    }
}

/// The invariants the results `handed` carry, in result order, read of the
/// one value the function hands back.
fn owed_of_results(
    walk: &Walk<'_>,
    state: &State<'_>,
    handed: Vec<Handed>,
) -> Result<Vec<Owed>, StateFailure> {
    let subject = Subject {
        root: Root::Result(0),
        version: Version::Exit,
        referent: false,
    };
    let mut owed = Vec::new();
    for Handed {
        ordinal,
        ty,
        within,
    } in handed
    {
        owed.extend(owed_of(
            walk,
            state,
            ty,
            &subject,
            Position::Result(ordinal),
            &within,
        )?);
    }
    Ok(owed)
}

/// The invariants the parameter `taken` carries at `position`, read of it at
/// `version`.
fn owed_of_parameter(
    walk: &Walk<'_>,
    state: &State<'_>,
    taken: Taken,
    version: Version,
    position: Position,
) -> Result<Vec<Owed>, StateFailure> {
    let subject = Subject {
        root: Root::Parameter(taken.ordinal),
        version,
        referent: taken.referent(),
    };
    owed_of(walk, state, taken.owner, &subject, position, &[])
}

/// The invariants the referents `written` carry at their exit versions, in
/// parameter order.
fn owed_of_written(
    walk: &Walk<'_>,
    state: &State<'_>,
    written: impl Iterator<Item = positions::Taken>,
) -> Result<Vec<Owed>, StateFailure> {
    let mut owed = Vec::new();
    for taken in written {
        owed.extend(owed_of_parameter(
            walk,
            state,
            taken,
            Version::Exit,
            Position::Parameter(taken.ordinal),
        )?);
    }
    Ok(owed)
}

/// The row of `function`, whose parameters' types and writes its positions
/// are.
fn row_of<'f>(
    state: &State<'f>,
    function: FunctionId,
) -> Result<&'f EntailmentCallee, StateFailure> {
    state
        .callee(function)
        .ok_or_else(|| StateFailure(format!("function {} has no callee row", function.0)))
}

/// The type of the value `content`, a position's: a position whose type the
/// form does not give would owe nothing in silence, so it fails the state.
fn type_at(state: &State<'_>, content: IrValueId) -> Result<CheckedType, StateFailure> {
    positions::content_type(state.form(), content).ok_or_else(|| {
        StateFailure("the value at a carried position has no checked type".to_owned())
    })
}

/// The statement by which the function is left at `end`, the end of a block
/// that returns: a `return`, or a propagation's error edge [ERR-3].
pub(crate) fn leaving(state: &State<'_>, end: Point) -> Option<NodePath> {
    let form = state.form();
    let mut region = Some(
        form.blocks
            .get(end.block.index())?
            .origins
            .last()?
            .statement,
    );
    while let Some(current) = region.and_then(|id| form.analysis.regions.get(id.index())) {
        if let Some(node) = current.node {
            return form.analysis.nodes.get(node.index()).cloned();
        }
        region = current.parent;
    }
    None
}

/// Whether one of two nodes is at or below the other: a record names a
/// construct by its carrier.
fn nested(node: &NodePath, other: &NodePath) -> bool {
    node.components().starts_with(other.components())
        || other.components().starts_with(node.components())
}

/// The relation `owed` asserts, its invariant lifted to its path below its
/// subject.
fn lifted(owed: &Owed) -> Result<FormedRelation<Read>, Unsupported> {
    lift(&owed.carried, &owed.subject).map_err(Unsupported::Unformed)
}

/// The claim `owed` poses under `binder`.
fn claim(
    state: &mut State<'_>,
    owed: &Owed,
    binder: &Binder<'_>,
) -> Result<Result<Claim, Unsupported>, StateFailure> {
    Ok(match lifted(owed) {
        Err(unsupported) => Err(unsupported),
        Ok(FormedRelation::Plain(relation)) => {
            binder.instance(state, &relation)?.map(Claim::Relation)
        }
        Ok(FormedRelation::Forall(clause)) => {
            clause_roots(state, binder, &clause)?.map(|roots| Claim::Clause {
                clause,
                at: binder.at(),
                roots,
            })
        }
    })
}

/// The one variant a lifted invariant is owed under, with the read of the
/// value that holds it: where its path has exactly one payload step and no
/// subscript, and the invariant no binder or guard of its own. Any other
/// clause carries its conditions in the definedness of its reads.
fn carrying_variant(lifted: &FormedRelation<Read>) -> Option<(Read, u32)> {
    let FormedRelation::Forall(clause) = lifted else {
        return None;
    };
    let ([read], [], []) = (
        clause.path_reads.as_slice(),
        clause.binders.as_slice(),
        clause.guards.as_slice(),
    ) else {
        return None;
    };
    let mut found = None;
    for (position, step) in read.steps.iter().enumerate() {
        match step {
            Step::Index(_) => return None,
            Step::Payload { variant, .. } => {
                if found.is_some() {
                    return None;
                }
                found = Some((position, *variant));
            }
            _ => {}
        }
    }
    let (position, variant) = found?;
    let holder = Read {
        steps: read.steps[..position].to_vec(),
        ..read.clone()
    };
    Some((holder, variant))
}

/// [REL-6] what an exit's goal of a value that is `variant` assumes: the
/// variant, and what holds of the value where it holds it.
fn where_carried(
    state: &mut State<'_>,
    point: Point,
    value: ValueId,
    variant: u32,
) -> Result<Vec<Fact>, StateFailure> {
    let mut assuming = vec![Fact::Selection {
        value,
        selected: Selected::Tag(variant),
    }];
    assuming.extend(where_variant(state, point, value, variant)?);
    Ok(assuming)
}

/// The fact `owed` gives under `binder`, holding from `at`: where one
/// variant carries the invariant, its relation while the value holds that
/// variant, the form a routed postcondition's fact has, which a join of the
/// value reads of each input [CALL-6, DER-1].
fn fact(
    state: &mut State<'_>,
    owed: &Owed,
    binder: &Binder<'_>,
    at: Point,
) -> Result<Result<Fact, Unsupported>, StateFailure> {
    let lifted = match lifted(owed) {
        Ok(lifted) => lifted,
        Err(unsupported) => return Ok(Err(unsupported)),
    };
    if let Some((holder, variant)) = carrying_variant(&lifted)
        && let FormedRelation::Forall(clause) = &lifted
    {
        let Some(value) = binder.resolve(state, &holder)? else {
            return Ok(Err(Unsupported::NoValue(format!("{holder:?}"))));
        };
        let relation = match clause.conclusions.as_slice() {
            [only] => only.clone(),
            several => Relation::And(several.to_vec()),
        };
        return Ok(binder
            .instance(state, &relation)?
            .map(|relation| Fact::When {
                guard: Box::new(Fact::Selection {
                    value,
                    selected: Selected::Tag(variant),
                }),
                fact: Box::new(Fact::Relation(relation)),
            }));
    }
    Ok(match lifted {
        FormedRelation::Plain(relation) => binder.instance(state, &relation)?.map(Fact::Relation),
        FormedRelation::Forall(clause) => clause_roots(state, binder, &clause)?.map(|roots| {
            let name = match &owed.carried.invariant.formed {
                Ok(FormedRelation::Forall(declared)) => ClauseName::Carried {
                    declared: Arc::new(declared.clone()),
                    part: part(&owed.carried, &owed.subject),
                },
                // The lift gave a comparison its path's conditions, and a
                // step names no range fact by it.
                Ok(FormedRelation::Plain(_)) | Err(_) => ClauseName::Unnamed,
            };
            Fact::Clause {
                name,
                clause,
                at,
                roots,
            }
        }),
    })
}

/// The goal of `owed` under `binder`, posed by `kind` at `site`.
fn formed(
    state: &mut State<'_>,
    owed: &Owed,
    binder: &Binder<'_>,
    kind: RecordKind,
    site: Option<NodePath>,
    guarded: Option<(usize, usize)>,
) -> Result<Result<Formed, Unsupported>, StateFailure> {
    Ok(claim(state, owed, binder)?.map(|claim| Formed {
        kind,
        goal: Goal {
            claim,
            assuming: Vec::new(),
        },
        guarded,
        site,
        clause: Some(owed.carried.invariant.spelling.clone()),
        relation: Some(owed.carried.invariant.node.clone()),
        stated: None,
    }))
}

/// A record of a carried obligation the walk met, until the position it is
/// owed at is judged: the member of its identity there answers it.
#[derive(Clone, Debug)]
pub(crate) struct Pending {
    record: u32,
    identity: CarriedIdentity,
    /// The point the record is met at, which its answer at an exit names.
    point: Point,
}

/// A site a record of a carried obligation is answered at: its block and
/// index, and for an edge that leaves an atomic block that statement's region,
/// since a `return` in the block leaves both the block and the function.
pub(crate) type SiteKey = (usize, usize, Option<IrRegionId>);

/// Keeps `record`, a carried record the walk meets at `point`, for the site
/// that judges its member: the next call of its callee, the formation of its
/// construct, the end of the block that leaves the function, or the edge that
/// leaves its atomic block. Its goal is the member's, so none is formed here;
/// a record that guards no site is unanswered.
pub(crate) fn meet(
    walk: &mut Walk<'_>,
    state: &State<'_>,
    point: Point,
    record: u32,
) -> Result<(), StateFailure> {
    let function = walk.context.function;
    let entry = function
        .obligations
        .get(record as usize)
        .ok_or_else(|| StateFailure(format!("record {record} is not the function's")))?;
    let (node, identity) = identity::of_record(function, walk.context.contracts, entry)
        .ok_or_else(|| {
            StateFailure(format!(
                "record {record} is of no type invariant of the unit"
            ))
        })?;
    let block = point.block.index();
    let site = match identity.position {
        Position::Argument { callee, .. } if positions::exchanges(row_of(state, callee)?) => {
            if let Some(slot) = walk.sources.answers.get_mut(record as usize) {
                *slot = Slot::Unowed;
            }
            return Ok(());
        }
        Position::Argument { callee, .. } => next_call(state, point)
            .filter(|(_, _, call)| call.callee == callee)
            .map(|(index, _, _)| (block, index, None)),
        Position::Formed => {
            formation(walk, state, point, &entry.site, &identity).map(|index| (block, index, None))
        }
        Position::Result(_) | Position::Parameter(_) => {
            Some((block, state.end(point.block).index, None))
        }
        Position::Target(_) => walk
            .edges
            .iter()
            .find(|edge| edge.statement == node && edge.leaves == entry.site)
            .map(|edge| {
                (
                    edge.point.block.index(),
                    edge.point.index,
                    Some(edge.atomic),
                )
            }),
    };
    let Some(site) = site else {
        walk.stop(record, Unsupported::NoInstruction);
        return Ok(());
    };
    walk.pending.entry(site).or_default().push(Pending {
        record,
        identity,
        point,
    });
    Ok(())
}

/// The first formation after `point` in its block that builds the construct
/// at `site`, owes `identity` and is no other record's of that identity.
fn formation(
    walk: &Walk<'_>,
    state: &State<'_>,
    point: Point,
    site: &NodePath,
    identity: &CarriedIdentity,
) -> Option<usize> {
    let block = point.block;
    let ir = state.form().blocks.get(block.index())?;
    ir.instructions
        .iter()
        .enumerate()
        .skip(point.index + 1)
        .find_map(|(index, instruction)| {
            let IrInstruction::Analysis(IrAnalysisInstruction::Construct { nominal, .. }) =
                instruction
            else {
                return None;
            };
            let taken = walk
                .pending
                .get(&(block.index(), index, None))
                .is_some_and(|pending| pending.iter().any(|pending| pending.identity == *identity));
            let built = !taken
                && state
                    .site(Point { block, index })
                    .is_some_and(|node| nested(&node, site));
            let owes = || {
                formed_value(walk, state, *nominal)
                    .is_ok_and(|owed| owed.iter().any(|owed| owed.identity == *identity))
            };
            (built && owes()).then_some(index)
        })
}

/// Lists each record kept for `point` as unanswered for `why`, where the site
/// there is not judged.
pub(crate) fn unjudged(walk: &mut Walk<'_>, point: Point, why: &Unsupported) {
    walk.settle_at(point, &OwnSlot::Unanswered(why.clone()));
    for pending in walk
        .pending
        .remove(&(point.block.index(), point.index, None))
        .unwrap_or_default()
    {
        walk.stop(pending.record, why.clone());
    }
}

/// Where a carried set is judged.
struct Site {
    point: Point,
    kind: RecordKind,
    /// The atomic statement whose block an edge leaves.
    atomic: Option<IrRegionId>,
    /// The construct that owes the set, which a rejection names: the call, the
    /// formation, or the statement that leaves the function or the atomic
    /// block [REL-3].
    node: Option<NodePath>,
    /// The node a member is an obligation of where its position declares none.
    of: Option<NodePath>,
    /// The statement by which this exit or edge leaves, where the obligation
    /// is answered at each.
    leaves: Option<NodePath>,
}

/// The instance of `owed` over the name the value `site` owes it of has there.
fn stated(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    site: &Site,
    owed: &Owed,
) -> Result<Option<Stated>, StateFailure> {
    let text =
        |node: Option<&NodePath>| node.and_then(|node| payloads::node_text(walk, state, node));
    let (construct, leaves) = (text(site.node.as_ref()), text(site.leaves.as_ref()));
    let mut rebound = false;
    let carrier = match owed.identity.position {
        Position::Argument { parameter, .. } => {
            construct.and_then(|call| naming::argument(&call, parameter, owed.subject.referent))
        }
        Position::Result(ordinal) => leaves.and_then(|leaves| naming::returned(&leaves, ordinal)),
        Position::Parameter(parameter) => {
            naming::referent(state, walk.context.function, parameter, site.point)?
        }
        Position::Target(target) => {
            rebound = walk
                .holds
                .iter()
                .find(|hold| Some(hold.atomic) == site.atomic && hold.target == target)
                .is_some_and(|hold| {
                    state.content_at(hold.binding, site.point) != Some(hold.reference)
                });
            text(site.of.as_ref()).and_then(|statement| naming::held(&statement, target))
        }
        Position::Formed => {
            let formed = construct
                .and_then(|construct| naming::formed(state.types(), owed, owed.owner, &construct));
            let instance = formed.filter(|text| !text.contains(DESCRIBED_OPEN));
            return Ok(instance.map(|instance| Stated {
                instance,
                rebound,
                by_values: true,
            }));
        }
    };
    // A result list's values are read through one more step.
    let by_values = matches!(owed.identity.position, Position::Result(_))
        && owed.carried.path.len() != owed.identity.path.len();
    let (invariant, path) = (&owed.carried.invariant, &owed.identity.path);
    let instance = carrier
        .and_then(|carrier| naming::instance(state.types(), invariant, path, owed.owner, &carrier));
    Ok(instance.map(|instance| Stated {
        instance,
        rebound,
        by_values,
    }))
}

/// Judges each member of `sets`, what `site` owes, each set read under its
/// binder, in order, as a goal of its
/// own listed under its identity, and answers with it the record of that
/// identity kept for the site. A kept record no member answers is a defect of
/// the list or of the record ([`super::super::sources::Sources::unmatched`]).
fn judge(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    site: &Site,
    sets: &[(Vec<Owed>, Binder<'_>)],
) -> Result<(), StateFailure> {
    let Site { point, kind, .. } = *site;
    let at = (point.block.index(), point.index);
    let mut kept = walk
        .pending
        .remove(&(at.0, at.1, site.atomic))
        .unwrap_or_default();
    for (owed, binder) in sets
        .iter()
        .flat_map(|(owed, binder)| owed.iter().map(move |owed| (owed, binder)))
    {
        let (records, others) = kept
            .into_iter()
            .partition::<Vec<_>, _>(|pending| pending.identity == owed.identity);
        kept = others;
        let guarded = (kind == RecordKind::CarriedRequirement).then_some(at);
        let key = OwnKey {
            carried: Some((owed.identity.clone(), site.atomic)),
            ..OwnKey::clause(point, &owed.carried.invariant.node)
        };
        let judged = match formed(state, owed, binder, kind, site.node.clone(), guarded)? {
            Ok(mut formed) => {
                let mut held = true;
                if matches!(
                    kind,
                    RecordKind::CarriedPostcondition | RecordKind::AtomicExit
                ) && let Some((holder, variant)) =
                    lifted(owed).ok().as_ref().and_then(carrying_variant)
                    && let Some(value) = binder.resolve(state, &holder)?
                {
                    formed.goal.assuming = where_carried(state, point, value, variant)?;
                    held = may_hold(state, point, value, variant)?;
                }
                let node = owed
                    .identity
                    .declared_node(walk.context.function)
                    .or(site.of.as_ref())
                    .ok_or_else(|| StateFailure("a carried obligation has no node".to_owned()))?;
                let carried = CarriedAt {
                    key: owed.identity.key(walk.context.names, node)?,
                    position: owed.identity.position,
                    exit: site.leaves.clone(),
                };
                walk.own_carried(
                    state,
                    derivation,
                    &key,
                    formed,
                    (carried, &|walk, state| stated(walk, state, site, owed)),
                )?
                .map(|answer| (held, answer))
                .ok_or(Unsupported::RangeClause)
            }
            Err(unsupported) => Err(unsupported),
        };
        match judged {
            Ok((held, answer)) => {
                for pending in records {
                    answer_record(walk, state, &pending, held, &answer);
                }
            }
            Err(why) if records.is_empty() => walk.open_own(&key, why),
            Err(why) => {
                walk.settle(point, &key.clause, &OwnSlot::Unanswered(why.clone()));
                for pending in records {
                    walk.stop(pending.record, why.clone());
                }
            }
        }
    }
    walk.sources
        .unmatched
        .extend(kept.into_iter().map(|pending| pending.record));
    Ok(())
}

/// Gives the record `pending` the answer of its member. A record routed to a
/// variant the exit does not return is not selected there [REL-6]: `held` says
/// whether the returned value may hold it.
fn answer_record(
    walk: &mut Walk<'_>,
    state: &State<'_>,
    pending: &Pending,
    held: bool,
    answer: &Answer,
) {
    let point = pending.point;
    let answer = Box::new(answer.clone());
    match walk.sources.answers.get_mut(pending.record as usize) {
        Some(Slot::Exits(exits)) if held => {
            exits.push(ExitAnswer::Judged {
                point,
                exit: exit_statement(state, point).cloned(),
                answer,
            });
        }
        Some(Slot::Exits(exits)) => exits.push(ExitAnswer::NotSelected { point }),
        Some(slot) => *slot = Slot::One(answer),
        None => {}
    }
}

/// The index in the entry block after its last written requirement, where
/// the carried requirements start to hold [REL-3].
pub(crate) fn entry_index(entry: &IrBlock) -> usize {
    entry
        .instructions
        .iter()
        .rposition(|instruction| {
            matches!(
                instruction,
                IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::Requirement { .. }))
            )
        })
        .map_or(0, |last| last + 1)
}

/// [REL-3] the invariants each parameter's type, or its referent,
/// carries hold from `at`, the point [`entry_index`] names, which the walk
/// reaches after the written requirements: in parameter order, then in
/// each carried set's order.
pub(crate) fn entry(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    at: Point,
) -> Result<(), StateFailure> {
    let binder = Binder::Body { at, results: None };
    for taken in positions::parameters(walk.context.function) {
        let owed = owed_of_parameter(
            walk,
            state,
            taken,
            Version::Entry,
            Position::Parameter(taken.ordinal),
        )?;
        for owed in owed {
            match fact(state, &owed, &binder, at)? {
                Ok(fact) => state.add(at, fact),
                Err(unsupported) => walk.unformed(unsupported, Some(&owed.carried.invariant.node)),
            }
        }
    }
    Ok(())
}

/// The invariants a call of `callee` owes as requirements: each its
/// parameters' types, or their referents, carry, in parameter order.
fn call_requirements(
    walk: &Walk<'_>,
    state: &State<'_>,
    callee: FunctionId,
) -> Result<Vec<Owed>, StateFailure> {
    let mut owed = Vec::new();
    for taken in positions::arguments(row_of(state, callee)?) {
        let position = Position::Argument {
            callee,
            parameter: taken.ordinal,
        };
        owed.extend(owed_of_parameter(
            walk,
            state,
            taken,
            Version::Entry,
            position,
        )?);
    }
    Ok(owed)
}

/// The invariants a call of `call`, whose result is `result`, gives as
/// postconditions: each its result's type carries, then each the referent
/// of each reference it writes carries, in parameter order.
fn call_postconditions(
    walk: &Walk<'_>,
    state: &State<'_>,
    call: &IrAnalysisCall,
    result: IrValueId,
) -> Result<Vec<Owed>, StateFailure> {
    // A borrowed result is a reference, which owns no part [REF-1].
    let handed = match call.returned_borrow_argument {
        Some(_) => Vec::new(),
        None => positions::results(state.types(), type_at(state, result)?),
    };
    let mut owed = owed_of_results(walk, state, handed)?;
    owed.extend(owed_of_written(
        walk,
        state,
        positions::written_by(row_of(state, call.callee)?, call),
    )?);
    Ok(owed)
}

/// Whether [`deliver`] gives a carried invariant after `call`, whose result
/// is `result`.
pub(crate) fn guarantees(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    call: &IrAnalysisCall,
    result: IrValueId,
) -> Result<bool, StateFailure> {
    Ok(!given_after(walk, state, call, result)?.is_empty())
}

/// The goal of each invariant `call` owes as a requirement under `binder`,
/// or why one is not formed.
pub(crate) fn requirement_goals(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    call: &IrAnalysisCall,
    binder: &Binder<'_>,
) -> Result<Result<Vec<Goal>, Unsupported>, StateFailure> {
    let mut goals = Vec::new();
    for owed in call_requirements(walk, state, call.callee)? {
        match claim(state, &owed, binder)? {
            Ok(claim) => goals.push(Goal {
                claim,
                assuming: Vec::new(),
            }),
            Err(unsupported) => return Ok(Err(unsupported)),
        }
    }
    Ok(Ok(goals))
}

/// [REL-3, CALL-6] a call owes each carried requirement before it; after it,
/// unless the build supplies the callee's definition, each carried
/// postcondition holds of the call's result and of the new versions of the
/// referents it writes ([`deliver`]).
pub(crate) fn launch(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    point: Point,
    call: &IrAnalysisCall,
) -> Result<(), StateFailure> {
    let after = Point {
        block: point.block,
        index: point.index + 1,
    };
    let owed = call_requirements(walk, state, call.callee)?;
    let before = Binder::Call {
        call,
        before: point,
        after,
        results: None,
    };
    let node = state.site(point);
    let site = Site {
        point,
        kind: RecordKind::CarriedRequirement,
        atomic: None,
        node: node.clone(),
        of: node,
        leaves: None,
    };
    judge(walk, state, derivation, &site, &[(owed, before)])
}

/// [STATE-2] The invariants the state a close hands back carries, read of the
/// payload of the `Some` that holds it, in the order of the state's type; none
/// for a call that closes no object.
fn closed_state(
    walk: &Walk<'_>,
    state: &State<'_>,
    call: &IrAnalysisCall,
    result: IrValueId,
) -> Result<Vec<Owed>, StateFailure> {
    let Some(ty) = positions::closed_state(state.types(), row_of(state, call.callee)?) else {
        return Ok(Vec::new());
    };
    let held = match type_at(state, result)? {
        CheckedType::Nominal(option) => match state
            .types()
            .nominals
            .get(option.0 as usize)
            .map(|option| &option.kind)
        {
            Some(CheckedNominalKind::Enum { variants }) => {
                variants.iter().find(|variant| variant.fields.len() == 1)
            }
            _ => None,
        },
        _ => None,
    };
    let within = held
        .map(|held| Step::Payload {
            variant: held.tag,
            field: 0,
        })
        .ok_or_else(|| StateFailure("a close returns no option".to_owned()))?;
    let subject = Subject {
        root: Root::Result(0),
        version: Version::Exit,
        referent: false,
    };
    owed_of(walk, state, ty, &subject, Position::Result(0), &[within])
}

/// The carried invariants that hold after `call`, whose result is `result`:
/// its postconditions, or, where the build supplies the callee's definition,
/// only those of the state a close hands back.
pub(crate) fn given_after(
    walk: &Walk<'_>,
    state: &State<'_>,
    call: &IrAnalysisCall,
    result: IrValueId,
) -> Result<Vec<Owed>, StateFailure> {
    if walk.context.names.supplied.contains(&call.callee) {
        closed_state(walk, state, call, result)
    } else {
        call_postconditions(walk, state, call, result)
    }
}

/// [INV-2, CALL-6] A result carries its invariants from delivery on, and so
/// does the state a close hands back.
pub(crate) fn deliver(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    before: Point,
    point: Point,
    result: IrValueId,
    call: &IrAnalysisCall,
) -> Result<(), StateFailure> {
    let after = Point {
        index: point.index + 1,
        ..point
    };
    let owed = given_after(walk, state, call, result)?;
    if owed.is_empty() {
        return Ok(());
    }
    let value = state.class(result)?;
    let binder = Binder::Call {
        call,
        before,
        after,
        results: Some(Results { value, list: false }),
    };
    let mut facts = Vec::new();
    for owed in owed {
        match fact(state, &owed, &binder, after)? {
            Ok(fact) => facts.push(fact),
            Err(unsupported) => walk.unformed(unsupported, Some(&owed.carried.invariant.node)),
        }
    }
    Walk::publish(state, after, facts);
    Ok(())
}

/// The invariants the function's exits owe as postconditions: each its
/// result's type carries, then each the referent of each reference it
/// writes carries, in parameter order; none where the build supplies its
/// definition.
fn exit_postconditions(walk: &Walk<'_>, state: &State<'_>) -> Result<Vec<Owed>, StateFailure> {
    let function = walk.context.function;
    if walk.context.names.supplied.contains(&function.id) {
        return Ok(Vec::new());
    }
    let mut owed = owed_of_results(walk, state, positions::own_results(state.types(), function))?;
    owed.extend(owed_of_written(
        walk,
        state,
        positions::written(row_of(state, function.id)?),
    )?);
    Ok(owed)
}

/// [REL-5] condition 7: the clause of each carried postcondition that every
/// exit selects, one whose path takes no payload of a variant, so that a body
/// with no exit leaves it unselected.
pub(crate) fn unrouted_postconditions(
    walk: &Walk<'_>,
    state: &State<'_>,
) -> Result<Vec<NodePath>, StateFailure> {
    let routed = |owed: &Owed| {
        owed.identity
            .path
            .iter()
            .any(|step| matches!(step, Step::Payload { .. }))
    };
    let owed = exit_postconditions(walk, state)?
        .into_iter()
        .filter(|owed| !routed(owed));
    Ok(owed.map(|owed| owed.carried.invariant.node).collect())
}

/// [REL-3, REL-6] the exit `end`, which returns `value`, owes each carried
/// postcondition.
pub(crate) fn exit(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    end: Point,
    value: IrValueId,
) -> Result<(), StateFailure> {
    walk.exited = true;
    let owed = exit_postconditions(walk, state)?;
    let returned = state.class(value)?;
    let binder = Binder::Body {
        at: end,
        results: Some(Results {
            value: returned,
            list: false,
        }),
    };
    let leaves = leaving(state, end);
    let site = Site {
        point: end,
        kind: RecordKind::CarriedPostcondition,
        atomic: None,
        node: leaves.clone(),
        of: None,
        leaves,
    };
    judge(walk, state, derivation, &site, &[(owed, binder)])
}

/// The invariants a value of `nominal` carries, read of the formed value.
fn formed_value(
    walk: &Walk<'_>,
    state: &State<'_>,
    nominal: NominalId,
) -> Result<Vec<Owed>, StateFailure> {
    let Some(ty) = positions::formed(state.types(), nominal) else {
        return Ok(Vec::new());
    };
    let subject = Subject {
        root: Root::Result(0),
        version: Version::Exit,
        referent: false,
    };
    owed_of(walk, state, ty, &subject, Position::Formed, &[])
}

/// One edge that leaves an atomic block [SHARE-2]: the block's end, a
/// `return`, a `break`, a `continue` or a `give` that leaves it, or the error
/// edge of a `propagate`.
#[derive(Clone, Debug)]
pub(crate) struct Edge {
    pub(crate) point: Point,
    /// The atomic statement's region and node.
    pub(crate) atomic: IrRegionId,
    pub(crate) statement: NodePath,
    /// The statement that leaves there, the atomic statement itself at its
    /// block's end.
    pub(crate) leaves: NodePath,
}

/// Each edge that leaves an atomic block of `function`, whose analysis phase
/// `state` is formed over.
pub(crate) fn edges(
    state: &State<'_>,
    function: &CheckedFunction,
) -> Result<Vec<Edge>, StateFailure> {
    let form = state.form();
    let holds = form
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .any(|instruction| {
            matches!(
                instruction,
                IrInstruction::Analysis(IrAnalysisInstruction::Hold { .. })
            )
        });
    if !holds {
        return Ok(Vec::new());
    }
    let sites = wait_sites(form, function).map_err(|failure| {
        StateFailure(format!("the edges that leave an atomic block: {failure:?}"))
    })?;
    let mut edges = Vec::new();
    for site in sites {
        let WaitSiteKind::AtomicExit { atomic } = site.kind else {
            continue;
        };
        let leaves = form.analysis.nodes.get(site.node.index()).cloned();
        let (Some(statement), Some(leaves)) = (region_node(state, atomic), leaves) else {
            return Err(StateFailure(
                "an edge that leaves an atomic block has no node".to_owned(),
            ));
        };
        edges.push(Edge {
            point: Point {
                block: site.block,
                index: site.index,
            },
            atomic,
            statement,
            leaves,
        });
    }
    Ok(edges)
}

/// The source node of `region`.
fn region_node(state: &State<'_>, region: IrRegionId) -> Option<NodePath> {
    let analysis = &state.form().analysis;
    analysis
        .nodes
        .get(analysis.regions.get(region.index())?.node?.index())
        .cloned()
}

/// One hold of a shared object's state by an atomic statement.
#[derive(Clone, Debug)]
pub(crate) struct Hold {
    atomic: IrRegionId,
    target: u32,
    /// The object's storage, whose content at an edge the edge owes the
    /// invariants of.
    root: IrRootId,
    ty: CheckedType,
    /// The statement's binding: its root and the reference the hold gives it.
    binding: IrRootId,
    reference: IrValueId,
}

/// The invariants the state of `hold` carries, read of a content of its
/// storage.
fn owed_of_hold(
    walk: &Walk<'_>,
    state: &State<'_>,
    hold: &Hold,
) -> Result<Vec<Owed>, StateFailure> {
    let subject = Subject {
        root: Root::Result(0),
        version: Version::Exit,
        referent: false,
    };
    owed_of(
        walk,
        state,
        hold.ty,
        &subject,
        Position::Target(hold.target),
        &[],
    )
}

/// The binder that reads the content `hold`'s storage has at `at`.
fn content_of<'b>(
    state: &mut State<'_>,
    hold: &Hold,
    at: Point,
) -> Result<Binder<'b>, StateFailure> {
    let content = state
        .content_at(hold.root, at)
        .ok_or_else(|| StateFailure("a held object's storage has no content".to_owned()))?;
    let value = state.class(content)?;
    Ok(Binder::Body {
        at,
        results: Some(Results { value, list: false }),
    })
}

/// [STATE-2, SHARE-2] an atomic statement at `point` holds the object of its
/// target `target` in the storage `root`: the state's carried invariants hold
/// from there, and each edge that leaves the block owes them again
/// ([`atomic_exits`]).
pub(crate) fn hold(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    (root, content): (IrRootId, IrValueId),
    target: u32,
) -> Result<(), StateFailure> {
    let form = state.form();
    let block = form
        .blocks
        .get(point.block.index())
        .ok_or_else(|| StateFailure("a hold has no block".to_owned()))?;
    let atomic = block
        .origins
        .get(point.index)
        .map(|origin| origin.statement)
        .ok_or_else(|| StateFailure("a hold has no statement".to_owned()))?;
    // The rebinding after the hold gives the binding the path to the storage.
    let (binding, reference) = block
        .instructions
        .iter()
        .skip(point.index + 1)
        .find_map(|instruction| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Rebind {
                root, new_content, ..
            }) => Some((*root, *new_content)),
            _ => None,
        })
        .ok_or_else(|| StateFailure("a hold gives its binding no path".to_owned()))?;
    let hold = Hold {
        atomic,
        target,
        root,
        ty: type_at(state, content)?,
        binding,
        reference,
    };
    let after = Point {
        index: point.index + 1,
        ..point
    };
    let binder = content_of(state, &hold, after)?;
    let mut facts = Vec::new();
    for owed in owed_of_hold(walk, state, &hold)? {
        match fact(state, &owed, &binder, after)? {
            Ok(fact) => facts.push(fact),
            Err(unsupported) => walk.unformed(unsupported, Some(&owed.carried.invariant.node)),
        }
    }
    Walk::publish(state, after, facts);
    walk.holds.push(hold);
    Ok(())
}

/// [REL-3, SHARE-2] each edge at `point` that leaves an atomic block owes the
/// invariants of the state the statement holds, over the content its storage
/// has there.
pub(crate) fn atomic_exits(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    point: Point,
) -> Result<(), StateFailure> {
    let edges = walk
        .edges
        .iter()
        .filter(|edge| edge.point == point)
        .cloned()
        .collect::<Vec<_>>();
    for edge in edges {
        let mut owed = Vec::new();
        let holds = walk
            .holds
            .iter()
            .filter(|hold| hold.atomic == edge.atomic)
            .cloned()
            .collect::<Vec<_>>();
        for hold in &holds {
            owed.push((
                owed_of_hold(walk, state, hold)?,
                content_of(state, hold, point)?,
            ));
        }
        let site = Site {
            point,
            kind: RecordKind::AtomicExit,
            atomic: Some(edge.atomic),
            node: Some(edge.leaves.clone()),
            of: Some(edge.statement),
            leaves: Some(edge.leaves),
        };
        judge(walk, state, derivation, &site, &owed)?;
    }
    Ok(())
}

/// [REL-3, INV-2] a formation of a value of `nominal` owes each invariant its
/// type carries over the formed value.
pub(crate) fn construction(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    point: Point,
    result: IrValueId,
    nominal: NominalId,
) -> Result<(), StateFailure> {
    let owed = formed_value(walk, state, nominal)?;
    let value = state.class(result)?;
    let binder = Binder::Body {
        at: point,
        results: Some(Results { value, list: false }),
    };
    let node = state.site(point);
    let site = Site {
        point,
        kind: RecordKind::Construction,
        atomic: None,
        node: node.clone(),
        of: node,
        leaves: None,
    };
    judge(walk, state, derivation, &site, &[(owed, binder)])
}
