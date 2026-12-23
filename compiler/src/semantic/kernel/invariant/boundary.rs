//! [REL-3, INV-2] a type's invariants at a function's boundary and at a
//! formation: each invariant a parameter's type, or its referent's, carries
//! is a requirement after the written ones, a fact from the entry and a goal
//! at each call; each one a result's type or a written reference's referent
//! carries is a postcondition after the written ones, a goal at each exit
//! and a fact after each call of a function whose definition the build does
//! not supply; and each one a formed value's type carries is a goal at its
//! formation. At a boundary they are in parameter or result order, then in
//! the carried set's order.
//!
//! One list drives every goal: [`super::positions`] gives a site's positions,
//! and each invariant the type at one carries is a member ([`Owed`]) with an
//! identity of its own ([`super::identity`]), judged where the site is
//! reached and kept as a draft-only goal ([`DraftKind::CarriedInvariant`]).
//! The active checker forms a record for some of the members: a struct's own
//! plain invariants, and an enum's payload struct's at a call and an exit.
//! Such a record poses no goal; the member of its identity gives its answer,
//! and a record no member answers stops the compile.
//!
//! [`DraftKind::CarriedInvariant`]: super::super::sources::obligations::DraftKind::CarriedInvariant

use super::super::relation::{Formed as FormedRelation, Read, Relation, Root, Step, Version};
use super::super::sources::branches::where_variant;
use super::super::sources::contracts::{Binder, Results, clause_roots, may_hold, next_call};
use super::super::sources::derivation::Derivation;
use super::super::sources::obligations::{Formed, RecordKind};
use super::super::sources::{Answer, CarriedAt, Claim, ExitAnswer, Goal, Slot, Unsupported, Walk};
use super::super::state::facts::{Fact, Selected};
use super::super::state::values::ValueId;
use super::super::state::{Point, State, StateFailure};
use super::identity::{self, CarriedIdentity, Position};
use super::limit::CarriedSet;
use super::positions::{self, Handed, Taken};
use super::{Carried, Subject, lift};
use crate::NodePath;
use crate::ir::{IrAnalysisCall, IrAnalysisInstruction, IrBlock, IrInstruction, IrProof, IrValueId};
use crate::semantic::entailment::EntailmentCallee;
use crate::semantic::model::{CheckedType, FunctionId, NominalId};

/// One carried invariant a site owes or gives: the value it is read of, and
/// which obligation of the site it is.
#[derive(Clone, Debug)]
pub(crate) struct Owed {
    pub(crate) subject: Subject,
    pub(crate) carried: Carried,
    pub(crate) identity: CarriedIdentity,
}

/// Each invariant `ty` carries, read of `subject` through `within`, the steps
/// from the subject to the value at `position`.
fn owed_of(
    walk: &Walk<'_>,
    state: &State<'_>,
    ty: CheckedType,
    subject: &Subject,
    position: Position,
    within: &[Step],
) -> Result<Vec<Owed>, StateFailure> {
    match &*walk.context.contracts.carried(ty, state.types()) {
        CarriedSet::Within(carried) => Ok(carried
            .iter()
            .map(|carried| Owed {
                subject: subject.clone(),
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
        CarriedSet::Over(_) => Err(StateFailure("a type at a position is over INV-2's limit".to_owned())),
    }
}

/// The invariants the results `handed` carry, in result order, read of the
/// one value the function hands back.
fn owed_of_results(walk: &Walk<'_>, state: &State<'_>, handed: Vec<Handed>) -> Result<Vec<Owed>, StateFailure> {
    let subject = Subject {
        root: Root::Result(0),
        version: Version::Exit,
        referent: false,
    };
    let mut owed = Vec::new();
    for Handed { ordinal, ty, within } in handed {
        owed.extend(owed_of(walk, state, ty, &subject, Position::Result(ordinal), &within)?);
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
        referent: taken.referent,
    };
    owed_of(walk, state, taken.ty, &subject, position, &[])
}

/// The invariants the referents `row` writes carry at their exit versions, in
/// parameter order.
fn owed_of_written(walk: &Walk<'_>, state: &State<'_>, row: &EntailmentCallee) -> Result<Vec<Owed>, StateFailure> {
    let mut owed = Vec::new();
    for taken in positions::written(row) {
        owed.extend(owed_of_parameter(walk, state, taken, Version::Exit, Position::Parameter(taken.ordinal))?);
    }
    Ok(owed)
}

/// Notes whether one of `owed`, which the function owes or takes, is written
/// as a range clause.
fn note_range(walk: &mut Walk<'_>, owed: &[Owed]) {
    walk.sources.range_invariant |= owed
        .iter()
        .any(|owed| matches!(owed.carried.invariant.formed, Ok(FormedRelation::Forall(_))));
}

/// The row of `function`, whose parameters' types and writes its positions
/// are.
fn row_of<'f>(state: &State<'f>, function: FunctionId) -> Result<&'f EntailmentCallee, StateFailure> {
    state
        .callee(function)
        .ok_or_else(|| StateFailure(format!("function {} has no callee row", function.0)))
}

/// The type of the value `content`, a position's: a position whose type the
/// form does not give would owe nothing in silence, so it fails the state.
fn type_at(state: &State<'_>, content: IrValueId) -> Result<CheckedType, StateFailure> {
    positions::content_type(state.form(), content)
        .ok_or_else(|| StateFailure("the value at a carried position has no checked type".to_owned()))
}

/// The statement by which the function is left at `end`, the end of a block
/// that returns: a `return`, or a propagation's error edge [ERR-3].
pub(crate) fn leaving(state: &State<'_>, end: Point) -> Option<NodePath> {
    let form = state.form();
    let mut region = Some(form.blocks.get(end.block.index())?.origins.last()?.statement);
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
    node.components().starts_with(other.components()) || other.components().starts_with(node.components())
}

/// The relation `owed` asserts, its invariant lifted to its path below its
/// subject.
fn lifted(owed: &Owed) -> Result<FormedRelation<Read>, Unsupported> {
    lift(&owed.carried, &owed.subject).map_err(Unsupported::Unformed)
}

/// The claim `owed` poses under `binder`.
fn claim(state: &mut State<'_>, owed: &Owed, binder: &Binder<'_>) -> Result<Result<Claim, Unsupported>, StateFailure> {
    Ok(match lifted(owed) {
        Err(unsupported) => Err(unsupported),
        Ok(FormedRelation::Plain(relation)) => binder.instance(state, &relation)?.map(Claim::Relation),
        Ok(FormedRelation::Forall(clause)) => clause_roots(state, binder, &clause)?.map(|roots| Claim::Clause {
            clause,
            at: binder.at(),
            roots,
        }),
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
    let ([read], [], []) = (clause.path_reads.as_slice(), clause.binders.as_slice(), clause.guards.as_slice()) else {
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
fn where_carried(walk: &Walk<'_>, state: &mut State<'_>, point: Point, value: ValueId, variant: u32) -> Result<Vec<Fact>, StateFailure> {
    let mut assuming = vec![Fact::Selection {
        value,
        selected: Selected::Tag(variant),
    }];
    assuming.extend(where_variant(walk, state, point, value, variant)?);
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
        return Ok(binder.instance(state, &relation)?.map(|relation| Fact::When {
            guard: Box::new(Fact::Selection {
                value,
                selected: Selected::Tag(variant),
            }),
            fact: Box::new(Fact::Relation(relation)),
        }));
    }
    Ok(match lifted {
        FormedRelation::Plain(relation) => binder.instance(state, &relation)?.map(Fact::Relation),
        FormedRelation::Forall(clause) => {
            clause_roots(state, binder, &clause)?.map(|roots| Fact::Clause { lexical: None, clause, at, roots })
        }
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
        relation: None,
        drafts: Vec::new(),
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

/// Keeps `record`, a carried record the walk meets at `point`, for the site
/// that judges its member: the next call of its callee, the formation of its
/// construct, or the end of the block that leaves the function. Its goal is
/// the member's, so none is formed here; a record that guards no site is
/// unanswered.
pub(crate) fn meet(walk: &mut Walk<'_>, state: &State<'_>, point: Point, record: u32) -> Result<(), StateFailure> {
    let function = walk.context.function;
    let entry = function
        .obligations
        .get(record as usize)
        .ok_or_else(|| StateFailure(format!("record {record} is not the function's")))?;
    let (_, identity) = identity::of_record(function, walk.context.contracts, entry)
        .ok_or_else(|| StateFailure(format!("record {record} is of no type invariant of the unit")))?;
    let index = match identity.position {
        Position::Argument { callee, .. } => {
            next_call(state, point).filter(|(_, _, call)| call.callee == callee).map(|(index, _, _)| index)
        }
        Position::Formed => formation(walk, state, point, &entry.site, &identity),
        Position::Result(_) | Position::Parameter(_) => Some(state.end(point.block).index),
        Position::Target(_) => None,
    };
    let Some(index) = index else {
        walk.stop(record, Unsupported::NoInstruction);
        return Ok(());
    };
    walk.pending.entry((point.block.index(), index)).or_default().push(Pending { record, identity, point });
    Ok(())
}

/// The first formation after `point` in its block that builds the construct
/// at `site`, owes `identity` and is no other record's of that identity.
fn formation(walk: &Walk<'_>, state: &State<'_>, point: Point, site: &NodePath, identity: &CarriedIdentity) -> Option<usize> {
    let block = point.block;
    let ir = state.form().blocks.get(block.index())?;
    ir.instructions.iter().enumerate().skip(point.index + 1).find_map(|(index, instruction)| {
        let IrInstruction::Analysis(IrAnalysisInstruction::Construct { nominal, .. }) = instruction else {
            return None;
        };
        let taken = walk
            .pending
            .get(&(block.index(), index))
            .is_some_and(|pending| pending.iter().any(|pending| pending.identity == *identity));
        let built = !taken && state.site(Point { block, index }).is_some_and(|node| nested(&node, site));
        let owes = || formed_value(walk, state, *nominal).is_ok_and(|owed| owed.iter().any(|owed| owed.identity == *identity));
        (built && owes()).then_some(index)
    })
}

/// Lists each record kept for `point` as unanswered for `why`, where the site
/// there is not judged.
pub(crate) fn unjudged(walk: &mut Walk<'_>, point: Point, why: &Unsupported) {
    for pending in walk.pending.remove(&(point.block.index(), point.index)).unwrap_or_default() {
        walk.stop(pending.record, why.clone());
    }
}

/// Judges each member of `owed`, what the site at `point` owes, in order, as a
/// goal of its own listed under its identity, and answers with it the record
/// of that identity kept for the site. A kept record no member answers is a
/// defect of the list or of the record ([`super::super::sources::Sources::unmatched`]).
fn judge(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    (point, kind): (Point, RecordKind),
    owed: &[Owed],
    binder: &Binder<'_>,
) -> Result<(), StateFailure> {
    let site = (point.block.index(), point.index);
    let mut kept = walk.pending.remove(&site).unwrap_or_default();
    let node = state.site(point);
    for owed in owed {
        let (records, others) = kept.into_iter().partition::<Vec<_>, _>(|pending| pending.identity == owed.identity);
        kept = others;
        let guarded = (kind == RecordKind::CarriedRequirement).then_some(site);
        let judged = match formed(state, owed, binder, kind, node.clone(), guarded)? {
            Ok(mut formed) => {
                let mut held = true;
                if kind == RecordKind::CarriedPostcondition
                    && let Some((holder, variant)) = lifted(owed).ok().as_ref().and_then(carrying_variant)
                    && let Some(value) = binder.resolve(state, &holder)?
                {
                    formed.goal.assuming = where_carried(walk, state, point, value, variant)?;
                    held = may_hold(state, point, value, variant)?;
                }
                let carried = carried_at(walk, state, owed, point, kind, node.as_ref())?;
                walk.draft_carried(state, derivation, point, formed, carried)?
                    .map(|answer| (held, answer))
                    .ok_or(Unsupported::RangeClause)
            }
            Err(unsupported) => Err(unsupported),
        };
        match judged {
            Ok((held, answer)) => {
                for pending in records {
                    answer_record(walk, &pending, kind, held, &answer);
                }
            }
            Err(why) if records.is_empty() => walk.sources.unformed.push(why),
            Err(why) => {
                for pending in records {
                    walk.stop(pending.record, why.clone());
                }
            }
        }
    }
    walk.sources.unmatched.extend(kept.into_iter().map(|pending| pending.record));
    Ok(())
}

/// Gives the record `pending` the answer of its member. A record routed to a
/// variant the exit does not return is not selected there [REL-6]: `held` says
/// whether the returned value may hold it.
fn answer_record(walk: &mut Walk<'_>, pending: &Pending, kind: RecordKind, held: bool, answer: &Answer) {
    let Some(slot) = walk.sources.answers.get_mut(pending.record as usize) else {
        return;
    };
    let answer = Box::new(answer.clone());
    if let Slot::Exits(exits) = slot {
        let point = pending.point;
        exits.push(if held {
            ExitAnswer::Judged { point, answer }
        } else {
            ExitAnswer::NotSelected { point }
        });
    } else {
        debug_assert_ne!(kind, RecordKind::CarriedPostcondition, "an exit's record has a slot for its exits");
        *slot = Slot::One(answer);
    }
}

/// Which obligation `owed` is where the site `node` at `point` owes it, and
/// for one of the function's exits by which statement it leaves.
fn carried_at(
    walk: &Walk<'_>,
    state: &State<'_>,
    owed: &Owed,
    point: Point,
    kind: RecordKind,
    node: Option<&NodePath>,
) -> Result<CarriedAt, StateFailure> {
    let at = owed
        .identity
        .declared_node(walk.context.function)
        .or(node)
        .ok_or_else(|| StateFailure("a carried obligation has no node".to_owned()))?;
    Ok(CarriedAt {
        key: owed.identity.key(walk.context.names, at)?,
        exit: match kind {
            RecordKind::CarriedPostcondition => leaving(state, point),
            _ => None,
        },
    })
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

/// [REL-3] the invariants each parameter's type, or its referent's,
/// carries hold from `at`, the point [`entry_index`] names, which the walk
/// reaches after the written requirements: in parameter order, then in
/// each carried set's order.
pub(crate) fn entry(walk: &mut Walk<'_>, state: &mut State<'_>, at: Point) -> Result<(), StateFailure> {
    let binder = Binder::Body { at, results: None };
    for taken in positions::parameters(walk.context.function) {
        let owed = owed_of_parameter(walk, state, taken, Version::Entry, Position::Parameter(taken.ordinal))?;
        note_range(walk, &owed);
        for owed in owed {
            match fact(state, &owed, &binder, at)? {
                Ok(fact) => state.add(at, fact),
                Err(unsupported) => walk.sources.unformed.push(unsupported),
            }
        }
    }
    Ok(())
}

/// The invariants a call of `callee` owes as requirements: each its
/// parameters' types, or their referents', carry, in parameter order.
fn call_requirements(walk: &Walk<'_>, state: &State<'_>, callee: FunctionId) -> Result<Vec<Owed>, StateFailure> {
    let mut owed = Vec::new();
    for taken in positions::arguments(row_of(state, callee)?) {
        let position = Position::Argument {
            callee,
            parameter: taken.ordinal,
        };
        owed.extend(owed_of_parameter(walk, state, taken, Version::Entry, position)?);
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
    owed.extend(owed_of_written(walk, state, row_of(state, call.callee)?)?);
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
    Ok(!walk.context.names.supplied.contains(&call.callee) && !call_postconditions(walk, state, call, result)?.is_empty())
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
    note_range(walk, &owed);
    let before = Binder::Call {
        call,
        before: point,
        after,
        results: None,
    };
    judge(walk, state, derivation, (point, RecordKind::CarriedRequirement), &owed, &before)
}

/// [INV-2, CALL-6] A result carries its invariants from delivery on.
pub(crate) fn deliver(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    before: Point,
    point: Point,
    result: IrValueId,
    call: &IrAnalysisCall,
) -> Result<(), StateFailure> {
    let after = Point { index: point.index + 1, ..point };
    if walk.context.names.supplied.contains(&call.callee) {
        return Ok(());
    }
    let value = state.class(result)?;
    let binder = Binder::Call {
        call,
        before,
        after,
        results: Some(Results {
            value,
            list: false,
            route: None,
        }),
    };
    let mut facts = Vec::new();
    let owed = call_postconditions(walk, state, call, result)?;
    note_range(walk, &owed);
    for owed in owed {
        match fact(state, &owed, &binder, after)? {
            Ok(fact) => facts.push(fact),
            Err(unsupported) => walk.sources.unformed.push(unsupported),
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
    owed.extend(owed_of_written(walk, state, row_of(state, function.id)?)?);
    Ok(owed)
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
    let owed = exit_postconditions(walk, state)?;
    note_range(walk, &owed);
    let returned = state.class(value)?;
    let binder = Binder::Body {
        at: end,
        results: Some(Results {
            value: returned,
            list: false,
            route: None,
        }),
    };
    judge(walk, state, derivation, (end, RecordKind::CarriedPostcondition), &owed, &binder)
}

/// The invariants a value of `nominal` carries, read of the formed value.
fn formed_value(walk: &Walk<'_>, state: &State<'_>, nominal: NominalId) -> Result<Vec<Owed>, StateFailure> {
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

/// [REL-3, SHARE-2] an atomic statement's hold of a shared object's state,
/// `content`: each edge that leaves the block owes the invariants the
/// state's type carries, at edges the state does not model yet (#477). The
/// active checker records the type's own affine invariants at each such
/// edge, listed as unsupported; the analysis phase marks the
/// edges only by those records, so the invariants it records none for, a
/// part's or a range one, are listed once for the hold.
pub(crate) fn hold(
    walk: &mut Walk<'_>,
    state: &State<'_>,
    content: IrValueId,
    target: u32,
) -> Result<(), StateFailure> {
    let unrecorded = held(walk, state, content, target)?
        .iter()
        .any(|owed| !owed.carried.path.is_empty() || matches!(owed.carried.invariant.formed, Ok(FormedRelation::Forall(_))));
    if unrecorded {
        walk.sources.unformed.push(Unsupported::AtomicExit);
    }
    Ok(())
}

/// The invariants the state `content` of an atomic statement's target of this
/// ordinal carries, read of the content.
fn held(walk: &Walk<'_>, state: &State<'_>, content: IrValueId, target: u32) -> Result<Vec<Owed>, StateFailure> {
    let ty = type_at(state, content)?;
    let subject = Subject {
        root: Root::Result(0),
        version: Version::Exit,
        referent: false,
    };
    owed_of(walk, state, ty, &subject, Position::Target(target), &[])
}

#[cfg(test)]
pub(crate) fn held_entry_facts(walk: &Walk<'_>, state: &mut State<'_>, point: Point, content: IrValueId) -> Result<Vec<Fact>, StateFailure> {
    let owed = held(walk, state, content, 0)?;
    let value = state.class(content)?;
    let binder = Binder::Body { at: point, results: Some(Results { value, list: false, route: None }) };
    let mut facts = Vec::new();
    for item in &owed {
        if let Ok(formed) = fact(state, item, &binder, point)? {
            facts.push(formed);
        }
    }
    Ok(facts)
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
    note_range(walk, &owed);
    let value = state.class(result)?;
    let binder = Binder::Body {
        at: point,
        results: Some(Results {
            value,
            list: false,
            route: None,
        }),
    };
    judge(walk, state, derivation, (point, RecordKind::Construction), &owed, &binder)
}
