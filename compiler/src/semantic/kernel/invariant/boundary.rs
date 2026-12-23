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
//! The active checker forms a record for a struct's own invariants at a
//! call, an exit and a construction, and for an enum's payload struct's at a
//! call and an exit. Such a record is answered by the carried invariant of
//! its identity ([`super::identity`]) at the site it guards; every other
//! carried invariant the site owes is a draft-only goal
//! ([`DraftKind::CarriedInvariant`]) with an identity of its own.

use std::sync::Arc;

use super::super::relation::{Formed as FormedRelation, Read, Relation, Root, Step, Version};
use super::super::sources::branches::where_variant;
use super::super::sources::contracts::{Binder, Results, clause_roots, may_hold, next_call};
use super::super::sources::derivation::Derivation;
use super::super::sources::obligations::{Formed, RecordKind};
use super::super::sources::{CarriedAt, Claim, Goal, Unsupported, Walk};
use super::super::state::facts::{ClauseName, Fact, Selected};
use super::super::state::values::ValueId;
use super::super::state::{Point, State, StateFailure, Types};
use super::identity::{self, CarriedIdentity, Position};
use super::limit::CarriedSet;
use super::{Carried, Subject, lift, part};
use crate::NodePath;
use crate::ir::{IrAnalysisCall, IrAnalysisInstruction, IrBlock, IrInstruction, IrProof, IrValueId};
use crate::semantic::model::{CheckedMode, CheckedNominalKind, CheckedType, NominalId};
use crate::semantic::obligations::{ObligationRecord, ObligationSubject};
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

/// The types of the results a function hands back as one value of `ty`: each
/// field's where that value is a result list [CALL-4], and otherwise `ty`
/// alone, `None`.
pub(crate) fn listed_results(types: Types<'_>, ty: CheckedType) -> Option<Vec<CheckedType>> {
    let CheckedType::Nominal(nominal) = ty else {
        return None;
    };
    let nominal = types.nominals.get(nominal.0 as usize).filter(|nominal| nominal.result_list)?;
    match &nominal.kind {
        CheckedNominalKind::Struct { fields } => Some(fields.iter().map(|field| field.ty).collect()),
        _ => None,
    }
}

/// The invariants the results handed back as one value of `ty` carry, in
/// result order.
fn owed_of_results(walk: &Walk<'_>, state: &State<'_>, ty: CheckedType) -> Result<Vec<Owed>, StateFailure> {
    let subject = Subject {
        root: Root::Result(0),
        version: Version::Exit,
        referent: false,
    };
    let Some(results) = listed_results(state.types(), ty) else {
        return owed_of(walk, state, ty, &subject, Position::Result(0), &[]);
    };
    let mut owed = Vec::new();
    for (ordinal, ty) in (0..).zip(results) {
        owed.extend(owed_of(walk, state, ty, &subject, Position::Result(ordinal), &[Step::Field(ordinal)])?);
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

/// The checked type of an analysis-phase value.
fn value_type(state: &State<'_>, value: IrValueId) -> Option<CheckedType> {
    state
        .form()
        .values
        .get(value.index())
        .and_then(|ty| state.checked(*ty))
}

/// The type of the referent the reference argument at `position` names.
fn referent_type(
    state: &mut State<'_>,
    call: &IrAnalysisCall,
    position: usize,
) -> Result<Option<CheckedType>, StateFailure> {
    state.argument_type(call, position)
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
            Fact::Clause { name, clause, at, roots }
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
        relation: None,
        drafts: Vec::new(),
    }))
}

/// A site whose carried invariants no record answered are judged as
/// draft-only goals: the point they are judged at, the block and index a
/// record's claim names the site by, and the kind of record they stand for.
struct Unclaimed {
    point: Point,
    key: (usize, usize),
    kind: RecordKind,
}

/// Judges each invariant of `owed` no record answered at `site` as a
/// draft-only goal, listed under its own identity.
fn draft_unclaimed(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    site: &Unclaimed,
    owed: &[Owed],
    binder: &Binder<'_>,
) -> Result<(), StateFailure> {
    let (block, index) = site.key;
    let node = state.site(site.point);
    for owed in owed {
        if walk.carried.contains(&(block, index, owed.identity.clone())) {
            continue;
        }
        let guarded = (site.kind == RecordKind::CarriedRequirement).then_some(site.key);
        match formed(state, owed, binder, site.kind, node.clone(), guarded)? {
            Ok(mut formed) => {
                if site.kind == RecordKind::CarriedPostcondition
                    && let Some((holder, variant)) = lifted(owed).ok().as_ref().and_then(carrying_variant)
                    && let Some(value) = binder.resolve(state, &holder)?
                {
                    formed.goal.assuming = where_carried(walk, state, site.point, value, variant)?;
                }
                let declared = owed.identity.declared_node(walk.context.function);
                let at = declared
                    .or(node.as_ref())
                    .ok_or_else(|| StateFailure("a carried obligation has no node".to_owned()))?;
                let carried = CarriedAt {
                    key: owed.identity.key(walk.context.names, at)?,
                    exit: match site.kind {
                        RecordKind::CarriedPostcondition => leaving(state, site.point),
                        _ => None,
                    },
                };
                walk.draft_carried(state, derivation, site.point, formed, carried)?;
            }
            Err(unsupported) => walk.sources.unformed.push(unsupported),
        }
    }
    Ok(())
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
    let function = walk.context.function;
    let binder = Binder::Body { at, results: None };
    for (position, parameter) in function.parameters.iter().enumerate() {
        let referent = match parameter.mode {
            CheckedMode::Own => false,
            CheckedMode::Reference => true,
            CheckedMode::Range | CheckedMode::Run => continue,
        };
        let Ok(ordinal) = u32::try_from(position) else {
            continue;
        };
        let subject = Subject {
            root: Root::Parameter(ordinal),
            version: Version::Entry,
            referent,
        };
        let owed = owed_of(walk, state, parameter.ty, &subject, Position::Parameter(ordinal), &[])?;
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

/// The invariants a call of `call` owes as requirements: each its own
/// arguments' types, or their referents', carry, in parameter order.
fn call_requirements(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    call: &IrAnalysisCall,
) -> Result<Vec<Owed>, StateFailure> {
    let modes = state
        .callee(call.callee)
        .map(|row| row.parameter_modes.clone())
        .unwrap_or_default();
    let mut owed = Vec::new();
    for (position, argument) in call.arguments.iter().enumerate() {
        let Ok(ordinal) = u32::try_from(position) else {
            continue;
        };
        let (ty, referent) = match modes.get(position) {
            Some(CheckedMode::Own) => (value_type(state, argument.value), false),
            Some(CheckedMode::Reference) => (referent_type(state, call, position)?, true),
            _ => continue,
        };
        let Some(ty) = ty else {
            continue;
        };
        let subject = Subject {
            root: Root::Parameter(ordinal),
            version: Version::Entry,
            referent,
        };
        let argument = Position::Argument {
            callee: call.callee,
            parameter: ordinal,
        };
        owed.extend(owed_of(walk, state, ty, &subject, argument, &[])?);
    }
    Ok(owed)
}

/// The invariants a call of `call`, whose result is `result`, gives as
/// postconditions: each its result's type carries, then each the referent
/// of each reference it writes carries, in parameter order.
fn call_postconditions(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    call: &IrAnalysisCall,
    result: IrValueId,
) -> Result<Vec<Owed>, StateFailure> {
    let mut owed = Vec::new();
    // A borrowed result is a reference, which holds no storage [REF-1].
    if call.returned_borrow_argument.is_none()
        && let Some(ty) = value_type(state, result)
    {
        owed.extend(owed_of_results(walk, state, ty)?);
    }
    let modes = state
        .callee(call.callee)
        .map(|row| row.parameter_modes.clone())
        .unwrap_or_default();
    for (position, argument) in call.arguments.iter().enumerate() {
        let written = argument.reference.as_ref().is_some_and(|reference| reference.written);
        let Ok(ordinal) = u32::try_from(position) else {
            continue;
        };
        if modes.get(position) != Some(&CheckedMode::Reference) || !written {
            continue;
        }
        let Some(ty) = referent_type(state, call, position)? else {
            continue;
        };
        let subject = Subject {
            root: Root::Parameter(ordinal),
            version: Version::Exit,
            referent: true,
        };
        owed.extend(owed_of(walk, state, ty, &subject, Position::Parameter(ordinal), &[])?);
    }
    Ok(owed)
}

/// [REL-3] the goal of a record of a type invariant a callee's parameter
/// carries: the invariant of the record's identity over the argument of its
/// position, the struct's own or an enum payload's, owed before the call
/// it guards.
pub(crate) fn requirement_goal(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    record: &ObligationRecord,
) -> Result<Result<Formed, Unsupported>, StateFailure> {
    let Some((_, identity)) = identity::of_record(walk.context.function, walk.context.contracts, record) else {
        return Ok(Err(Unsupported::NoContract));
    };
    let Some((index, _, call)) = next_call(state, point) else {
        return Ok(Err(Unsupported::NoInstruction));
    };
    if !matches!(identity.position, Position::Argument { callee, .. } if callee == call.callee) {
        return Ok(Err(Unsupported::NoInstruction));
    }
    let owed = call_requirements(walk, state, call)?;
    let block = point.block.index();
    let Some(owed) = owed.iter().find(|owed| owed.identity == identity) else {
        return Ok(Err(Unsupported::NoContract));
    };
    if !walk.carried.insert((block, index, identity)) {
        return Ok(Err(Unsupported::NoContract));
    }
    let binder = Binder::Call {
        call,
        before: point,
        after: Point {
            block: point.block,
            index: index + 1,
        },
        results: None,
    };
    formed(
        state,
        owed,
        &binder,
        RecordKind::CarriedRequirement,
        Some(record.site.clone()),
        Some((block, index)),
    )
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
    for owed in call_requirements(walk, state, call)? {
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

/// [REL-3, CALL-6] at a call, each carried requirement no record answered
/// is a draft-only goal before the call; after it, unless the build
/// supplies the callee's definition, each carried postcondition holds of
/// the call's result and of the new versions of the referents it writes.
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
    let owed = call_requirements(walk, state, call)?;
    note_range(walk, &owed);
    let before = Binder::Call {
        call,
        before: point,
        after,
        results: None,
    };
    let site = Unclaimed {
        point,
        key: (point.block.index(), point.index),
        kind: RecordKind::CarriedRequirement,
    };
    draft_unclaimed(walk, state, derivation, &site, &owed, &before)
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
    let mut owed = Vec::new();
    if function.result_mode == CheckedMode::Own {
        owed.extend(owed_of_results(walk, state, function.result)?);
    }
    let writes = state
        .callee(function.id)
        .map(|row| row.parameter_writes.clone())
        .unwrap_or_default();
    for (position, parameter) in function.parameters.iter().enumerate() {
        let written = writes.get(position).is_some_and(|writes| !writes.is_empty());
        let Ok(ordinal) = u32::try_from(position) else {
            continue;
        };
        if parameter.mode != CheckedMode::Reference || !written {
            continue;
        }
        let subject = Subject {
            root: Root::Parameter(ordinal),
            version: Version::Exit,
            referent: true,
        };
        owed.extend(owed_of(walk, state, parameter.ty, &subject, Position::Parameter(ordinal), &[])?);
    }
    Ok(owed)
}

/// [REL-3, REL-6] the goal of a generated postcondition record at the exit
/// `point`, which returns `value`: the invariant of its identity over the
/// exit version of its reference parameter, or over its result through its
/// route; `None` where the exit returns another variant than the route's.
pub(crate) fn exit_goal(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    record: u32,
    value: IrValueId,
) -> Result<Result<Option<Formed>, Unsupported>, StateFailure> {
    let function = walk.context.function;
    let Some((obligation, ObligationSubject::Postcondition { relation_ordinal })) =
        function.obligations.get(record as usize).map(|record| (record, &record.subject))
    else {
        return Ok(Err(Unsupported::NoInstruction));
    };
    let Some(postcondition) = function.postconditions.get(*relation_ordinal as usize) else {
        return Err(StateFailure(format!("postcondition {relation_ordinal} is not the function's")));
    };
    let selector = &postcondition.selector;
    let Some((_, identity)) = identity::of_record(function, walk.context.contracts, obligation) else {
        return Ok(Err(Unsupported::NoContract));
    };
    let owed = exit_postconditions(walk, state)?;
    let site = (point.block.index(), state.end(point.block).index);
    let Some(owed) = owed.iter().find(|owed| owed.identity == identity) else {
        return Ok(Err(Unsupported::NoContract));
    };
    if !walk.carried.insert((site.0, site.1, identity)) {
        return Ok(Err(Unsupported::NoContract));
    }
    let returned = state.class(value)?;
    let assuming = match (selector.route, owed.carried.path.first()) {
        (Some(route), first) => {
            let routed = match first {
                Some(Step::Field(field)) => state.sub(returned, vec![super::super::state::values::Step::Field(*field)])?,
                _ => returned,
            };
            if !may_hold(state, point, routed, route.tag)? {
                return Ok(Ok(None));
            }
            where_carried(walk, state, point, routed, route.tag)?
        }
        (None, _) => Vec::new(),
    };
    let binder = Binder::Body {
        at: point,
        results: Some(Results {
            value: returned,
            list: false,
            route: None,
        }),
    };
    Ok(formed(
        state,
        owed,
        &binder,
        RecordKind::CarriedPostcondition,
        Some(selector.selector.clone()),
        None,
    )?
    .map(|formed| {
        Some(Formed {
            goal: Goal {
                assuming,
                ..formed.goal
            },
            ..formed
        })
    }))
}

/// [REL-3, REL-6] at the exit `end`, which returns `value`, each carried
/// postcondition no record answered is a draft-only goal.
pub(crate) fn exit(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    end: Point,
    value: IrValueId,
) -> Result<(), StateFailure> {
    let owed = exit_postconditions(walk, state)?;
    note_range(walk, &owed);
    if owed.is_empty() {
        return Ok(());
    }
    let returned = state.class(value)?;
    let binder = Binder::Body {
        at: end,
        results: Some(Results {
            value: returned,
            list: false,
            route: None,
        }),
    };
    let site = Unclaimed {
        point: end,
        key: (end.block.index(), end.index),
        kind: RecordKind::CarriedPostcondition,
    };
    draft_unclaimed(walk, state, derivation, &site, &owed, &binder)
}

/// The invariants a value of `nominal` carries, read of the formed value. The
/// one value a result list is handed back in is no source type's and carries
/// nothing: each result is owed at the exit.
fn formed_value(walk: &Walk<'_>, state: &State<'_>, nominal: NominalId) -> Result<Vec<Owed>, StateFailure> {
    let ty = CheckedType::Nominal(nominal);
    if listed_results(state.types(), ty).is_some() {
        return Ok(Vec::new());
    }
    let subject = Subject {
        root: Root::Result(0),
        version: Version::Exit,
        referent: false,
    };
    owed_of(walk, state, ty, &subject, Position::Formed, &[])
}

/// [REL-3] the goal of a record of a struct's invariant at a formation of
/// one of its values: the invariant of the record's identity over the value
/// the first formation of the record's construct after `point` in its block
/// builds.
pub(crate) fn construction_goal(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    record: &ObligationRecord,
) -> Result<Result<Formed, Unsupported>, StateFailure> {
    let Some((_, identity)) = identity::of_record(walk.context.function, walk.context.contracts, record) else {
        return Ok(Err(Unsupported::NoContract));
    };
    let form = state.form();
    let block = point.block.index();
    let Some(ir) = form.blocks.get(block) else {
        return Ok(Err(Unsupported::NoInstruction));
    };
    for (index, instruction) in ir.instructions.iter().enumerate().skip(point.index + 1) {
        let IrInstruction::Analysis(IrAnalysisInstruction::Construct { result, nominal, .. }) = instruction else {
            continue;
        };
        let at = Point {
            block: point.block,
            index,
        };
        if !state.site(at).is_some_and(|node| nested(&node, &record.site)) {
            continue;
        }
        let owed = formed_value(walk, state, *nominal)?;
        let Some(owed) = owed.iter().find(|owed| owed.identity == identity) else {
            continue;
        };
        if !walk.carried.insert((block, index, identity.clone())) {
            continue;
        }
        let value = state.class(*result)?;
        let binder = Binder::Body {
            at: point,
            results: Some(Results {
                value,
                list: false,
                route: None,
            }),
        };
        return formed(
            state,
            owed,
            &binder,
            RecordKind::Construction,
            Some(record.site.clone()),
            Some((block, index)),
        );
    }
    Ok(Err(Unsupported::NoInstruction))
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
    let Some(ty) = value_type(state, content) else {
        return Ok(Vec::new());
    };
    let subject = Subject {
        root: Root::Result(0),
        version: Version::Exit,
        referent: false,
    };
    owed_of(walk, state, ty, &subject, Position::Target(target), &[])
}

/// [STATE-2, INV-2] the invariants the type of a held state carries, each a
/// fact about the state an atomic statement's hold gave the content `content`.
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

/// [REL-3, INV-2] at a formation of a value of `nominal`, each invariant
/// its type carries that no record answered is a draft-only goal over the
/// formed value.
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
    if owed.is_empty() {
        return Ok(());
    }
    let value = state.class(result)?;
    let binder = Binder::Body {
        at: point,
        results: Some(Results {
            value,
            list: false,
            route: None,
        }),
    };
    let site = Unclaimed {
        point,
        key: (point.block.index(), point.index),
        kind: RecordKind::Construction,
    };
    draft_unclaimed(walk, state, derivation, &site, &owed, &binder)
}
