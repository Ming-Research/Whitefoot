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
//! its position, clause and route at the site it guards; every other
//! carried invariant the site owes is a draft-only goal
//! ([`DraftKind::CarriedInvariant`]).

use std::sync::Arc;

use super::super::relation::{Formed as FormedRelation, Read, Relation, Root, Step, Version};
use super::super::sources::branches::where_variant;
use super::super::sources::contracts::{Binder, Results, clause_roots, may_hold, next_call};
use super::super::sources::derivation::Derivation;
use super::super::sources::obligations::{DraftKind, Formed, RecordKind};
use super::super::sources::{Claim, Goal, Unsupported, Walk};
use super::super::state::facts::{ClauseName, Fact, Selected};
use super::super::state::values::ValueId;
use super::super::state::{Point, State, StateFailure};
use super::{Carried, Subject, carried, lift, part};
use crate::NodePath;
use crate::ir::{IrAnalysisCall, IrAnalysisInstruction, IrBlock, IrInstruction, IrProof, IrRegionKind, IrValueId};
use crate::semantic::model::{CheckedMode, CheckedType, NominalId};
use crate::semantic::obligations::{ObligationRecord, ObligationSubject};
use crate::semantic::postcondition::{
    ParameterDenotation, PayloadRoute, PostconditionPlace, PostconditionPlaceRoot, RelationDatum, RelationTemplate,
};

/// One carried invariant a site owes or gives: the value it is read of.
#[derive(Clone, Debug)]
pub(crate) struct Owed {
    pub(crate) subject: Subject,
    pub(crate) carried: Carried,
}

/// Each invariant `ty` carries, read of `subject`.
fn owed_of(walk: &Walk<'_>, state: &State<'_>, ty: CheckedType, subject: &Subject) -> Vec<Owed> {
    carried(ty, state.types(), walk.context.contracts)
        .into_iter()
        .map(|carried| Owed {
            subject: subject.clone(),
            carried,
        })
        .collect()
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

/// Whether one of two nodes is at or below the other: a record names an
/// invariant by the node its relation is formed at or one around it, and a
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
/// draft-only goal.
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
    for (position, owed) in owed.iter().enumerate() {
        if walk.carried.contains(&(block, index, position)) {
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
                walk.draft(state, derivation, site.point, DraftKind::CarriedInvariant, formed)?;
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
        for owed in owed_of(walk, state, parameter.ty, &subject) {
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
        owed.extend(owed_of(walk, state, ty, &subject));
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
        let subject = Subject {
            root: Root::Result(0),
            version: Version::Exit,
            referent: false,
        };
        owed.extend(owed_of(walk, state, ty, &subject));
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
        owed.extend(owed_of(walk, state, ty, &subject));
    }
    Ok(owed)
}

/// [REL-3] the goal of a record of a type invariant a callee's parameter
/// carries: the invariant of the record's clause over the argument of its
/// position, the struct's own or an enum payload's, owed before the call
/// it guards.
pub(crate) fn requirement_goal(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    record: &ObligationRecord,
) -> Result<Result<Formed, Unsupported>, StateFailure> {
    let ObligationSubject::CallRequirement {
        callee,
        requires_clause,
        subject: Some(position),
    } = &record.subject
    else {
        return Ok(Err(Unsupported::NoInstruction));
    };
    let Some((index, _, call)) = next_call(state, point) else {
        return Ok(Err(Unsupported::NoInstruction));
    };
    if call.callee != *callee {
        return Ok(Err(Unsupported::NoInstruction));
    }
    let owed = call_requirements(walk, state, call)?;
    let block = point.block.index();
    let Some((claimed, owed)) = owed.iter().enumerate().find(|(claimed, owed)| {
        !walk.carried.contains(&(block, index, *claimed))
            && owed.subject.root == Root::Parameter(*position)
            && nested(&owed.carried.invariant.node, requires_clause)
            && matches!(owed.carried.path.as_slice(), [] | [Step::Payload { .. }])
    }) else {
        return Ok(Err(Unsupported::NoContract));
    };
    walk.carried.insert((block, index, claimed));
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
    for owed in call_postconditions(walk, state, call, result)? {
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
fn exit_postconditions(walk: &Walk<'_>, state: &State<'_>) -> Vec<Owed> {
    let function = walk.context.function;
    if walk.context.names.supplied.contains(&function.id) {
        return Vec::new();
    }
    let mut owed = Vec::new();
    if function.result_mode == CheckedMode::Own {
        let subject = Subject {
            root: Root::Result(0),
            version: Version::Exit,
            referent: false,
        };
        owed.extend(owed_of(walk, state, function.result, &subject));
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
        owed.extend(owed_of(walk, state, parameter.ty, &subject));
    }
    owed
}

/// The ordinal of the reference parameter a generated postcondition reads
/// the exit version of, where it reads one rather than a result.
fn exit_parameter(relation: &RelationTemplate) -> Option<u32> {
    relation.operands.iter().flat_map(|term| term.datums()).find_map(|datum| match datum {
        RelationDatum::Parameter {
            ordinal,
            denotation: ParameterDenotation::ExitState,
            ..
        }
        | RelationDatum::Measure(
            _,
            PostconditionPlace {
                root: PostconditionPlaceRoot::ExitParameter { ordinal },
                ..
            },
        ) => Some(*ordinal),
        _ => None,
    })
}

/// The paths a generated postcondition of the result at `ordinal` with
/// `route` reads its invariant through: of a single result, or of field
/// `ordinal` of a result list's one value [CALL-4].
fn result_paths(ordinal: u32, route: Option<PayloadRoute>) -> [Vec<Step>; 2] {
    let routed = route
        .map(|route| Step::Payload {
            variant: route.tag,
            field: route.field,
        })
        .into_iter();
    [
        routed.clone().collect(),
        std::iter::once(Step::Field(ordinal)).chain(routed).collect(),
    ]
}

/// [REL-3, REL-6] the goal of a generated postcondition record at the exit
/// `point`, which returns `value`: the invariant of its clause over the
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
    let Some(ObligationSubject::Postcondition { relation_ordinal }) =
        function.obligations.get(record as usize).map(|record| &record.subject)
    else {
        return Ok(Err(Unsupported::NoInstruction));
    };
    let Some(postcondition) = function.postconditions.get(*relation_ordinal as usize) else {
        return Err(StateFailure(format!("postcondition {relation_ordinal} is not the function's")));
    };
    let selector = &postcondition.selector;
    let (subject, paths) = match exit_parameter(&postcondition.relation) {
        Some(ordinal) => (Root::Parameter(ordinal), [Vec::new(), Vec::new()]),
        None => (Root::Result(0), result_paths(selector.ordinal, selector.route)),
    };
    let owed = exit_postconditions(walk, state);
    let site = (point.block.index(), state.end(point.block).index);
    let Some((claimed, owed)) = owed.iter().enumerate().find(|(claimed, owed)| {
        !walk.carried.contains(&(site.0, site.1, *claimed))
            && owed.subject.root == subject
            && nested(&owed.carried.invariant.node, &selector.block)
            && paths.contains(&owed.carried.path)
    }) else {
        return Ok(Err(Unsupported::NoContract));
    };
    walk.carried.insert((site.0, site.1, claimed));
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
    let owed = exit_postconditions(walk, state);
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

/// The invariants a value of `nominal` carries, read of the formed value.
fn formed_value(walk: &Walk<'_>, state: &State<'_>, nominal: NominalId) -> Vec<Owed> {
    let subject = Subject {
        root: Root::Result(0),
        version: Version::Exit,
        referent: false,
    };
    owed_of(walk, state, CheckedType::Nominal(nominal), &subject)
}

/// Whether the record whose instruction is at `point`, owed at `site`, is
/// owed at an edge that leaves an atomic block [TYPE-11, SHARE-2]: its site
/// is the atomic statement, whose block's end it is placed at, or a
/// statement within the block that leaves it, in whose region it is placed.
/// A formation's site is an expression, which is no region's node.
fn at_atomic_exit(state: &State<'_>, point: Point, site: &NodePath) -> bool {
    let form = state.form();
    let Some(origin) = form
        .blocks
        .get(point.block.index())
        .and_then(|block| block.origins.get(point.index))
    else {
        return false;
    };
    let mut at_site = false;
    let mut current = Some(origin.statement);
    while let Some(region) = current.and_then(|id| form.analysis.regions.get(id.index())) {
        at_site |= region
            .node
            .and_then(|node| form.analysis.nodes.get(node.index()))
            .is_some_and(|node| node == site);
        if region.kind == IrRegionKind::Atomic {
            return at_site;
        }
        current = region.parent;
    }
    false
}

/// [REL-3] the goal of a record of a struct's invariant at a formation of
/// one of its values: the invariant of the record's clause over the value
/// the first formation of the record's construct after `point` in its block
/// builds. A record owed at an edge that leaves an atomic block is listed,
/// the state modelling no such edge yet (#477); one that neither is nor
/// finds its formation has no instruction to be judged at.
pub(crate) fn construction_goal(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    record: &ObligationRecord,
) -> Result<Result<Formed, Unsupported>, StateFailure> {
    let ObligationSubject::CallRequirement { requires_clause, .. } = &record.subject else {
        return Ok(Err(Unsupported::NoInstruction));
    };
    if at_atomic_exit(state, point, &record.site) {
        return Ok(Err(Unsupported::AtomicExit));
    }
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
        let owed = formed_value(walk, state, *nominal);
        let Some((claimed, owed)) = owed.iter().enumerate().find(|(claimed, owed)| {
            !walk.carried.contains(&(block, index, *claimed))
                && owed.carried.path.is_empty()
                && nested(&owed.carried.invariant.node, requires_clause)
        }) else {
            continue;
        };
        walk.carried.insert((block, index, claimed));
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
/// edge, listed by [`construction_goal`]; the analysis phase marks the
/// edges only by those records, so the invariants it records none for, a
/// part's or a range one, are listed once for the hold.
pub(crate) fn hold(walk: &mut Walk<'_>, state: &State<'_>, content: IrValueId) {
    let Some(ty) = value_type(state, content) else {
        return;
    };
    let unrecorded = carried(ty, state.types(), walk.context.contracts)
        .iter()
        .any(|entry| !entry.path.is_empty() || matches!(entry.invariant.formed, Ok(FormedRelation::Forall(_))));
    if unrecorded {
        walk.sources.unformed.push(Unsupported::AtomicExit);
    }
}

/// [STATE-2, INV-2] the invariants the type of a held state carries, each a
/// fact about the state an atomic statement's hold gave the content `content`.
pub(crate) fn held_entry_facts(walk: &Walk<'_>, state: &mut State<'_>, point: Point, content: IrValueId) -> Result<Vec<Fact>, StateFailure> {
    let Some(ty) = value_type(state, content) else { return Ok(Vec::new()) };
    let owed = owed_of(walk, state, ty, &Subject { root: Root::Result(0), version: Version::Exit, referent: false });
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
    let owed = formed_value(walk, state, nominal);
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
