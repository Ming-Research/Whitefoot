//! The payload a rejection of a goal this block forms carries [OP-4, OP-17,
//! REL-6] and its repair [DIAG-5]. Every value a payload or a repair names
//! is spelled by [`spell`]: by the source text of the read or operation that
//! gave it while that text still names it, and otherwise described in words
//! (decisions `payloads-spell-constructs-as-written` and
//! `unwritable-values-are-described-in-words`); the repair's routes follow
//! the goal's disposition (decision `repair-routes-follow-the-goal`), in the
//! one module of repair words.
//!
//! A goal over a ceiling of the derivation has the disposition over a
//! ceiling [DER-2, DIAG-1], and its repair moves the computation that
//! reaches the construct into a function whose `ensures` gives only what
//! the goal reads, so that fewer facts reach it (decision
//! `over-ceiling-goal-moves-its-computation-out`): each route an unproved
//! goal offers adds a fact, which leaves the problem over the ceiling.

use std::collections::{HashMap, HashSet};

use super::super::derive::Outcome;
use super::super::derive::instances::{ATOMS, Ceiling};
use super::Claim;
use super::Walk;
use super::contracts::{Binder, Contract, read_reads};
use super::derivation::Judged;
use super::lost_facts::{Lost, lost};
use super::obligations::{Formed, RecordKind};
use super::range_text::{self, symbols};
use crate::NodePath;
use crate::diagnostic_repairs::{DESCRIBED_CLOSE, DESCRIBED_OPEN, described, sources as words};
use crate::ir::{
    IrAnalysisCall, IrAnalysisInstruction, IrBlockId, IrConstant, IrInstruction, IrNodeId,
    IrOperation, IrPlaceId, IrRootId, IrStep, IrValueId,
};
use crate::semantic::RelationPlace;
use crate::semantic::check::floats::float_value_spelling;
use crate::semantic::constant_conversion::integer_value;
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::relation::{
    Atom, CompareAtom, CompareOp, DomainAtom, DomainSide, Linear, Read, Relation, Root,
    Step as ReadStep, Version, WholeAtom,
};
use crate::semantic::kernel::state::constants::ConstantStep;
use crate::semantic::kernel::state::facts::{ClauseRoots, Fact, Selected, relation_keys};
use crate::semantic::kernel::state::type_parts::PARTS;
use crate::semantic::kernel::state::values::{Condition, Node, Step, ValueId};
use crate::semantic::kernel::state::{
    Evaluated, Member, Members, Point, State, StateFailure, integer_range, truth_tag,
};
use crate::semantic::model::{
    CheckedMeasure, CheckedMode, CheckedNominalKind, CheckedParameter, CheckedType, CheckedValue,
    FloatType, FunctionId, IntegerType,
};

/// Where a value a read or an operation gave comes from.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Origin {
    pub(crate) point: Point,
    pub(crate) node: IrNodeId,
    /// The place a read read.
    pub(crate) place: Option<IrPlaceId>,
    pub(crate) result: IrValueId,
}

/// A goal's disposition [DIAG-1].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Disposition {
    Refuted,
    Unproved,
    /// The problem exceeds this ceiling of the derivation [DER-2].
    OverCeiling(Ceiling),
}

/// The place a contract's or an invariant's relation is written, as REL-3's
/// table names its row, and for a type invariant the site that owes it
/// [REL-6].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Place {
    Requirement,
    Postcondition,
    TypeInvariant(TypeSite),
    LoopHeaderInvariant,
    LocalInvariant,
}

/// Where a type invariant is owed [REL-3].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TypeSite {
    /// As a requirement of a call.
    Call,
    /// As a postcondition at an exit.
    Exit,
    /// At a formation of a value of the type.
    Formation,
    /// At an edge that leaves an atomic block [SHARE-2].
    AtomicExit,
    /// At its declaration, which owes what it reads [REL-4].
    Declaration,
}

/// What a rejection of a goal carries.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Payload {
    pub(crate) rule: &'static str,
    /// The place of a contract's or an invariant's relation [REL-6].
    pub(crate) place: Option<Place>,
    /// The construct that poses the goal, as written.
    pub(crate) construct: String,
    /// The obligation: the goal's relation, spelled.
    pub(crate) obligation: String,
    pub(crate) disposition: Disposition,
    /// The clause, as written, for a contract's goal [REL-6].
    pub(crate) clause: Option<String>,
    /// The instance a contract's goal is judged of [REL-6, DIAG-1]: the
    /// callee of a call's requirement, the function itself at its exits.
    pub(crate) instance: Option<String>,
    /// A contract's first atom not derived, spelled [REL-6]: the failed
    /// endpoint condition, the first residual relation or the obligation
    /// where the judgment has no finer residual.
    pub(crate) first_not_derived: Option<String>,
    /// The read in a range clause's ranges that fails before the clause's
    /// conclusions are judged [REL-4], where one does.
    pub(crate) range_read: Option<RangeRead>,
    /// The repair's alternatives [DIAG-5].
    pub(crate) repairs: Vec<String>,
    /// What the goal lost on the way to it, where putting it back proves the
    /// goal: the checker then words the repair by it.
    pub(crate) lost: Option<Box<Lost>>,
}

/// The condition of a read in a range clause's ranges that is not derived.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct RangeRead {
    /// The condition, in the clause's own names.
    pub(crate) bound: String,
    /// Whether it names a variable an earlier range of the clause binds.
    pub(crate) of_binder: bool,
}

/// The payload of `formed`'s rejection, where `judged` does not prove it.
pub(crate) fn payload(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    formed: &Formed,
    judged: &Judged,
) -> Result<Option<Payload>, StateFailure> {
    // No writer reads a rejection of members judged alone.
    if walk.context.alone.is_some() {
        return Ok(None);
    }
    let disposition = match &judged.outcome {
        Outcome::Proved => return Ok(None),
        Outcome::Refuted => Disposition::Refuted,
        Outcome::Open { .. } => Disposition::Unproved,
        Outcome::OverCeiling(ceiling) => Disposition::OverCeiling(*ceiling),
    };
    name_called_reads(walk, state, point, formed.guarded)?;
    let lost = match disposition {
        Disposition::Unproved => lost(walk, state, point, formed)?.map(Box::new),
        Disposition::Refuted | Disposition::OverCeiling(_) => None,
    };
    let walk = &*walk;
    let of_type = walk.context.contracts.entry_place() == RelationPlace::TypeInvariant;
    let (rule, place) = match formed.kind {
        RecordKind::Bounds => ("OP-4", None),
        RecordKind::IntegerDomain | RecordKind::ConversionDomain => ("OP-17", None),
        RecordKind::RangeFormation(_) => ("REF-4", None),
        RecordKind::CallRequirement => ("REL-6", Some(Place::Requirement)),
        RecordKind::RangeEndpoints if of_type => {
            ("REL-6", Some(Place::TypeInvariant(TypeSite::Declaration)))
        }
        RecordKind::RangeEndpoints => ("REL-6", Some(Place::Requirement)),
        RecordKind::Postcondition => ("REL-6", Some(Place::Postcondition)),
        RecordKind::CarriedRequirement => ("REL-6", Some(Place::TypeInvariant(TypeSite::Call))),
        RecordKind::CarriedPostcondition => ("REL-6", Some(Place::TypeInvariant(TypeSite::Exit))),
        RecordKind::Construction => ("REL-6", Some(Place::TypeInvariant(TypeSite::Formation))),
        RecordKind::AtomicExit => ("REL-6", Some(Place::TypeInvariant(TypeSite::AtomicExit))),
        RecordKind::HeaderInvariant => ("REL-6", Some(Place::LoopHeaderInvariant)),
        RecordKind::LocalInvariant => ("REL-6", Some(Place::LocalInvariant)),
        RecordKind::RelationBounds(RelationPlace::Requirement) => {
            ("REL-6", Some(Place::Requirement))
        }
        RecordKind::RelationBounds(RelationPlace::Postcondition) => {
            ("REL-6", Some(Place::Postcondition))
        }
        RecordKind::RelationBounds(RelationPlace::LoopHeaderInvariant) => {
            ("REL-6", Some(Place::LoopHeaderInvariant))
        }
        RecordKind::RelationBounds(RelationPlace::LocalInvariant) => {
            ("REL-6", Some(Place::LocalInvariant))
        }
        RecordKind::CallSeparation => ("EFF-5", None),
        RecordKind::ExchangeSeparation => ("OP-11", None),
        RecordKind::ReferencePreservation => ("REF-2", None),
        RecordKind::RelationBounds(RelationPlace::TypeInvariant) => {
            ("REL-6", Some(Place::TypeInvariant(TypeSite::Declaration)))
        }
        RecordKind::Condition => ("REL-6", None),
    };
    let contract = rule == "REL-6";
    let construct = formed
        .site
        .as_ref()
        .and_then(|site| match formed.kind {
            RecordKind::RelationBounds(place) => super::contracts::read_place(walk, place, site),
            // A subscript of an assignment's target has no read around it.
            RecordKind::Bounds => node_text(walk, state, site).map(|text| {
                format!(
                    "{}{text}",
                    walk.context
                        .names
                        .bases
                        .get(site)
                        .map_or("", String::as_str)
                )
            }),
            _ => node_text(walk, state, site),
        })
        .or_else(|| match (formed.kind, &formed.goal.claim, &formed.clause) {
            // The analysis form keeps no node for a range clause.
            (RecordKind::HeaderInvariant, Claim::Clause { .. }, Some(clause)) => {
                Some(format!("invariant {clause}"))
            }
            (RecordKind::RangeEndpoints, _, Some(clause)) => Some(format!("requires {clause}")),
            _ => None,
        })
        .unwrap_or_else(|| described("the construct that owes the goal"));
    let obligation = match (&formed.stated, &formed.goal.claim) {
        (Some(stated), Claim::Relation(relation)) if stated.by_values => {
            let spelled = spell_relation(walk, state, point, relation)?;
            if spelled.contains(DESCRIBED_OPEN) {
                stated.instance.clone()
            } else {
                spelled
            }
        }
        (Some(stated), _) => stated.instance.clone(),
        (None, Claim::Relation(relation)) => spell_relation(walk, state, point, relation)?,
        (None, Claim::Defined(check)) => check.spelling.clone(),
        (None, Claim::Clause { .. }) => clause_text(walk, state, formed, None),
        (None, Claim::Instance(_)) => formed
            .clause
            .clone()
            .unwrap_or_else(|| described("the range clause of the contract")),
        // Its records are reported by the paths they compare.
        (None, Claim::Separation(_)) => described("the places stay apart"),
    };
    let conclusion = match (&formed.goal.claim, judged.conclusion) {
        (Claim::Clause { clause, .. }, Some(ordinal)) => {
            range_text::conclusion(&obligation, ordinal, clause.conclusions.len())
        }
        _ => None,
    };
    let first_not_derived = match (contract, &judged.endpoint, judged.residual.first()) {
        (false, _, _) => None,
        (true, Some(atom), _) => Some(match &formed.goal.claim {
            Claim::Clause { .. } => clause_text(walk, state, formed, Some(atom)),
            _ => atom.clone(),
        }),
        (true, None, Some(first)) => {
            let residual = spell_relation(walk, state, point, first)?;
            // A residual with a value no source text names says less than the
            // instance that names it.
            let unnamed = formed.stated.is_some() && residual.contains(DESCRIBED_OPEN);
            Some(if unnamed {
                obligation.clone()
            } else {
                residual
            })
        }
        (true, None, None) => Some(conclusion.unwrap_or_else(|| obligation.clone())),
    };
    let range_read = judged.endpoint.as_ref().map(|bound| {
        let bound_names = range_text::bound_names(&obligation);
        RangeRead {
            bound: bound.clone(),
            of_binder: range_text::free_names(bound)
                .iter()
                .any(|name| bound_names.contains(name)),
        }
    });
    let repairs = match disposition {
        // A read under an earlier bound variable is defined by that
        // variable's range, which no requirement changes.
        Disposition::Unproved if formed.kind == RecordKind::RangeEndpoints => {
            let read = first_not_derived.as_deref().unwrap_or(&obligation);
            let bound = range_text::bound_names(&obligation);
            if range_text::free_names(read)
                .iter()
                .any(|name| bound.contains(name))
            {
                vec![words::change_what_reaches(&construct, read)]
            } else if of_type {
                // A range invariant reads its binder as `v^` and a plain one,
                // which gives the bound, as `v`: no other name of either is a
                // reference.
                vec![words::add_earlier_invariant(
                    &construct,
                    &read.replace('^', ""),
                )]
            } else {
                vec![words::add_requirement_before_range(read, &construct)]
            }
        }
        Disposition::Refuted | Disposition::Unproved if formed.kind == RecordKind::AtomicExit => {
            // The statement that leaves is the atomic statement itself where
            // its block ends.
            let leaves = (!construct.starts_with("atomic ")).then_some(construct.as_str());
            let rebound = formed.stated.as_ref().is_some_and(|stated| stated.rebound);
            vec![words::restore_state(leaves, &obligation, rebound)]
        }
        Disposition::Refuted => vec![words::change_what_reaches(&construct, &obligation)],
        Disposition::Unproved => match &formed.goal.claim {
            Claim::Clause { roots, .. } => {
                range_routes(walk, state, point, formed, roots, &construct, &obligation)?
            }
            claim => {
                let mut alternatives = routes(walk, state, point, formed, &construct, &obligation)?;
                alternatives.extend(unbounded_parts(walk, state, point, claim, &construct)?);
                alternatives
            }
        },
        Disposition::OverCeiling(Ceiling::Atoms)
            if equates_too_many_parts(state, &formed.goal.claim) =>
        {
            vec![words::state_only_the_parts(&obligation)]
        }
        Disposition::OverCeiling(_) => vec![words::move_computation_out(&construct, &obligation)],
    };
    Ok(Some(Payload {
        rule,
        place,
        construct,
        obligation,
        disposition,
        clause: formed.clause.clone(),
        instance: instance(walk, state, formed),
        first_not_derived,
        range_read,
        repairs,
        lost,
    }))
}

/// Whether `claim` is, or concludes, the equality of two values whose parts
/// alone are more than a problem's atoms, so that it is over that ceiling
/// whatever reaches it.
fn equates_too_many_parts(state: &State<'_>, claim: &Claim) -> bool {
    fn equates(relation: &Relation<ValueId>) -> bool {
        match relation {
            Relation::Atom(Atom::Compare(atom)) => atom.op() == CompareOp::Eq,
            Relation::Atom(Atom::Whole(atom)) => atom.equal(),
            // A payload part's, where both values hold its variant.
            Relation::Or(ways) => ways.last().is_some_and(equates),
            _ => false,
        }
    }
    match claim {
        Claim::Relation(relation) if relation.names_unlisted() => true,
        Claim::Relation(relation @ Relation::And(parts)) if parts.iter().all(equates) => {
            let mut compared = Vec::new();
            relation_keys(relation, &mut compared);
            // A literal is folded into the comparison and is no atom.
            compared.retain(|value| state.constant_value(*value).is_none());
            compared.sort_unstable();
            compared.dedup();
            compared.len() > ATOMS
        }
        Claim::Clause { clause, .. } => clause.conclusions.iter().any(Relation::names_unlisted),
        Claim::Relation(_) | Claim::Defined(_) | Claim::Instance(_) | Claim::Separation(_) => false,
    }
}

/// The instance a contract's or an invariant's goal is judged of [REL-6,
/// DIAG-1]: the callee of the call a requirement guards, or the function
/// whose exit owes a postcondition, whose body owes an invariant or whose
/// own requirement reads a subscript.
fn instance(walk: &Walk<'_>, state: &State<'_>, formed: &Formed) -> Option<String> {
    match formed.kind {
        RecordKind::RelationBounds(_)
        | RecordKind::Postcondition
        | RecordKind::CarriedPostcondition
        | RecordKind::Construction
        | RecordKind::AtomicExit
        | RecordKind::HeaderInvariant
        | RecordKind::RangeEndpoints
        | RecordKind::LocalInvariant => Some(walk.context.names.function.clone()),
        RecordKind::CallRequirement | RecordKind::CarriedRequirement => {
            let (block, index) = formed.guarded?;
            match state.form().blocks.get(block)?.instructions.get(index)? {
                IrInstruction::Analysis(
                    IrAnalysisInstruction::Call { call, .. }
                    | IrAnalysisInstruction::ContextStart { call, .. },
                ) => walk.context.names.functions.get(&call.callee).cloned(),
                _ => None,
            }
        }
        _ => None,
    }
}

/// The routes an unproved goal's repair offers. A requirement's read is
/// owed before the body, which no guard reaches: an earlier requirement
/// gives its bound (decision `out-of-order-requirement-is-moved`), as an
/// earlier invariant of the type gives a type invariant's. A
/// postcondition's read is owed at an exit, whose statement no guard can
/// enclose apart from the clause: its bound is established before the exit,
/// or by a requirement where one can state it. For any
/// other goal: a guard always; a requirement where every value it reads is a
/// parameter's entry value, spelled as the entry names each, where it does
/// [REL-3]; a loop invariant inside a loop; a
/// callee's `ensures` for each call result it reads. A test of a `Bool`
/// names the variant in a clause and uses the value in a guard [REL-5].
fn routes(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    formed: &Formed,
    construct: &str,
    obligation: &str,
) -> Result<Vec<String>, StateFailure> {
    if let (
        RecordKind::RelationBounds(
            place @ (RelationPlace::Requirement | RelationPlace::TypeInvariant),
        ),
        Some(site),
        Claim::Relation(goal),
    ) = (formed.kind, &formed.site, &formed.goal.claim)
    {
        let later = super::contracts::later_requirement(walk, state, point, site, goal)?;
        return Ok(vec![match (place, later) {
            (RelationPlace::TypeInvariant, Some(clause)) => {
                words::move_invariant(&clause, construct, obligation)
            }
            (RelationPlace::TypeInvariant, None) => {
                words::add_earlier_invariant(construct, obligation)
            }
            (_, Some(clause)) => words::move_requirement(&clause, construct, obligation),
            (_, None) => words::add_earlier_requirement(construct, obligation),
        }]);
    }
    let mut routes = Vec::new();
    let values = formed.goal.claim.named();
    let range = matches!(formed.goal.claim, Claim::Instance(_));
    let requirement = match &formed.goal.claim {
        Claim::Instance(_) => None,
        _ if values.is_empty() || !values.iter().all(|value| entry_held(state, *value)) => None,
        Claim::Relation(relation) => required(walk, state, relation)?,
        _ => Some(obligation.to_owned()),
    };
    if let Some(requirement) = &requirement {
        routes.push(words::add_requirement(requirement));
    }
    if let (RecordKind::RelationBounds(place @ RelationPlace::Postcondition), Some(site)) =
        (formed.kind, &formed.site)
    {
        let exit = super::obligations::exit_statement(state, point)
            .and_then(|exit| node_text(walk, state, exit))
            .unwrap_or_else(|| described("the exit that owes the goal"));
        let replaced = match super::contracts::subscript_at(walk, place, site) {
            Some(subscript) => super::contracts::reads_replaced_entry(state, point, subscript)?,
            None => false,
        };
        routes.push(if replaced {
            words::establish_before_change(requirement.as_deref().unwrap_or(obligation), &exit)
        } else {
            words::establish_before_exits(obligation, &exit)
        });
        return Ok(routes);
    }
    // [DIAG-5] a loop header evaluates nothing a guard could reach, and the
    // relation that fails to be read is the loop's own invariant: the checker
    // that knows the invariant's name and its loop's binder words the rest
    // (decision `counted-loop-binder-bound-gets-range-forms`).
    if formed.kind == RecordKind::RelationBounds(RelationPlace::LoopHeaderInvariant) {
        return Ok(routes);
    }
    // The instance a certificate's step names may read what no loop header
    // can.
    if !range && available_at_header(walk, state, point.block, obligation) {
        routes.push(words::add_loop_invariant(obligation));
    }
    let mut callees = values
        .iter()
        .filter_map(|value| call_result_callee(state, *value))
        // The program writes no contract of a definition the build supplies.
        .filter(|callee| !walk.context.names.supplied.contains(callee))
        .filter_map(|callee| walk.context.names.functions.get(&callee).cloned())
        .collect::<Vec<_>>();
    callees.dedup();
    for callee in callees {
        routes.push(words::add_callee_ensures(&callee, obligation));
    }
    if range {
        routes.push(words::add_range_loop(construct, obligation));
        return Ok(routes);
    }
    let condition = match &formed.goal.claim {
        Claim::Relation(relation) => written(walk, state, point, relation, Wording::Condition)?,
        _ => Some(obligation.to_owned()),
    };
    if formed.kind.carried()
        && condition
            .as_deref()
            .is_some_and(|condition| condition.contains(DESCRIBED_OPEN))
    {
        routes.push(match &formed.stated {
            Some(_) => words::add_guard(construct, obligation, obligation),
            None => words::name_the_value(construct, obligation),
        });
        return Ok(routes);
    }
    routes.push(match condition {
        Some(condition) => words::add_guard(construct, &condition, obligation),
        None => words::add_match(construct, obligation),
    });
    Ok(routes)
}

/// The route for each integer or measure `claim` names that a join left with
/// no bound because it comes after those of the joined value's type that a join
/// bounds [STATE-4], which also says so.
fn unbounded_parts(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    claim: &Claim,
    construct: &str,
) -> Result<Vec<String>, StateFailure> {
    let mut routes = Vec::new();
    for value in claim.named() {
        let Some(path) = state.past_bounded_parts(value)? else {
            continue;
        };
        let text = spell(walk, state, point, value)?;
        let part = if text.contains(DESCRIBED_OPEN) {
            path
        } else {
            text
        };
        // Both operands may be the same part, as in a square.
        let route = words::bind_before_join(&part, construct, PARTS);
        if !routes.contains(&route) {
            routes.push(route);
        }
    }
    Ok(routes)
}

/// The routes an unproved range clause's repair offers, each where the clause
/// it writes forms [REL-3]: at a call, a requirement of the function, for a
/// goal over its parameters' entry values, spelled in its parameters alone
/// and named as no other clause of its contract; a loop invariant around a
/// call in a loop, where the clause reads no binding of the loop's body; an
/// `ensures` of each written function whose result it reads; and a loop
/// before the call that establishes it. No guard states a range clause, so
/// where none of these serves, the repair changes what reaches the construct.
fn range_routes(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    formed: &Formed,
    roots: &ClauseRoots,
    construct: &str,
    obligation: &str,
) -> Result<Vec<String>, StateFailure> {
    let mut values = Vec::with_capacity(roots.len());
    for (_, _, root) in roots {
        values.extend(state.read_root(*root, &[], &[])?);
    }
    let mut routes = Vec::new();
    let written = !obligation.contains(DESCRIBED_OPEN) && range_text::range_terms(obligation);
    let parameter = |name: &&str| {
        walk.context
            .function
            .parameters
            .iter()
            .any(|parameter| parameter.name == **name)
    };
    let (contracts, function) = (walk.context.contracts, walk.context.function.id);
    let named = |contract: &super::contracts::Contract| {
        range_text::clause_name(&contract.spelling)
            .is_some_and(|name| range_text::clause_name(obligation) == Some(name))
    };
    let states = |text: &str| {
        range_text::range_terms(text)
            && range_text::free_names(text).iter().all(parameter)
            && !range_text::bound_names(text).iter().any(parameter)
            && !contracts
                .requirements(function)
                .iter()
                .chain(contracts.postconditions(function))
                .any(named)
    };
    let called = formed.kind == RecordKind::CallRequirement;
    let entry_values = !values.is_empty() && values.iter().all(|value| entry_held(state, *value));
    // The goal as written serves only where each parameter it names still
    // means what it meant at entry: a requirement's `n` is the entry's, not
    // the value the body has since assigned, and its `v^` the referent `v`
    // named then, not one the body has since set `v` to. A referent written in
    // place is already not held from entry.
    let mut named_at_entry = true;
    if called && written && entry_values {
        for name in range_text::free_names(obligation) {
            let parameters = &walk.context.function.parameters;
            let Some(parameter) = parameters.iter().find(|parameter| parameter.name == name) else {
                continue;
            };
            named_at_entry &= if parameter.mode == CheckedMode::Own {
                places_hold_entry(walk, state, point, parameter, obligation)?
            } else {
                state.names_entry_path(point, parameter.binding)
            };
        }
    }
    let requirement = if called && written && entry_values && named_at_entry && states(obligation) {
        Some(obligation.to_owned())
    } else {
        clause_at_entry(walk, state, formed, roots)?.filter(|text| states(text))
    };
    if let Some(requirement) = requirement {
        routes.push(words::add_requirement(&requirement));
    } else if let Some((callee, declarations)) = restatement(walk, state, point, formed)? {
        routes.push(words::restate_requirement(&callee, &declarations));
    }
    if written && called && available_at_header(walk, state, point.block, obligation) {
        routes.push(words::add_loop_invariant(obligation));
    }
    let mut callees = values
        .iter()
        .filter_map(|value| call_result_callee(state, *value))
        .filter(|callee| !walk.context.names.supplied.contains(callee))
        .filter_map(|callee| walk.context.names.functions.get(&callee).cloned())
        .collect::<Vec<_>>();
    callees.dedup();
    for callee in callees {
        routes.push(words::add_callee_ensures(&callee, obligation));
    }
    if written && called {
        routes.push(words::add_range_loop(construct, obligation));
    }
    if routes.is_empty() {
        routes.push(words::change_what_reaches(construct, obligation));
    }
    Ok(routes)
}

/// Whether `name` is a parameter whose value, a reference's referent, is at
/// `point` the one held where the body was entered.
fn holds_entry(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    name: &str,
) -> Result<bool, StateFailure> {
    let parameters = &walk.context.function.parameters;
    let (Some(position), Some(entry)) = (
        parameters
            .iter()
            .position(|parameter| parameter.name == name),
        entry_point(state),
    ) else {
        return Ok(false);
    };
    let (Ok(ordinal), Some(mode)) = (
        u32::try_from(position),
        parameters.get(position).map(|held| held.mode),
    ) else {
        return Ok(false);
    };
    let steps = if mode == CheckedMode::Own {
        Vec::new()
    } else {
        vec![ReadStep::Referent]
    };
    read_holds_entry(state, point, entry, ordinal, steps)
}

/// Whether the place the `steps` select from the parameter at `ordinal` holds
/// at `point` the value it held at `entry`.
fn read_holds_entry(
    state: &mut State<'_>,
    point: Point,
    entry: Point,
    ordinal: u32,
    steps: Vec<ReadStep>,
) -> Result<bool, StateFailure> {
    let read = Read {
        root: Root::Parameter(ordinal),
        steps,
        version: Version::AtPoint,
        domain: DomainSide::HoldsWhereDefined,
    };
    let held = (Binder::Body {
        at: entry,
        results: None,
    })
    .resolve(state, &read)?;
    Ok(held.is_some()
        && held
            == (Binder::Body {
                at: point,
                results: None,
            })
            .resolve(state, &read)?)
}

/// Whether each place `obligation` writes from the by-value `parameter` holds
/// at `point` the value it held at entry: an assignment to a part it does not
/// write leaves the requirement meaning the same.
fn places_hold_entry(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    parameter: &CheckedParameter,
    obligation: &str,
) -> Result<bool, StateFailure> {
    let parameters = &walk.context.function.parameters;
    let position = parameters
        .iter()
        .position(|held| held.name == parameter.name);
    let (Some(Ok(ordinal)), Some(entry)) = (position.map(u32::try_from), entry_point(state)) else {
        return Ok(false);
    };
    for place in range_text::places_of(obligation, &parameter.name) {
        let Some(steps) = place.and_then(|place| read_steps(state, parameter.ty, &place)) else {
            return Ok(false);
        };
        if !read_holds_entry(state, point, entry, ordinal, steps)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The steps of a read that selects `members` of a value of `ty`, struct
/// fields and measures; `None` for any other member.
fn read_steps(state: &State<'_>, mut ty: CheckedType, members: &[&str]) -> Option<Vec<ReadStep>> {
    let types = state.types();
    let mut steps = Vec::new();
    for &member in members {
        let fields = match ty {
            CheckedType::Nominal(id) => match &types.nominals.get(id.0 as usize)?.kind {
                CheckedNominalKind::Struct { fields } => Some(fields),
                _ => None,
            },
            _ => None,
        };
        let field =
            fields.and_then(|fields| (0..).zip(fields).find(|(_, field)| field.name == member));
        if let Some((ordinal, field)) = field {
            ty = field.ty;
            steps.push(ReadStep::Field(ordinal));
        } else {
            steps.push(ReadStep::Measure(match member {
                "len" => CheckedMeasure::Length,
                "cap" => CheckedMeasure::Capacity,
                "bytes" => CheckedMeasure::Bytes,
                _ => return None,
            }));
        }
    }
    Some(steps)
}

/// The callee whose range requirement `formed` is a goal of, and the
/// declarations that restate it in this function's contract
/// [`range_text::restated`], where its text names a definition instead of
/// writing it out, so that no other route writes the clause. The restated
/// clause takes no invariant name the function declares, and its bound
/// variables and definitions no name of a value the function's contract sees,
/// so that none redeclares another [TYPE-6].
fn restatement(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    formed: &Formed,
) -> Result<Option<(String, Vec<String>)>, StateFailure> {
    let Some((contract, call, written)) = called_clause(walk, state, formed) else {
        return Ok(None);
    };
    let Some(passed) = range_text::arguments(&written) else {
        return Ok(None);
    };
    let clause = &contract.spelling;
    if !range_text::at_call(clause, &contract.names, &passed).1 {
        return Ok(None);
    }
    // The restatement goes into every declaration of the function [MOD-7],
    // so none of them may declare a name it takes.
    let Some(name) = range_text::clause_name(clause) else {
        return Ok(None);
    };
    let Some(declared) = walk.context.taken else {
        return Ok(None);
    };
    let declared = declared(walk.context.function.id);
    let mut taken = walk
        .context
        .function
        .parameters
        .iter()
        .map(|parameter| parameter.name.as_str())
        .collect::<Vec<_>>();
    taken.extend(declared.values.iter().map(String::as_str));
    taken.extend(declared.module_values.iter().map(String::as_str));
    if declared.invariants.iter().any(|held| held == name)
        || range_text::bound_names(clause)
            .iter()
            .any(|bound| taken.contains(bound))
    {
        return Ok(None);
    }
    // [REL-3] a result's name and a route's binder differ from every
    // definition, and [TYPE-6] a definition is live around the variables the
    // contract's clauses bind. A variable the restated clause binds may have
    // any of these.
    taken.extend(declared.result_names.iter().map(String::as_str));
    taken.extend(declared.clause_variables.iter().map(String::as_str));
    // An argument states the same in this contract where it is a literal, or
    // names a parameter whose value at the call is the one held at entry.
    let mut restating = Vec::new();
    for (label, argument) in &passed {
        let place = argument
            .strip_prefix('&')
            .or_else(|| argument.strip_prefix("move "))
            .unwrap_or(argument);
        // [FORM-5] a negative literal carries its sign.
        let literal = argument.strip_prefix('-').unwrap_or(argument);
        if literal.starts_with(|first: char| first.is_ascii_digit() || first == '\'')
            || (range_text::range_terms(place) && holds_entry(walk, state, point, place)?)
        {
            restating.push(*label);
        }
    }
    let restated = range_text::restated(clause, &contract.names, &passed, &restating, &taken);
    Ok(restated.and_then(|restated| {
        Some((
            walk.context.names.functions.get(&call.callee)?.clone(),
            restated,
        ))
    }))
}

/// The text of a range clause's goal, or of `atom`, a condition of one of
/// its endpoints: as the clause writes it, and at a call with the arguments
/// in the place of the callee's parameters [REL-3].
fn clause_text(walk: &Walk<'_>, state: &State<'_>, formed: &Formed, atom: Option<&str>) -> String {
    let Some(text) = atom.or(formed.clause.as_deref()) else {
        return described("the range clause of the contract");
    };
    if formed.kind != RecordKind::CallRequirement {
        return text.to_owned();
    }
    let called = called_clause(walk, state, formed).and_then(|(contract, _, written)| {
        Some(range_text::at_call(text, &contract.names, &range_text::arguments(&written)?).0)
    });
    called.unwrap_or_else(|| described("the callee's range clause"))
}

/// The callee's range requirement `formed` is a goal of, with the call that
/// owes it and that call's text, where the text writes each argument.
fn called_clause<'c, 'f>(
    walk: &Walk<'c>,
    state: &State<'f>,
    formed: &Formed,
) -> Option<(&'c Contract, &'f IrAnalysisCall, String)> {
    if formed.kind != RecordKind::CallRequirement {
        return None;
    }
    let (call, written) = guarded_call(walk, state, formed.guarded?)?;
    let contract = walk
        .context
        .contracts
        .requirement(call.judged_by()?, formed.relation.as_ref()?)?;
    let complete = range_text::arguments(&written)?.len() == call.arguments.len();
    complete.then_some((contract, call, written))
}

/// The call at the instruction `index` of `block`, with its text.
fn guarded_call<'f>(
    walk: &Walk<'_>,
    state: &State<'f>,
    (block, index): (usize, usize),
) -> Option<(&'f IrAnalysisCall, String)> {
    let form = state.form();
    let IrInstruction::Analysis(
        IrAnalysisInstruction::Call { call, .. } | IrAnalysisInstruction::ContextStart { call, .. },
    ) = form.blocks.get(block)?.instructions.get(index)?
    else {
        return None;
    };
    let written = node_text(walk, state, form.analysis.nodes.get(call.site.index())?)?;
    Some((call.as_ref(), written))
}

/// The callee's range requirement `formed` is a goal of, in the names the
/// function's entry has for the values the clause reads, `roots`; `None`
/// where one has no such name, so that no requirement can state it [REL-3].
fn clause_at_entry(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    formed: &Formed,
    roots: &ClauseRoots,
) -> Result<Option<String>, StateFailure> {
    let (Some((contract, call, written)), Some(entry)) =
        (called_clause(walk, state, formed), entry_point(state))
    else {
        return Ok(None);
    };
    let Some(passed) = range_text::arguments(&written) else {
        return Ok(None);
    };
    let mut named = HashMap::new();
    for (root, _, read) in roots {
        let Root::Parameter(position) = root else {
            return Ok(None);
        };
        let position = *position as usize;
        let (Some((_, argument)), Some(actual)) =
            (passed.get(position), call.arguments.get(position))
        else {
            return Ok(None);
        };
        let Some(value) = state.read_root(*read, &[], &[])? else {
            return Ok(None);
        };
        // A reference passed on is the parameter that names it, where its
        // referent is still the one held at entry.
        let parameter = walk
            .context
            .function
            .parameters
            .iter()
            .position(|parameter| {
                parameter.name == *argument && parameter.mode != CheckedMode::Own
            });
        let text = match parameter.and_then(|parameter| u32::try_from(parameter).ok()) {
            Some(parameter) => {
                let whole = Read {
                    root: Root::Parameter(parameter),
                    steps: vec![ReadStep::Referent],
                    version: Version::AtPoint,
                    domain: DomainSide::HoldsWhereDefined,
                };
                let held = (Binder::Body {
                    at: entry,
                    results: None,
                })
                .resolve(state, &whole)?;
                (held == Some(value)).then(|| (*argument).to_owned())
            }
            None if entry_held(state, value) => {
                let text = spell(walk, state, entry, value)?;
                Some(if actual.reference.is_some() {
                    format!("&{text}")
                } else {
                    text
                })
            }
            None => None,
        };
        let Some(text) = text else {
            return Ok(None);
        };
        named.insert(position, text);
    }
    let unread = described("a value the call passes");
    let arguments = passed
        .iter()
        .enumerate()
        .map(|(position, (name, _))| (*name, named.get(&position).unwrap_or(&unread).as_str()))
        .collect::<Vec<_>>();
    let text = range_text::at_call(&contract.spelling, &contract.names, &arguments).0;
    Ok((!text.contains(DESCRIBED_OPEN)).then_some(text))
}

/// A loop invariant can mention only names in scope before the body.
fn available_at_header(
    walk: &Walk<'_>,
    state: &State<'_>,
    block: IrBlockId,
    obligation: &str,
) -> bool {
    state.in_loop(block)
        && !range_text::free_names(obligation)
            .iter()
            .any(|name| declared_in_loop(walk, state, block, name))
}

/// Whether the body of the innermost loop around `block` declares the
/// binding `name`, which that loop's header cannot read [REL-3].
fn declared_in_loop(walk: &Walk<'_>, state: &State<'_>, block: IrBlockId, name: &str) -> bool {
    let form = state.form();
    state
        .innermost_loop(block)
        .iter()
        .filter_map(|block| form.blocks.get(*block))
        .any(|block| {
            block
                .instructions
                .iter()
                .zip(&block.origins)
                .any(|(instruction, origin)| {
                    matches!(
                        instruction,
                        IrInstruction::Analysis(
                            IrAnalysisInstruction::Write { declares: true, .. }
                                | IrAnalysisInstruction::Rebind { declares: true, .. }
                        )
                    ) && walk
                        .context
                        .names
                        .nodes
                        .get(origin.node.index())
                        .and_then(Option::as_ref)
                        .is_some_and(|text| {
                            let first = text.lines().next().unwrap_or_default();
                            let declared = first
                                .split_once(" = ")
                                .map_or(first, |(declared, _)| declared);
                            range_text::free_names(declared).contains(&name)
                        })
                })
        })
}

/// How many operations deep a value computed from entry values is spelled.
const ENTRY_DEPTH: usize = 16;

/// Whether `value` is computed from the parameters' entry values alone, at
/// most [`ENTRY_DEPTH`] operations deep. It reads the operands one depth at a
/// time, each value once at a depth, so an operand many operations share
/// costs what one use of it does.
pub(crate) fn entry_held(state: &State<'_>, value: ValueId) -> bool {
    let mut level = HashSet::from([value]);
    for _ in 0..=ENTRY_DEPTH {
        let mut below = HashSet::new();
        for value in level {
            #[cfg(test)]
            ENTRY_READS.with(|reads| reads.set(reads.get() + 1));
            match state.node(value) {
                Node::Entry { .. }
                | Node::Constant(_)
                | Node::ConstGeneric(_)
                | Node::Identity { .. }
                | Node::DerivedConst(_)
                | Node::NamedConst(_) => {}
                Node::Operation { operands, .. } => below.extend(operands.iter().copied()),
                Node::Product(factors) => below.extend(factors.iter().copied()),
                _ => return false,
            }
        }
        level = below;
    }
    level.is_empty()
}

#[cfg(test)]
thread_local! {
    /// How many values [`entry_held`] read on this thread.
    pub(crate) static ENTRY_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The function whose call gave `value`, where a call did.
fn call_result_callee(state: &State<'_>, value: ValueId) -> Option<FunctionId> {
    // A goal about a returned variant names the tag of the call result.
    let value = match state.node(value) {
        Node::Sub { value, path } if path.as_slice() == [Step::Tag] => *value,
        _ => value,
    };
    let Node::Opaque(result) = state.node(value) else {
        return None;
    };
    let (block, Some(index)) = state.definition(*result)? else {
        return None;
    };
    match state.form().blocks.get(block)?.instructions.get(index)? {
        IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) => Some(call.callee),
        IrInstruction::Analysis(IrAnalysisInstruction::ContextAwait { start, .. }) => {
            super::contracts::started(state, *start).map(|(_, call)| call.callee)
        }
        _ => None,
    }
}

/// The source text of the node at `path` of the function.
pub(crate) fn node_text(walk: &Walk<'_>, state: &State<'_>, path: &NodePath) -> Option<String> {
    let index = state
        .form()
        .analysis
        .nodes
        .iter()
        .position(|node| node == path)?;
    walk.context.names.nodes.get(index).cloned().flatten()
}

/// Whether a read of `place` carries its own source node: a measure read and
/// a named constant's read carry the node of the expression around them.
pub(crate) fn has_own_node(state: &State<'_>, place: IrPlaceId) -> bool {
    let form = state.form();
    let Some(place) = form.analysis.places.get(place.index()) else {
        return false;
    };
    let constant = form
        .analysis
        .roots
        .get(place.base.index())
        .is_some_and(|root| {
            matches!(
                root.key,
                crate::ir::IrRootKey::Storage(crate::semantic::CheckedPlaceRoot::Constant(_))
            )
        });
    !constant && !matches!(place.steps.last(), Some(crate::ir::IrStep::Measure(_)))
}

/// The integer type of the first of `values` the state types as an integer.
fn integer_type_of(
    state: &State<'_>,
    values: impl IntoIterator<Item = ValueId>,
) -> Option<IntegerType> {
    values
        .into_iter()
        .find_map(|value| match state.type_of(value) {
            Some(CheckedType::Integer(ty)) => Some(ty),
            _ => None,
        })
}

/// `value` as a literal of `ty`, where `ty` holds it, and otherwise
/// described in words (decision `normalized-constants-are-source-literals`).
pub(crate) fn literal(ty: Option<IntegerType>, value: &Num) -> String {
    match ty.map(|ty| (ty, integer_range(ty))) {
        Some((ty, (least, greatest)))
            if value
                .small()
                .is_some_and(|value| (least..=greatest).contains(&value)) =>
        {
            format!("{value}_{}", ty.name())
        }
        _ => described(&format!("the integer {value}")),
    }
}

/// `value` at `point`, as the writer would write it: the source text of the
/// read or operation that gave it, while every place that text reads still
/// holds what it held there; a named constant's read by its name and steps; a
/// constant as its literal; a value only the relation judged there reads by
/// the text of that read; any other value described in words.
pub(crate) fn spell(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    value: ValueId,
) -> Result<String, StateFailure> {
    if let Some(text) = walk.spelled.get(&(value, point)) {
        return Ok(text.clone());
    }
    if let Some(text) = current_text(walk, state, point, value, 0)? {
        return Ok(text);
    }
    if let Some((name, steps)) = state.constant_read(value) {
        let mut text = name.to_owned();
        for step in steps {
            match step {
                ConstantStep::Field(field) => {
                    text.push('.');
                    text.push_str(field);
                }
                ConstantStep::Index(index) => {
                    text.push('[');
                    text.push_str(&spell(walk, state, point, index)?);
                    text.push(']');
                }
            }
        }
        return Ok(text);
    }
    match state.constant_value(value) {
        Some(CheckedValue::Integer { ty, bits }) => {
            return Ok(format!("{}_{}", integer_value(ty, bits), ty.name()));
        }
        Some(CheckedValue::Float { ty, bits }) => return Ok(float_value_spelling(ty, bits)),
        _ => {}
    }
    if let Some(IrOperation::Constant(IrConstant::Bool(truth))) = state.row(value) {
        return Ok(if *truth { "True()" } else { "False()" }.to_owned());
    }
    if let Some(named) = walk.named.get(&(value, point)) {
        return Ok(named.clone());
    }
    if let Node::Sum { terms, constant } = state.node(value).clone() {
        let text = spell_linear(
            walk,
            state,
            point,
            &Linear { terms, constant },
            Some(IntegerType::U64),
        )?;
        if !text.contains(DESCRIBED_OPEN) {
            return Ok(text);
        }
    }
    if let Node::Product(factors) = state.node(value).clone() {
        let mut spelled = Vec::with_capacity(factors.len());
        for factor in factors {
            spelled.push(grouped(spell(walk, state, point, factor)?));
        }
        let text = spelled
            .into_iter()
            .reduce(|left, right| format!("{} * {right}", grouped(left)));
        if let Some(text) = text.filter(|text| !text.contains(DESCRIBED_OPEN)) {
            return Ok(text);
        }
    }
    // An array's length is a constant no read of the program gives a type. A
    // truth value's or a variant's tag is one too, typed `u32`, and is no
    // integer the writer has.
    if let Node::Constant(constant) = *state.node(value) {
        let ty = integer_type_of(state, [value]);
        if ty != Some(IntegerType::U32) {
            return Ok(side_literal(ty, &Num::from(constant)));
        }
    }
    if let Node::ConstGeneric(declaration) = state.node(value)
        && let Some(name) = walk.context.names.generics.get(declaration)
    {
        return Ok(name.clone());
    }
    if let Node::Identity { parameter, one } = state.node(value)
        && let Some(name) = walk.context.names.generics.get(parameter)
    {
        return Ok(format!("{}_{name}", u8::from(*one)));
    }
    if let Some(text) = stored_text(walk, state, point, value)? {
        return Ok(text);
    }
    Ok(described(&description(walk, state, value)))
}

/// The parameter whose storage `root` is, with its ordinal.
fn parameter_of<'w>(
    walk: &'w Walk<'_>,
    state: &State<'_>,
    root: IrRootId,
) -> Option<(u32, &'w CheckedParameter)> {
    let key = &state.form().analysis.roots.get(root.index())?.key;
    (0_u32..)
        .zip(&walk.context.function.parameters)
        .find(|(_, parameter)| {
            *key == crate::ir::IrRootKey::Storage(crate::semantic::CheckedPlaceRoot::Binding(
                parameter.binding,
            ))
        })
}

/// The path that names `value` at `point`, where a parameter's storage holds
/// it there or it is a part of a value such a path or a read names: no read
/// of the body or of a relation need give a part's text, as an equality of
/// two structs reads each field of both [DIAG-1].
fn stored_text(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    value: ValueId,
) -> Result<Option<String>, StateFailure> {
    let (root, path) = match state.node(value).clone() {
        Node::Entry { root, path } => (root, path),
        Node::Leaf { content, path } | Node::Header { content, path } => {
            match state.content_root(content) {
                Some(root) => (root, path),
                None => return Ok(None),
            }
        }
        Node::Sub { value, path } => {
            let Some(members) = state.members_of_value(value, &path)? else {
                return Ok(None);
            };
            let whole = spell(walk, state, point, value)?;
            let members = members_text(walk, state, point, &members)?;
            return Ok(members
                .filter(|_| range_text::is_path(&whole))
                .map(|members| whole + &members));
        }
        _ => return Ok(None),
    };
    let parameter = parameter_of(walk, state, root);
    let (Some((ordinal, parameter)), Some(mut members)) =
        (parameter, state.members_of_root(root, &path)?)
    else {
        return Ok(None);
    };
    let Some(below) = members_text(walk, state, point, &members)? else {
        return Ok(None);
    };
    let mut text = parameter.name.clone();
    if parameter.mode != CheckedMode::Own {
        text.push('^');
        members.steps.insert(0, ReadStep::Referent);
    }
    text.push_str(&below);
    let read = Read {
        root: Root::Parameter(ordinal),
        steps: members.steps,
        version: Version::AtPoint,
        domain: DomainSide::HoldsWhereDefined,
    };
    let held = state.read_binding(point, &read, &members.subscripts)?;
    Ok((held == Some(value)).then_some(text))
}

/// `members` as a path writes them at `point`; `None` where a subscript has
/// no text there.
fn members_text(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    members: &Members,
) -> Result<Option<String>, StateFailure> {
    let mut text = String::new();
    for member in &members.written {
        match member {
            Member::Named(name) => {
                text.push('.');
                text.push_str(name);
            }
            Member::Element(index) => {
                let index = spell(walk, state, point, *index)?;
                if index.contains(DESCRIBED_OPEN) {
                    return Ok(None);
                }
                text.push('[');
                text.push_str(&index);
                text.push(']');
            }
        }
    }
    Ok(Some(text))
}

/// Keeps the text of each of `reads`, a relation's as written, for the value
/// it names at `point`, and for the one it names where the body is entered.
/// An invariant and a postcondition read places no instruction of the body
/// need read, so [`spell`] takes the text from here for a value nothing in
/// the body gives a spelling [DIAG-1].
pub(crate) fn name_reads(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    reads: &[(Read, String)],
) -> Result<(), StateFailure> {
    // A value shared by several reads is evaluated once at each point.
    let (mut at_point, mut at_entry) = (Evaluated::new(), Evaluated::new());
    for (read, text) in reads {
        // The text names the present state at each of the two points, where
        // a postcondition's read may be of another version.
        let read = Read {
            version: Version::AtPoint,
            ..read.clone()
        };
        let entry = entry_point(state).filter(|_| named_at_entry(walk, &read));
        let entry = entry.map(|at| (at, &mut at_entry));
        for (at, evaluated) in std::iter::once((point, &mut at_point)).chain(entry) {
            let binder = Binder::Body { at, results: None };
            if matches!(read.root, Root::Apply(_))
                && !written_in_present(state, binder, &read, text)?
            {
                continue;
            }
            if let Some(value) = binder.resolve_in(state, &read, evaluated)? {
                walk.named
                    .entry((value, at))
                    .or_insert_with(|| text.clone());
            }
        }
    }
    Ok(())
}

/// Whether `text`, which writes the operation `read` applies, names it by the
/// state at `binder`'s point: each value it is over holds there what it held
/// at the version the relation reads.
fn written_in_present(
    state: &mut State<'_>,
    binder: Binder<'_>,
    read: &Read,
    text: &str,
) -> Result<bool, StateFailure> {
    if text.contains("entry(") {
        return Ok(false);
    }
    let mut reads = Vec::new();
    read_reads(read, &mut reads);
    for below in reads.iter().filter(|below| below.version == Version::Entry) {
        let present = Read {
            version: Version::AtPoint,
            ..below.clone()
        };
        if binder.resolve(state, below)? != binder.resolve(state, &present)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Keeps, for a goal of the call at the instruction `guarded`, the text of
/// each value the callee's requirements read, at `point`, where the call is:
/// the callee's own text with the arguments in the place of its parameters
/// [REL-3]. The caller need not read such a value, and [`spell`] then has no
/// text of its own for it [DIAG-1].
pub(crate) fn name_called_reads(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    guarded: Option<(usize, usize)>,
) -> Result<(), StateFailure> {
    let Some((call, written)) = guarded.and_then(|guarded| guarded_call(walk, state, guarded))
    else {
        return Ok(());
    };
    let Some(of) = call.judged_by() else {
        return Ok(());
    };
    let Some(arguments) =
        range_text::arguments(&written).filter(|written| written.len() == call.arguments.len())
    else {
        return Ok(());
    };
    let binder = Binder::Call {
        call,
        before: point,
        after: Point {
            index: point.index + 1,
            ..point
        },
        results: None,
    };
    let contracts = walk.context.contracts;
    // A value shared by several reads is evaluated once.
    let mut evaluated = Evaluated::new();
    for contract in contracts.requirements(of) {
        for (read, text) in &contract.reads {
            let text = range_text::at_call(text, &contract.names, &arguments).0;
            if text.contains(DESCRIBED_OPEN) {
                continue;
            }
            if let Some(value) = binder.resolve_in(state, read, &mut evaluated)? {
                walk.named.entry((value, point)).or_insert(text);
            }
        }
    }
    Ok(())
}

/// Whether every name `read` is written with is bound where the body is
/// entered: a body's relation reads a parameter as a local, and no other
/// local is.
pub(crate) fn named_at_entry(walk: &Walk<'_>, read: &Read) -> bool {
    let mut reads = Vec::new();
    read_reads(read, &mut reads);
    reads.iter().all(|read| match read.root {
        Root::Local(binding) => walk
            .context
            .function
            .parameters
            .iter()
            .any(|parameter| parameter.binding == binding),
        _ => true,
    })
}

/// The point where the body is entered, once every parameter has its entry
/// content: the state a requirement of the function reads.
pub(crate) fn entry_point(state: &State<'_>) -> Option<Point> {
    let block = *state.order().first()?;
    let index = state
        .form()
        .blocks
        .get(block)?
        .instructions
        .iter()
        .rposition(|instruction| {
            matches!(
                instruction,
                IrInstruction::Analysis(IrAnalysisInstruction::EntryContent { .. })
            )
        })
        .map_or(0, |last| last + 1);
    Some(Point {
        block: IrBlockId::from_index(block)?,
        index,
    })
}

/// `relation` as a requirement of the function writes it, each value by a
/// text that names it where the body is entered; `None` where a value has no
/// such text, so that no requirement can state the relation.
fn required(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    relation: &Relation<ValueId>,
) -> Result<Option<String>, StateFailure> {
    let Some(entry) = entry_point(state) else {
        return Ok(None);
    };
    let text = spell_relation(walk, state, entry, relation)?;
    Ok((!text.contains(DESCRIBED_OPEN)).then_some(text))
}

/// The source text that gave `value`, where it still names it at `point`.
fn current_text(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    value: ValueId,
    depth: usize,
) -> Result<Option<String>, StateFailure> {
    if depth > 16 {
        return Ok(None);
    }
    let origins = walk.origins.get(&value).cloned().unwrap_or_default();
    for origin in origins.into_iter().rev() {
        if let Some(text) = origin_text(walk, state, point, origin, depth)? {
            return Ok(Some(text));
        }
    }
    Ok(None)
}

/// The source text that gave the value of `origin`. A counted loop reads its
/// binder at its own node, whose text is the whole statement, so that read
/// is named by the binder, and what the loop computes from it by nothing.
fn written_by(walk: &Walk<'_>, origin: &Origin) -> Option<String> {
    let text = walk
        .context
        .names
        .nodes
        .get(origin.node.index())?
        .as_ref()?;
    let Some(header) = text.strip_prefix("for ") else {
        return Some(text.clone());
    };
    origin.place?;
    let (binder, _) = header.split_once('(')?.1.trim_start().split_once(" in ")?;
    Some(binder.to_owned())
}

/// The source text of one origin of a value, where it still names the
/// value at `point`.
fn origin_text(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    origin: Origin,
    depth: usize,
) -> Result<Option<String>, StateFailure> {
    let Some(text) = written_by(walk, &origin) else {
        return Ok(None);
    };
    let value = state.class(origin.result)?;
    let current = match origin.place {
        Some(place) => {
            state.place_value(point, place)? == Some(value)
                && place_named(walk, state, point, place, usize::MAX, depth)?
        }
        None => {
            let operands = state
                .form()
                .blocks
                .get(origin.point.block.index())
                .and_then(|block| block.instructions.get(origin.point.index))
                .map(|instruction| match instruction {
                    IrInstruction::Define { operation, .. } => operation.operands(),
                    _ => Vec::new(),
                })
                .unwrap_or_default();
            let mut current = true;
            for operand in operands {
                if !operand_named(walk, state, point, operand, depth + 1)? {
                    current = false;
                    break;
                }
            }
            current
        }
    };
    Ok(current.then_some(text))
}

/// Whether the text that wrote `operand` still names its value at `point`:
/// the text of the operand's own read where it has one, as another read's
/// that gave the same value is not what is written there.
fn operand_named(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    operand: IrValueId,
    depth: usize,
) -> Result<bool, StateFailure> {
    if depth > 16 {
        return Ok(false);
    }
    let value = state.class(operand)?;
    let Some(origins) = walk.origins.get(&value) else {
        return Ok(true);
    };
    match origins.iter().find(|origin| origin.result == operand) {
        Some(own) => Ok(origin_text(walk, state, point, *own, depth)?.is_some()),
        None => Ok(current_text(walk, state, point, value, depth)?.is_some()),
    }
}

/// Whether each subscript and range endpoint written in the first `keep`
/// steps of `place` still names its value at `point`.
pub(crate) fn place_named(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    place: IrPlaceId,
    keep: usize,
    depth: usize,
) -> Result<bool, StateFailure> {
    let steps = state
        .form()
        .analysis
        .places
        .get(place.index())
        .map_or(&[][..], |place| &place.steps);
    let mut offsets = Vec::new();
    for step in steps.iter().take(keep) {
        match step {
            IrStep::Index { offset, .. } | IrStep::Page(offset) => offsets.push(*offset),
            IrStep::Range { start, end } => offsets.extend([*start, *end]),
            _ => {}
        }
    }
    for offset in offsets {
        if !operand_named(walk, state, point, offset, depth + 1)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Words for a value with no source spelling at the point.
fn description(walk: &Walk<'_>, state: &State<'_>, value: ValueId) -> String {
    if let Some(origin) = walk.origins.get(&value).and_then(|origins| origins.first())
        && let Some(text) = written_by(walk, origin)
    {
        return format!("the value {text} held before a later write");
    }
    match state.node(value) {
        Node::Constant(constant) => format!("the integer {constant}"),
        Node::Identity { one, .. } => format!("the integer {}", u8::from(*one)),
        Node::ConstGeneric(_) => "a const generic of the function".to_owned(),
        Node::DerivedConst(_) => "a const expression over the function's const generics".to_owned(),
        Node::NamedConst(_) => "a named constant".to_owned(),
        Node::Entry { root, path } => match parameter_of(walk, state, *root) {
            Some((_, parameter)) if path.is_empty() => {
                format!("what {} held at entry", parameter.name)
            }
            Some((_, parameter)) => format!("a part of what {} held at entry", parameter.name),
            None => "a value a parameter held at entry".to_owned(),
        },
        Node::Opaque(_) => match call_result_callee(state, value)
            .and_then(|callee| walk.context.names.functions.get(&callee))
        {
            Some(callee) => format!("the result of a call to {callee}"),
            None => "a value the program computes".to_owned(),
        },
        Node::Leaf { .. } | Node::Fresh { .. } => {
            "a value a call or a write left in storage".to_owned()
        }
        Node::Header { .. } => "the value a loop iteration starts with".to_owned(),
        Node::Target { .. } => "a part of the place a loop-carried reference names".to_owned(),
        Node::Select { .. } => "the value the branch taken gives".to_owned(),
        Node::Cond { conditions, .. }
            if conditions.iter().any(|condition| {
                matches!(condition, Condition::Taken { .. })
                    || condition
                        .operands()
                        .into_iter()
                        .any(|operand| matches!(state.node(operand), Node::Target { .. }))
            }) =>
        {
            "the value at the place a reference names".to_owned()
        }
        Node::ReadBack { .. } | Node::OverCeiling(_) => {
            "the value at the place a reference names".to_owned()
        }
        Node::Cond { .. } => "the value a storage row hands over".to_owned(),
        Node::Sum { .. } => "the slot an element is at".to_owned(),
        Node::Product(_) => {
            "a product by a constant expression over the function's const generics".to_owned()
        }
        Node::Operation { .. } => "the result of an operation the program applies".to_owned(),
        Node::Construct { .. } => "a value the program builds".to_owned(),
        Node::Sub { .. } => "a part of a value the program computes".to_owned(),
        Node::Unspecified | Node::UnspecifiedEnd { .. } => {
            "a subscript of unknown value".to_owned()
        }
        Node::Iteration(_) => "an iteration's binder".to_owned(),
        Node::InIteration { .. } => "a value one iteration computes".to_owned(),
        Node::Binder(_) => "a range clause's bound variable".to_owned(),
        #[cfg(test)]
        Node::WaitParameter(index) => format!("wait parameter {index}"),
    }
}

/// Where a relation's text stands: where the source writes a relation
/// [REL-1], or as the condition of an `if`, an expression, which tests a
/// `Bool` by its value and no other enum's variant.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Wording {
    Relation,
    Condition,
}

/// What an equality or a disequality that reads a variant's number says.
enum VariantTest {
    /// The value whose variant's number is `tag` holds the variant `number`,
    /// or does not.
    Holds {
        tag: ValueId,
        number: u32,
        holds: bool,
    },
    /// The values the two numbers belong to hold one variant, or do not.
    Same {
        left: ValueId,
        right: ValueId,
        same: bool,
    },
}

/// The variant test `atom` is, its constants taken together: a variant's
/// number is compared with a constant or with another variant's number, and
/// is written in no other relation.
fn variant_test(state: &State<'_>, atom: &CompareAtom<ValueId>) -> Option<VariantTest> {
    let holds = match atom.op() {
        CompareOp::Eq => true,
        CompareOp::Ne => false,
        CompareOp::Le => return None,
    };
    let mut constant = atom.constant().small()?;
    let mut tags = Vec::new();
    for (value, coefficient) in atom.terms() {
        let coefficient = coefficient.small()?;
        if state.is_tag(*value) {
            tags.push((*value, coefficient));
        } else {
            constant =
                constant.checked_add(coefficient.checked_mul(state.known_integer(*value)?)?)?;
        }
    }
    match tags.as_slice() {
        [(tag, coefficient @ (1 | -1))] => Some(VariantTest::Holds {
            tag: *tag,
            number: u32::try_from(-constant * coefficient).ok()?,
            holds,
        }),
        [(left, 1), (right, -1)] | [(right, -1), (left, 1)] if constant == 0 => {
            Some(VariantTest::Same {
                left: *left,
                right: *right,
                same: holds,
            })
        }
        _ => None,
    }
}

/// The value whose variant's number is `tag` and its spelling at `point`: of
/// the values the body or the relation reads, one with a source text where
/// one has it.
fn holder(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    tag: ValueId,
) -> Result<(Option<ValueId>, String), StateFailure> {
    let mut read = walk
        .origins
        .keys()
        .copied()
        .chain(walk.named.keys().map(|(value, _)| *value))
        .collect::<Vec<_>>();
    read.sort_unstable();
    read.dedup();
    let mut found = None;
    for value in read {
        let Some(ty) = state.type_of(value) else {
            continue;
        };
        if state.variant(ty, 0).is_none() || state.tag(value)? != tag {
            continue;
        }
        let text = spell(walk, state, point, value)?;
        if !text.contains(DESCRIBED_OPEN) {
            return Ok((Some(value), text));
        }
        found.get_or_insert((Some(value), text));
    }
    Ok(found.unwrap_or_else(|| (None, described(&description(walk, state, tag)))))
}

/// A clause names the variant [REL-1]. A condition can test only a
/// `Bool`, as `x` or `bnot(x)`.
fn spell_test(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    test: &VariantTest,
    wording: Wording,
) -> Result<Option<String>, StateFailure> {
    let (tag, number, holds) = match *test {
        VariantTest::Same { left, right, same } => {
            let (value, left) = holder(walk, state, point, left)?;
            let (_, right) = holder(walk, state, point, right)?;
            let truth = value.and_then(|value| state.type_of(value)) == Some(CheckedType::Bool);
            let op = if same { "==" } else { "!=" };
            return Ok(
                (truth || wording == Wording::Relation).then(|| format!("{left} {op} {right}"))
            );
        }
        VariantTest::Holds { tag, number, holds } => (tag, number, holds),
    };
    let (value, text) = holder(walk, state, point, tag)?;
    let ty = value.and_then(|value| state.type_of(value));
    if ty == Some(CheckedType::Bool) {
        let truth = holds == (number == truth_tag(true));
        return Ok(Some(match (wording, truth) {
            (Wording::Condition, true) => text,
            (Wording::Condition, false) => format!("bnot({text})"),
            (Wording::Relation, true) => format!("{text} is True"),
            (Wording::Relation, false) => format!("{text} is False"),
        }));
    }
    if wording == Wording::Condition {
        return Ok(None);
    }
    let variant = ty.and_then(|ty| state.variant(ty, number)).map_or_else(
        || described(&format!("the variant numbered {number}")),
        |(name, _)| name,
    );
    Ok(Some(format!(
        "{text} {} {variant}",
        if holds { "is" } else { "is not" }
    )))
}

/// A relation over values, as its source would spell it [REL-1].
pub(crate) fn spell_relation(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    relation: &Relation<ValueId>,
) -> Result<String, StateFailure> {
    Ok(written(walk, state, point, relation, Wording::Relation)?
        .unwrap_or_else(|| described("a relation no text states")))
}

/// A fact of the state at `point` as its source would spell it [DIAG-1]: a
/// relation as written; a selection as the test of the variant or the integer
/// selected; a fact that holds under a condition with the condition beside it;
/// and a fact for every integer or a range clause in words, since no relation
/// over values states it.
pub(crate) fn spell_fact(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    fact: &Fact,
) -> Result<String, StateFailure> {
    Ok(match fact {
        Fact::Relation(relation) | Fact::Bound { relation } | Fact::Measured { relation } => {
            spell_relation(walk, state, point, relation)?
        }
        Fact::Selection { value, selected } => {
            let text = spell(walk, state, point, *value)?;
            let ty = state.type_of(*value);
            let integer =
                |constant: i128| literal(integer_type_of(state, [*value]), &Num::from(constant));
            match selected {
                Selected::Tag(tag) if ty == Some(CheckedType::Bool) => {
                    if *tag == truth_tag(true) {
                        text
                    } else {
                        format!("bnot({text})")
                    }
                }
                Selected::Tag(tag) => {
                    match ty.and_then(|ty| state.variant(ty, *tag)) {
                        // Whether it has no payload, so that `==` tests it.
                        Some((variant, true)) => format!("{text} == {variant}()"),
                        Some((variant, false)) => {
                            format!("{text} is {}", described(&format!("a {variant} value")))
                        }
                        None => format!(
                            "{text} is {}",
                            described("the variant an earlier match selected")
                        ),
                    }
                }
                Selected::Integer(constant) => format!("{text} == {}", integer(*constant)),
                Selected::Other(excluded) => excluded
                    .iter()
                    .map(|constant| format!("{text} != {}", integer(*constant)))
                    .reduce(|left, right| format!("band({left}, {right})"))
                    .unwrap_or_else(|| described("a match's arm for every other integer")),
            }
        }
        Fact::Guarded { fact, .. } => format!(
            "{} {}",
            spell_fact(walk, state, point, fact)?,
            described("on the paths through an earlier join that keep it")
        ),
        Fact::When { guard, fact } => format!(
            "{} {} {}",
            spell_fact(walk, state, point, fact)?,
            described("when"),
            spell_fact(walk, state, point, guard)?
        ),
        Fact::Family { .. } => {
            described("a fact a row's result states for each integer from zero up")
        }
        Fact::Clause { .. } => described("a range clause of a contract or an invariant"),
        Fact::Instance(_) => described("an instance of a range clause a certificate step names"),
    })
}

/// `relation` as `wording` writes it; `None` for a condition no `if` tests.
fn written(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    relation: &Relation<ValueId>,
    wording: Wording,
) -> Result<Option<String>, StateFailure> {
    Ok(Some(match relation {
        Relation::True => described("a relation that always holds"),
        Relation::False => described("a relation that never holds"),
        Relation::Not(inner) => {
            let Some(inner) = written(walk, state, point, inner, wording)? else {
                return Ok(None);
            };
            format!("bnot({inner})")
        }
        Relation::And(parts) | Relation::Or(parts) => {
            let row = if matches!(relation, Relation::And(_)) {
                "band"
            } else {
                "bor"
            };
            let mut spelled = Vec::with_capacity(parts.len());
            for part in parts {
                let Some(part) = written(walk, state, point, part, wording)? else {
                    return Ok(None);
                };
                spelled.push(part);
            }
            spelled
                .into_iter()
                .reduce(|left, right| format!("{row}({left}, {right})"))
                .unwrap_or_default()
        }
        Relation::Xor(sides) => {
            let (Some(left), Some(right)) = (
                written(walk, state, point, &sides[0], wording)?,
                written(walk, state, point, &sides[1], wording)?,
            ) else {
                return Ok(None);
            };
            format!("bxor({left}, {right})")
        }
        Relation::Atom(Atom::Compare(atom)) => {
            if let Some(test) = variant_test(state, atom) {
                return spell_test(walk, state, point, &test, wording);
            }
            let mut left = Vec::new();
            let mut right = Vec::new();
            for (value, coefficient) in atom.terms() {
                let side = if coefficient.is_positive() {
                    &mut left
                } else {
                    &mut right
                };
                side.push((*value, coefficient.abs()));
            }
            let constant = atom.constant();
            let (op, constant) = match atom.op() {
                CompareOp::Le if *constant == Num::ONE => ("<", &Num::ZERO),
                CompareOp::Le => ("<=", constant),
                CompareOp::Eq => ("==", constant),
                CompareOp::Ne => ("!=", constant),
            };
            let ty = integer_type_of(state, atom.terms().iter().map(|(value, _)| *value));
            let (left_constant, right_constant) = if constant.is_negative() {
                (Num::ZERO, constant.neg())
            } else {
                (constant.clone(), Num::ZERO)
            };
            let left = spell_side(walk, state, point, &left, &left_constant, ty)?;
            let right = spell_side(walk, state, point, &right, &right_constant, ty)?;
            format!("{left} {op} {right}")
        }
        Relation::Atom(Atom::Domain(atom)) => spell_domain(walk, state, point, atom)?,
        Relation::Atom(Atom::Whole(atom)) => spell_whole(walk, state, point, atom)?,
    }))
}

/// One side of a comparison of values of `ty`: its terms, then its
/// constant, zero if empty.
fn spell_side(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    terms: &[(ValueId, Num)],
    constant: &Num,
    ty: Option<IntegerType>,
) -> Result<String, StateFailure> {
    let mut parts = Vec::new();
    for (value, coefficient) in terms {
        let spelled = spell(walk, state, point, *value)?;
        parts.push(if *coefficient == Num::ONE {
            spelled
        } else {
            format!("{} * {}", side_literal(ty, coefficient), grouped(spelled))
        });
    }
    if !constant.is_zero() || parts.is_empty() {
        parts.push(side_literal(ty, constant));
    }
    Ok(parts.join(" + "))
}

/// A constant of a comparison's side as a literal of `ty`, or of a 64-bit
/// type where `ty` does not hold it: a comparison is of integers, whatever
/// their types [REL-2].
fn side_literal(ty: Option<IntegerType>, value: &Num) -> String {
    let holds = |ty: &IntegerType| {
        let (least, greatest) = integer_range(*ty);
        value
            .small()
            .is_some_and(|value| (least..=greatest).contains(&value))
    };
    let wide = [IntegerType::U64, IntegerType::I64];
    literal(
        ty.filter(holds).or_else(|| wide.into_iter().find(holds)),
        value,
    )
}

/// `text`, a value's spelling, as one factor of a larger expression: in
/// parentheses where an operator is written outside every bracket of it
/// [REL-2], as is, where it is one read, literal, call or description.
pub(super) fn grouped(text: String) -> String {
    let mut closers = Vec::new();
    let mut composite = false;
    for (at, symbol) in symbols(&text) {
        // What a character literal quotes is no source.
        let mut characters = symbol.chars();
        let (Some(character), None) = (characters.next(), characters.next()) else {
            continue;
        };
        match character {
            '(' => closers.push(')'),
            '[' => closers.push(']'),
            '{' => closers.push('}'),
            DESCRIBED_OPEN => closers.push(DESCRIBED_CLOSE),
            // A turbofish's `::<` opens its type arguments.
            '<' if text[..at].ends_with("::") => closers.push('>'),
            ' ' if closers.is_empty() => composite = true,
            _ if closers.last() == Some(&character) => {
                closers.pop();
            }
            _ => {}
        }
    }
    if composite { format!("({text})") } else { text }
}

/// The source spelling of a conversion's source or destination type
/// [TYPE-12], a type parameter's its name.
fn type_spelling(walk: &Walk<'_>, ty: &CheckedType) -> String {
    let parameter = || described("a numeric type parameter");
    match ty {
        CheckedType::Integer(ty) => ty.name().to_owned(),
        CheckedType::Float(FloatType::F32) => "f32".to_owned(),
        CheckedType::Float(FloatType::F64) => "f64".to_owned(),
        CheckedType::GenericInt(declaration) | CheckedType::GenericFloat(declaration) => walk
            .context
            .names
            .generics
            .get(declaration)
            .cloned()
            .unwrap_or_else(parameter),
        _ => parameter(),
    }
}

/// An affine operand of a domain atom, its constant a literal of the type
/// of its terms, or of `row_type` where it has none.
fn spell_linear(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    linear: &Linear<ValueId>,
    row_type: Option<IntegerType>,
) -> Result<String, StateFailure> {
    let ty = integer_type_of(state, linear.terms.iter().map(|(value, _)| *value)).or(row_type);
    let mut text = String::new();
    for (value, coefficient) in &linear.terms {
        let spelled = spell(walk, state, point, *value)?;
        let negative = coefficient.is_negative();
        let term = match (coefficient.is_one_or_minus_one(), negative) {
            (true, false) => spelled,
            (true, true) => grouped(spelled),
            _ => format!("{} * {}", literal(ty, &coefficient.abs()), grouped(spelled)),
        };
        text = match (text.is_empty(), negative) {
            (true, false) => term,
            (true, true) => format!("{} - {term}", literal(ty, &Num::ZERO)),
            (false, false) => format!("{text} + {term}"),
            (false, true) => format!("{text} - {term}"),
        };
    }
    let constant = &linear.constant;
    Ok(if text.is_empty() {
        literal(ty, constant)
    } else if constant.is_zero() {
        text
    } else if constant.is_positive() {
        format!("{text} + {}", literal(ty, constant))
    } else {
        format!("{text} - {}", literal(ty, &constant.neg()))
    })
}

/// The equality of two values compared whole, or that they differ.
fn spell_whole(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    atom: &WholeAtom<ValueId>,
) -> Result<String, StateFailure> {
    let [left, right] = atom.operands();
    let (left, right) = (
        spell_linear(walk, state, point, left, None)?,
        spell_linear(walk, state, point, right, None)?,
    );
    Ok(format!(
        "{left} {} {right}",
        if atom.equal() { "==" } else { "!=" }
    ))
}

/// A domain atom: a binary row written between its operands, any other
/// applied to them.
fn spell_domain(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    atom: &DomainAtom<ValueId>,
) -> Result<String, StateFailure> {
    let row_type = match atom.row.types.first() {
        Some(CheckedType::Integer(ty)) => Some(*ty),
        _ => None,
    };
    let mut operands = Vec::with_capacity(atom.operands.len());
    for operand in &atom.operands {
        operands.push(spell_linear(walk, state, point, operand, row_type)?);
    }
    let family = atom.row.family;
    let infix = family.starts_with(['+', '-', '*', '/', '%']);
    let spelled = match (operands.as_slice(), atom.row.types.as_slice()) {
        ([left, right], _) if infix => format!(
            "{} {family} {}",
            grouped(left.clone()),
            grouped(right.clone())
        ),
        // A conversion row names its source and destination [OP-17].
        (_, [source, destination]) if family.starts_with("cvt") => format!(
            "{family}::<{}, {}>({})",
            type_spelling(walk, source),
            type_spelling(walk, destination),
            operands.join(", ")
        ),
        _ => format!("{family}({})", operands.join(", ")),
    };
    Ok(if atom.positive {
        spelled
    } else {
        format!("bnot({spelled})")
    })
}
