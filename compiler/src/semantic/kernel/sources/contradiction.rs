//! [CALL-6] Whether the postconditions of one route of a declaration's
//! contract and its requirements are contradictory [DER-1] while the
//! requirements alone are not.
//!
//! The question is asked over the analysis phase of a body that calls the
//! declaration on its own parameters
//! ([`crate::semantic::analysis_form::self_call`]): the requirements hold
//! where that body is entered, and the call's delivery gives the
//! postconditions as it gives them to every caller, those a type's invariant
//! adds to the contract included [REL-3]. Nothing the call owes is posed.
//!
//! A route is a variant of one result, judged with the fact that the result
//! holds it and with every unrouted postcondition; a contract with no routed
//! postcondition has the one set of all of them.
//!
//! A clause that does not form is no fact, and the facts left are fewer. A
//! contradiction among them stands without a missing postcondition, and
//! without a missing requirement where the formed requirements alone are not
//! contradictory; what the missing one would decide then is only whether the
//! requirements alone are, so [`Contradicted::missing`] names it.

use super::super::derive::{self, Shortcuts};
use super::super::invariant::boundary::{self, Owed};
use super::super::invariant::identity::Position;
use super::super::relation::{Formed as FormedRelation, Step};
use super::super::state::facts::{ClauseName, Fact, Selected};
use super::super::state::{Point, State, StateFailure, Types};
use super::contracts::{self, Binder, Contract, Results};
use super::derivation::One;
use super::{Context, Names, Vacuity, Walk};
use crate::NodePath;
use crate::ir::{IrAnalysisInstruction, IrFunction, IrInstruction};
use crate::semantic::analysis_form::AnalysisInputs;
use crate::semantic::model::{CheckedFunction, NominalId};

/// A variant of the result at an ordinal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Route {
    pub(crate) ordinal: u32,
    pub(crate) tag: u32,
}

/// The invariant a type declares, as a clause of a contract.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct DeclaredInvariant {
    pub(crate) nominal: NominalId,
    pub(crate) node: NodePath,
    pub(crate) spelling: String,
}

/// A requirement with no fact.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Missing {
    /// The one written at this node.
    Written(NodePath),
    /// One a parameter's type gives.
    OfType,
}

/// A route whose postconditions and the formed requirements are
/// contradictory while the latter alone are not.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Contradicted {
    /// `None` where no postcondition is routed.
    pub(crate) route: Option<Route>,
    /// The written postconditions of the route, in source order.
    pub(crate) clauses: Vec<NodePath>,
    /// Those the types give the route.
    pub(crate) invariants: Vec<DeclaredInvariant>,
    /// The first requirement that is not among the facts.
    pub(crate) missing: Option<Missing>,
}

/// What keeps a contract from being judged: a contradiction it takes part in
/// is not found.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Unjudged {
    /// The clause at this node has no fact.
    Clause(NodePath),
    /// The derivation does not express every fact.
    State,
}

/// The judgment of one contract.
#[derive(Clone, Debug)]
pub(crate) struct Judged {
    pub(crate) contradicted: Option<Contradicted>,
    /// What the judgment is without, where it found no contradiction that
    /// stands without it.
    pub(crate) unjudged: Option<Unjudged>,
    /// How many times it asked whether a state is contradictory.
    #[cfg(test)]
    pub(crate) asked: usize,
}

/// Judges the contract of `function`, whose body is one call of itself on
/// its own parameters and whose analysis phase is `form`: its first
/// contradictory route in source order, where the requirements alone are not
/// contradictory.
pub(crate) fn judge(
    function: &CheckedFunction,
    form: &IrFunction,
    inputs: &AnalysisInputs<'_>,
) -> Result<Judged, StateFailure> {
    let written = inputs.contracts.postconditions(function.id);
    let names = Names {
        supplied: std::iter::once(function.id)
            .filter(|function| (inputs.names.supplied)(*function))
            .collect(),
        ..Names::default()
    };
    let types = Types {
        nominals: inputs.nominals,
        elements: inputs.elements,
        derived_consts: inputs.derived_consts,
        constants: inputs.constants,
    };
    let mut state = State::new(form, function.id, inputs.callees, types)?;
    let context = Context {
        function,
        contracts: inputs.contracts,
        names: &names,
        taken: None,
        vacuity: Vacuity::Unasked,
        alone: None,
    };
    let mut walk = Walk::new(&mut state, &context)?;
    let mut derivation = One::new(Shortcuts::On);
    let block = form
        .blocks
        .first()
        .ok_or_else(|| StateFailure("a call has no block".to_owned()))?;
    state.enter(0)?;
    let entered = super::payloads::entry_point(&state).map_or(0, |entry| entry.index);
    let entry = Point::at(0, entered.max(boundary::entry_index(block)))?;
    let missing = requirements(&mut walk, &mut state, entry)?;
    let mut called = None;
    for (index, instruction) in block.instructions.iter().enumerate() {
        match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Proof(_)) => {}
            IrInstruction::Analysis(IrAnalysisInstruction::Call { result, call }) => {
                called = Some((Point::at(0, index)?, *result, call));
                break;
            }
            IrInstruction::Analysis(instruction) => {
                walk.instruction(
                    &mut state,
                    &mut derivation,
                    Point::at(0, index)?,
                    instruction,
                )?;
            }
            _ => {}
        }
    }
    let (before, result, call) =
        called.ok_or_else(|| StateFailure("a call has no call instruction".to_owned()))?;
    contracts::deliver(
        &mut walk,
        &mut state,
        &mut derivation,
        (before, before),
        result,
        call,
    )?;
    let after = Point {
        index: before.index + 1,
        ..before
    };
    let value = state.class(result)?;
    let mut judged = Judged {
        contradicted: None,
        unjudged: match &missing {
            Some(Missing::Written(clause)) => Some(Unjudged::Clause(clause.clone())),
            _ => walk
                .sources
                .unformed
                .first()
                .map(|gap| gap.at.clone().map_or(Unjudged::State, Unjudged::Clause)),
        },
        #[cfg(test)]
        asked: 0,
    };
    for route in routes(written) {
        let mut holds = Vec::new();
        if let Some(route) = route {
            let results = Results {
                value,
                list: written.first().is_some_and(|contract| contract.result_list),
            };
            let Some(value) = results.result(&mut state, route.ordinal)? else {
                continue;
            };
            holds.push(Fact::Selection {
                value,
                selected: Selected::Tag(route.tag),
            });
        }
        #[cfg(test)]
        {
            judged.asked += 1;
        }
        match derive::expressed_contradiction(&mut state, after, &holds)? {
            Some(true) => {}
            Some(false) => continue,
            None => {
                judged.unjudged.get_or_insert(Unjudged::State);
                continue;
            }
        }
        #[cfg(test)]
        {
            judged.asked += 1;
        }
        if !derive::contradictory_with(&mut state, before, &[])? {
            judged.contradicted = Some(Contradicted {
                route,
                clauses: written
                    .iter()
                    .filter(|contract| route_of(contract).is_none_or(|of| Some(of) == route))
                    .map(|contract| contract.node.clone())
                    .collect(),
                invariants: boundary::given_after(&walk, &state, call, result)?
                    .iter()
                    .filter(|owed| !of_another_variant(owed, route))
                    .map(|owed| DeclaredInvariant {
                        nominal: owed.carried.declaring,
                        node: owed.carried.invariant.node.clone(),
                        spelling: owed.carried.invariant.spelling.clone(),
                    })
                    .collect(),
                missing,
            });
        }
        break;
    }
    Ok(judged)
}

/// Adds every requirement of the function at `entry` [REL-3], and gives the
/// first with no fact, a written one before a type's.
fn requirements(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    entry: Point,
) -> Result<Option<Missing>, StateFailure> {
    let function = walk.context.function;
    let contracts = walk.context.contracts;
    let mut missing = function
        .requirements
        .iter()
        .filter(|requirement| requirement.subject.is_none())
        .map(|requirement| &requirement.clause)
        .filter(|clause| contracts.requirement(function.id, clause).is_none())
        .collect::<Vec<_>>();
    let binder = Binder::Body {
        at: entry,
        results: None,
    };
    for contract in contracts.requirements(function.id) {
        let fact = match &contract.formed {
            Err(_) => None,
            Ok(FormedRelation::Plain(relation)) => {
                binder.instance(state, relation)?.ok().map(Fact::Relation)
            }
            Ok(FormedRelation::Forall(clause)) => Some(Fact::Clause {
                name: ClauseName::Lexical(contract.node.clone()),
                clause: clause.clone(),
                at: entry,
                roots: Vec::new(),
            }),
        };
        match fact {
            Some(fact) => state.add(entry, fact),
            None => missing.push(&contract.node),
        }
    }
    let unformed = walk.sources.unformed.len();
    boundary::entry(walk, state, entry)?;
    let first = missing
        .into_iter()
        .min_by(|left, right| left.components().cmp(right.components()));
    Ok(first
        .map(|node| Missing::Written(node.clone()))
        .or_else(|| (walk.sources.unformed.len() > unformed).then_some(Missing::OfType)))
}

fn route_of(contract: &Contract) -> Option<Route> {
    contract.route.map(|tag| Route {
        ordinal: contract.ordinal,
        tag,
    })
}

/// The routes `written` names, each once in source order, or the one set of
/// a contract that routes nothing.
fn routes(written: &[Contract]) -> Vec<Option<Route>> {
    let mut routes = Vec::new();
    for route in written.iter().filter_map(route_of) {
        if !routes.contains(&Some(route)) {
            routes.push(Some(route));
        }
    }
    if routes.is_empty() {
        routes.push(None);
    }
    routes
}

/// Whether a result carries the invariant only in a variant that `route`
/// excludes.
fn of_another_variant(owed: &Owed, route: Option<Route>) -> bool {
    route.is_some_and(|route| {
        owed.identity.position == Position::Result(route.ordinal)
            && matches!(owed.identity.path.first(), Some(Step::Payload { variant, .. }) if *variant != route.tag)
    })
}
