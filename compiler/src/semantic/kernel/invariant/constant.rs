//! [REL-3, INV-2] the invariants a constant's declaration owes: each
//! construction its value writes forms a value of the constructed struct,
//! which owes the invariants the struct declares, as a construction in a body
//! does ([`super::boundary::construction`]). The value formed is the part of
//! the constant the construction writes, and nothing but what the declaration
//! gives of it is known [CONST-2, STATE-2]: the goals are judged at the entry
//! of a body with no fact.

use super::super::derive::{Outcome, Shortcuts};
use super::super::relation::{DomainSide, Formed, Linear, Read, Root, Shared, Step, Version};
use super::super::sources::contracts::{Binder, Contract, ContractTable, Results, clause_roots};
use super::super::sources::derivation::{Derivation, One};
use super::super::sources::range_text;
use super::super::sources::{Claim, Goal};
use super::super::state::{Point, State, StateFailure, Types};
use super::{Carried, Subject, lift};
use crate::DeclarationId;
use crate::ir::IrFunction;
use crate::semantic::calls::EntailmentCallee;
use crate::semantic::model::{FunctionId, NominalId};

/// One step from a constant's value to a part its declaration writes.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Part {
    Field(u32),
    Payload { variant: u32, field: u32 },
    Element(u64),
}

impl Part {
    fn step(self) -> Step {
        match self {
            Self::Field(field) => Step::Field(field),
            Self::Payload { variant, field } => Step::Payload { variant, field },
            Self::Element(index) => Step::Index(Shared::new(Linear::constant(i128::from(index)))),
        }
    }
}

/// A construction of a struct's value that a constant's declaration writes.
#[derive(Clone, Debug)]
pub(crate) struct Constructed {
    /// The steps from the constant's value to the one constructed.
    pub(crate) path: Vec<Part>,
    pub(crate) nominal: NominalId,
}

/// What was found of an invariant a construction owes and does not hold.
#[derive(Clone, Debug)]
pub(crate) enum Found {
    /// It is not derived, with the outcome.
    Not(Outcome),
    /// It has no goal the derivation expresses.
    Unformed,
}

/// The first invariant not derived of a constant's constructions.
#[derive(Clone, Debug)]
pub(crate) struct Owing {
    /// The construction's place among those judged.
    pub(crate) constructed: usize,
    pub(crate) invariant: Contract,
    pub(crate) found: Found,
}

/// Judges each invariant each of `constructed`, which the constant
/// `declaration` writes, owes: in the order given, then in declaration order.
/// `form` is of a body that states nothing
/// ([`crate::semantic::analysis_form::self_call::empty_form`]).
pub(crate) fn judge(
    (form, function, callees): (&IrFunction, FunctionId, &[EntailmentCallee]),
    contracts: &ContractTable,
    types: Types<'_>,
    declaration: DeclarationId,
    constructed: &[Constructed],
) -> Result<Option<Owing>, StateFailure> {
    let mut state = State::new(form, function, callees, types)?;
    let mut derivation = One::new(Shortcuts::On);
    state.enter(0)?;
    let at = Point::at(0, 0)?;
    for (position, constructed) in constructed.iter().enumerate() {
        let written = Read {
            root: Root::Const(declaration),
            steps: constructed.path.iter().map(|part| part.step()).collect(),
            version: Version::AtPoint,
            domain: DomainSide::HoldsWhereDefined,
        };
        for (ordinal, invariant) in (0..).zip(contracts.invariants(constructed.nominal)) {
            if invariant.inactive {
                continue;
            }
            let found = match goal(
                &mut state,
                at,
                &written,
                constructed.nominal,
                ordinal,
                invariant,
            )? {
                Some(goal) => derivation
                    .judge(&mut state, at, &goal)?
                    .map(|judged| judged.outcome),
                None => None,
            };
            let found = match found {
                Some(Outcome::Proved) => continue,
                Some(outcome) => Found::Not(outcome),
                None => Found::Unformed,
            };
            return Ok(Some(Owing {
                constructed: position,
                invariant: invariant.clone(),
                found,
            }));
        }
    }
    Ok(None)
}

/// The goal of `invariant`, which `nominal` declares at `ordinal`, over the
/// value `written` reads; `None` where it does not form.
fn goal(
    state: &mut State<'_>,
    at: Point,
    written: &Read,
    nominal: NominalId,
    ordinal: u32,
    invariant: &Contract,
) -> Result<Option<Goal>, StateFailure> {
    let Some(value) = (Binder::Body { at, results: None }).resolve(state, written)? else {
        return Ok(None);
    };
    let binder = Binder::Body {
        at,
        results: Some(Results { value, list: false }),
    };
    let subject = Subject {
        root: Root::Result(0),
        version: Version::Exit,
        referent: false,
    };
    let owed = Carried {
        path: Vec::new(),
        declaring: nominal,
        ordinal,
        invariant: invariant.clone(),
    };
    let claim = match lift(&owed, &subject) {
        Err(_) => None,
        Ok(Formed::Plain(relation)) => binder.instance(state, &relation)?.ok().map(Claim::Relation),
        Ok(Formed::Forall(clause)) => clause_roots(state, &binder, &clause)?
            .ok()
            .map(|roots| Claim::Clause { clause, at, roots }),
    };
    Ok(claim.map(|claim| Goal {
        claim,
        assuming: Vec::new(),
    }))
}

/// `invariant`, which the struct that `construct` writes a value of declares,
/// over that value: each field it reads as the operand written for it, or the
/// invariant as declared where it reads the value whole.
pub(crate) fn instance(invariant: &Contract, construct: &str) -> String {
    range_text::arguments(construct)
        .and_then(|operands| super::naming::own(invariant, &operands))
        .unwrap_or_else(|| invariant.spelling.clone())
}
