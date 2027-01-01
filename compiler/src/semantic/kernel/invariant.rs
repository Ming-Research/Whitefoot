//! C7, the invariants [REL-3, INV-2, STATE-5]: the invariants a type
//! carries, each lifted to the path of steps that reaches the part whose
//! type declares it, and the walk's three invariant sources: a type's
//! invariants at a function's boundary and at a formation ([`boundary`]),
//! a loop header's batches ([`header`]) and a local invariant ([`local`]).
//! A constant's declaration owes them outside any walk ([`constant`]).
//!
//! A type invariant is formed once, over its binder `Root::Parameter(0)`
//! [REL-3]. Each use re-roots it at the value its site gives, through the
//! path of its part, and judges or adds it as the walk judges or adds a
//! contract's relation.

pub(crate) mod boundary;
pub(crate) mod constant;
pub(crate) mod header;
pub(crate) mod identity;
pub(crate) mod limit;
pub(crate) mod local;
mod naming;
pub(crate) mod positions;

use std::cell::RefCell;
use std::collections::HashMap;

use super::relation::{
    Application, DomainSide, Formed, Linear, RangeClause, Read, Relation, Root, Shared, Step,
    Version,
};
use super::sources::contracts::Contract;
use super::state::Types;
use crate::semantic::model::{CheckedNominalKind, CheckedType, NominalId};
use limit::Owner;

/// The most bound variables an invariant lifted to a path may have, its
/// own and one for each subscript on the path [INV-2].
const BOUND_VARIABLES: usize = 2;

/// The width of a subscript's type, `u64`: a bound variable a path's
/// subscript adds ranges over its values [INV-2].
const SUBSCRIPT_END: i128 = 1 << 64;

/// One invariant a type carries [INV-2].
#[derive(Clone, Debug)]
pub(crate) struct Carried {
    /// The steps from the carrying value to the part whose type declares
    /// the invariant; the offset of the path's `k`-th subscript is the bound
    /// variable `k`.
    pub(crate) path: Vec<Step>,
    /// The type that declares the invariant.
    pub(crate) declaring: NominalId,
    /// The invariant's place among those its type declares, from 0.
    pub(crate) ordinal: u32,
    /// The declared invariant, formed over its binder.
    pub(crate) invariant: Contract,
}

impl Carried {
    /// How many subscripts the path has.
    fn subscripts(&self) -> usize {
        self.path
            .iter()
            .filter(|step| matches!(step, Step::Index(_)))
            .count()
    }

    /// Whether the invariant would still be carried on a path with one
    /// subscript more [INV-2].
    pub(crate) fn admits_subscript(&self) -> bool {
        own_bound_variables(&self.invariant) + self.subscripts() < BOUND_VARIABLES
    }

    /// Whether the path selects a payload, so the invariant holds only
    /// where the value holds each payload's variant.
    fn through_payload(&self) -> bool {
        self.path
            .iter()
            .any(|step| matches!(step, Step::Payload { .. }))
    }
}

/// The value a carried invariant is read of: a root at a version, and the
/// referent of that root where it is a reference.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Subject {
    pub(crate) root: Root,
    pub(crate) version: Version,
    pub(crate) referent: bool,
}

/// An invariant's own bound variables: a range clause's.
fn own_bound_variables(invariant: &Contract) -> usize {
    match &invariant.formed {
        Ok(Formed::Forall(clause)) => clause.binders.len(),
        Ok(Formed::Plain(_)) | Err(_) => 0,
    }
}

/// The read of the bound variable `position`.
fn bound(position: u32) -> Read {
    Read {
        root: Root::Bound(position),
        steps: Vec::new(),
        version: Version::AtPoint,
        domain: DomainSide::HoldsWhereDefined,
    }
}

/// One step to an owned part. A subscript's offset is the bound variable its
/// place on a path gives it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum OwnedStep {
    Field(u32),
    Payload { variant: u32, field: u32 },
    Subscript,
}

/// The steps that select the owned parts one step below `owner` [OWN-15],
/// in declaration order, each with what it selects: a struct's fields, each
/// variant's payload fields, a `Box`'s content, a storage type's elements, a
/// `Segments`' segments and each segment's elements [TYPE-12]. A frozen
/// handle's value, a shared object's state, a map's entries and an opaque
/// type's storage are roots of their own, so they hold no owned part a path
/// follows.
fn owned_parts(owner: Owner, types: Types<'_>) -> Vec<(OwnedStep, Owner)> {
    let ty = match owner {
        Owner::Value(ty) => ty,
        Owner::Run(element) => return vec![(OwnedStep::Subscript, Owner::Value(element))],
    };
    match ty {
        CheckedType::Nominal(nominal) => match types
            .nominals
            .get(nominal.0 as usize)
            .map(|nominal| &nominal.kind)
        {
            Some(CheckedNominalKind::Struct { fields }) => (0..)
                .zip(fields)
                .map(|(position, field)| (OwnedStep::Field(position), Owner::Value(field.ty)))
                .collect(),
            Some(CheckedNominalKind::Enum { variants }) => variants
                .iter()
                .flat_map(|variant| {
                    (0..).zip(&variant.fields).map(|(field, part)| {
                        (
                            OwnedStep::Payload {
                                variant: variant.tag,
                                field,
                            },
                            Owner::Value(part.ty),
                        )
                    })
                })
                .collect(),
            // A read keys a `Box`'s `inner` as its field 0.
            Some(CheckedNominalKind::Box { content, .. }) if !content.is_frozen() => {
                vec![(OwnedStep::Field(0), Owner::Value(content.read()))]
            }
            _ => Vec::new(),
        },
        CheckedType::Array { element, .. }
        | CheckedType::Buffer { element }
        | CheckedType::Window { element, .. } => types
            .element_type(element)
            .map(|element| vec![(OwnedStep::Subscript, Owner::Value(element))])
            .unwrap_or_default(),
        CheckedType::Segments { element } => types
            .element_type(element)
            .map(|element| vec![(OwnedStep::Subscript, Owner::Run(element))])
            .unwrap_or_default(),
        _ => Vec::new(),
    }
}

/// `carried`'s invariant over the part its path reaches below `subject`
/// [INV-2]: each read of the binder read of the subject through the path,
/// and each bound variable of the invariant's after the path's own. A path
/// with a subscript or a payload gives a range clause, one bound variable
/// for each subscript over the subscript type's values, every read of it
/// holding where it is defined, so a payload read's definedness carries its
/// variant [DER-1]; any other path gives the invariant as formed.
pub(crate) fn lift(carried: &Carried, subject: &Subject) -> Result<Formed<Read>, String> {
    let formed = match &carried.invariant.formed {
        Ok(formed) => formed,
        Err(why) => return Err(why.clone()),
    };
    let subscripts = carried.subscripts();
    let lifting = Lifting::of(carried, subject);
    let lifted = formed.map_keys(&mut |read| Linear::term(lifting.read(read)));
    if !lifting.clause {
        return Ok(lifted);
    }
    let path_binders =
        (0..subscripts).map(|_| (Linear::constant(0), Linear::constant(SUBSCRIPT_END)));
    // INV-2 conditions the whole invariant on the carrying path. Reading
    // the binder itself keeps that path even when no term survived.
    let path_reads = vec![part(carried, subject)];
    // What a combination of comparisons depends on is what it writes
    // [REL-4]; a comparison depends on its own reads.
    let written = |relation: &Relation<Read>| match relation {
        Relation::Atom(_) => Vec::new(),
        _ => carried
            .invariant
            .reads
            .iter()
            .filter(|(read, _)| {
                read.steps
                    .iter()
                    .any(|step| matches!(step, Step::Index(_) | Step::Payload { .. }))
            })
            .map(|(read, _)| lifting.read(read))
            .collect(),
    };
    Ok(Formed::Forall(match lifted {
        Formed::Plain(relation) => RangeClause {
            binders: path_binders.collect(),
            endpoints: Vec::new(),
            path_reads,
            guards: Vec::new(),
            conclusion_reads: vec![written(&relation)],
            conclusions: vec![relation],
            written: Default::default(),
            guard_reads: Vec::new(),
        },
        Formed::Forall(mut own) => {
            for endpoint in &mut own.endpoints {
                endpoint.scope += subscripts;
            }
            RangeClause {
                binders: path_binders.chain(own.binders).collect(),
                path_reads,
                ..own
            }
        }
    }))
}

/// `invariant`, a type's, as a requirement of a function whose one parameter is
/// its binder [REL-3].
pub(crate) fn of_parameter(invariant: Contract) -> Contract {
    let subject = Subject {
        root: Root::Parameter(0),
        version: Version::Entry,
        referent: false,
    };
    let lifting = Lifting {
        subject: &subject,
        path: &[],
        shift: 0,
        clause: false,
        offsets: RefCell::default(),
        applications: RefCell::default(),
    };
    let mut contract = invariant;
    contract.formed = contract
        .formed
        .map(|formed| formed.map_keys(&mut |read| Linear::term(lifting.read(read))));
    for (read, _) in &mut contract.reads {
        *read = lifting.read(read);
    }
    for subscript in &mut contract.subscripts {
        subscript.base = lifting.read(&subscript.base);
        subscript.offset = lifting.linear(&subscript.offset);
    }
    for payload in &mut contract.payloads {
        payload.base = lifting.read(&payload.base);
    }
    contract
}

/// The read of the part `carried`'s path reaches below `subject`, holding
/// where the path is defined.
pub(crate) fn part(carried: &Carried, subject: &Subject) -> Read {
    Lifting::of(carried, subject).read(&Read {
        root: Root::Parameter(0),
        steps: Vec::new(),
        version: Version::AtPoint,
        domain: DomainSide::HoldsWhereDefined,
    })
}

/// Each place `carried`'s invariant reads of its binder as written, read of
/// `subject` through its path as [`lift`] reads it.
pub(crate) fn carried_reads(carried: &Carried, subject: &Subject) -> Vec<Read> {
    let lifting = Lifting::of(carried, subject);
    carried
        .invariant
        .reads
        .iter()
        .map(|(read, _)| lifting.read(read))
        .collect()
}

/// How one lift rewrites a read.
struct Lifting<'l> {
    subject: &'l Subject,
    path: &'l [Step],
    /// How many bound variables the path adds before the invariant's own.
    shift: u32,
    /// Whether the lift gives a range clause, whose reads hold where they
    /// are defined.
    clause: bool,
    /// Each shared offset and application rewritten, by the address of the
    /// one it rewrites, so that the rewriting keeps them shared.
    offsets: RefCell<HashMap<usize, Shared<Linear<Read>>>>,
    applications: RefCell<HashMap<usize, Shared<Application>>>,
}

impl<'l> Lifting<'l> {
    fn of(carried: &'l Carried, subject: &'l Subject) -> Self {
        let subscripts = carried.subscripts();
        Self {
            subject,
            path: &carried.path,
            shift: u32::try_from(subscripts).unwrap_or(u32::MAX),
            clause: subscripts > 0 || carried.through_payload(),
            offsets: RefCell::default(),
            applications: RefCell::default(),
        }
    }

    fn read(&self, read: &Read) -> Read {
        let mut steps = Vec::new();
        let binder = read.root == Root::Parameter(0);
        let own: &[Step] = if binder {
            if self.subject.referent {
                steps.push(Step::Referent);
            }
            steps.extend(self.path.iter().cloned());
            // A range invariant's binder is a holder: its `^` names the
            // value the subject gives.
            match read.steps.first() {
                Some(Step::Referent) => &read.steps[1..],
                _ => &read.steps,
            }
        } else {
            &read.steps
        };
        steps.extend(own.iter().map(|step| match step {
            Step::Index(offset) => Step::Index(self.offset(offset)),
            other => other.clone(),
        }));
        let root = match &read.root {
            Root::Parameter(0) => self.subject.root.clone(),
            Root::Bound(position) => Root::Bound(position + self.shift),
            Root::Apply(application) => Root::Apply(self.application(application)),
            other => other.clone(),
        };
        Read {
            root,
            steps,
            version: if binder {
                self.subject.version
            } else {
                read.version
            },
            domain: if self.clause {
                DomainSide::HoldsWhereDefined
            } else {
                read.domain
            },
        }
    }

    /// A subscript's offset rewritten, once however many reads hold it.
    fn offset(&self, offset: &Shared<Linear<Read>>) -> Shared<Linear<Read>> {
        if let Some(rewritten) = self.offsets.borrow().get(&offset.address()) {
            return rewritten.clone();
        }
        let rewritten = Shared::new(self.linear(offset));
        self.offsets
            .borrow_mut()
            .insert(offset.address(), rewritten.clone());
        rewritten
    }

    /// An application rewritten, once however many reads hold it.
    fn application(&self, application: &Shared<Application>) -> Shared<Application> {
        if let Some(rewritten) = self.applications.borrow().get(&application.address()) {
            return rewritten.clone();
        }
        let rewritten = Shared::new(Application {
            row: application.row.clone(),
            operands: application
                .operands
                .iter()
                .map(|operand| self.linear(operand))
                .collect(),
        });
        self.applications
            .borrow_mut()
            .insert(application.address(), rewritten.clone());
        rewritten
    }

    /// An offset or an operand with each read rewritten, its terms sorted
    /// again: the rewriting is one to one, so no two terms merge.
    fn linear(&self, linear: &Linear<Read>) -> Linear<Read> {
        let mut terms = linear
            .terms
            .iter()
            .map(|(read, coefficient)| {
                #[cfg(test)]
                super::tallies::add(super::tallies::Tally::Walk);
                (self.read(read), coefficient.clone())
            })
            .collect::<Vec<_>>();
        terms.sort_by(|left, right| left.0.cmp(&right.0));
        Linear {
            terms,
            constant: linear.constant.clone(),
        }
    }
}
