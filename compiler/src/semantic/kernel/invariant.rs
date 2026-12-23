//! C7, the invariants [INV-1, INV-2, STATE-5]: the invariants a type
//! carries, each lifted to the path of steps that reaches the part whose
//! type declares it, and the walk's three invariant sources: a type's
//! invariants at a function's boundary and at a formation ([`boundary`]),
//! a loop header's batches ([`header`]) and a local invariant ([`local`]).
//!
//! A type invariant is formed once, over its binder `Root::Parameter(0)`
//! [REL-3]. Each use re-roots it at the value its site gives, through the
//! path of its part, and judges or adds it as the walk judges or adds a
//! contract's relation.

pub(crate) mod boundary;
pub(crate) mod header;
pub(crate) mod local;

use super::relation::{Application, DomainSide, Formed, Linear, RangeClause, Read, Root, Step, Version};
use super::sources::contracts::{Contract, ContractTable};
use super::state::Types;
use crate::semantic::model::{CheckedNominalKind, CheckedType, NominalId};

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
    #[cfg_attr(not(test), expect(dead_code, reason = "the invariants' tests find the declaring type's name by it"))]
    pub(crate) declaring: NominalId,
    /// The declared invariant, formed over its binder.
    pub(crate) invariant: Contract,
}

impl Carried {
    /// How many subscripts the path has.
    fn subscripts(&self) -> usize {
        self.path.iter().filter(|step| matches!(step, Step::Index(_))).count()
    }

    /// Whether the path selects a payload, so the invariant holds only
    /// where the value holds each payload's variant.
    fn through_payload(&self) -> bool {
        self.path.iter().any(|step| matches!(step, Step::Payload { .. }))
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

/// One part below a value of the type the walk starts at.
struct Part {
    ty: CheckedType,
    path: Vec<Step>,
    /// The nominal types on the path, this part's included.
    nominals: Vec<NominalId>,
    subscripts: usize,
}

/// The invariants `ty` carries [INV-2]: each invariant the type declares,
/// and each one the type of one of its owned parts declares [OWN-15],
/// lifted to the path that reaches the part. They are ordered by path, a
/// shorter path first and paths of one length in the declaration order of
/// their steps, and within one path in the declaring type's order. A path
/// stops before a part whose type is a nominal type already on it, and an
/// invariant is lifted only where its own bound variables and the path's
/// subscripts number at most two.
pub(crate) fn carried(ty: CheckedType, types: Types<'_>, table: &ContractTable) -> Vec<Carried> {
    let mut carried = Vec::new();
    let start = Part {
        ty,
        path: Vec::new(),
        nominals: nominal_of(ty).into_iter().collect(),
        subscripts: 0,
    };
    // Breadth first: one length of path at a time, each in the order of its
    // parent's and then of its own last step.
    let mut level = vec![start];
    while !level.is_empty() {
        let mut next = Vec::new();
        for part in level {
            if let Some(nominal) = nominal_of(part.ty) {
                for invariant in table.invariants(nominal) {
                    if own_bound_variables(invariant) + part.subscripts <= BOUND_VARIABLES {
                        carried.push(Carried {
                            path: part.path.clone(),
                            declaring: nominal,
                            invariant: invariant.clone(),
                        });
                    }
                }
            }
            for (step, ty) in owned_parts(part.ty, part.subscripts, types) {
                let subscripts = part.subscripts + usize::from(matches!(step, Step::Index(_)));
                let nominal = nominal_of(ty);
                // No invariant has fewer than no bound variables of its own.
                if subscripts > BOUND_VARIABLES || nominal.is_some_and(|nominal| part.nominals.contains(&nominal)) {
                    continue;
                }
                let mut path = part.path.clone();
                path.push(step);
                let mut nominals = part.nominals.clone();
                nominals.extend(nominal);
                next.push(Part {
                    ty,
                    path,
                    nominals,
                    subscripts,
                });
            }
        }
        level = next;
    }
    carried
}

const fn nominal_of(ty: CheckedType) -> Option<NominalId> {
    match ty {
        CheckedType::Nominal(nominal) => Some(nominal),
        _ => None,
    }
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

/// The steps that select the owned parts one step below a value of `ty`
/// [OWN-15], in declaration order, each with the part's type: a struct's
/// fields, each variant's payload fields, a `Box`'s content, and a storage
/// type's elements, each subscript's offset the next bound variable after
/// the `subscripts` the path has. A frozen handle's value, a shared object's
/// state and an opaque type's storage are roots of their own, so they hold
/// no owned part.
fn owned_parts(ty: CheckedType, subscripts: usize, types: Types<'_>) -> Vec<(Step, CheckedType)> {
    let subscript = || {
        Step::Index(Linear::term(bound(u32::try_from(subscripts).unwrap_or(u32::MAX))))
    };
    match ty {
        CheckedType::Nominal(nominal) => match types.nominals.get(nominal.0 as usize).map(|nominal| &nominal.kind) {
            Some(CheckedNominalKind::Struct { fields }) => fields
                .iter()
                .enumerate()
                .filter_map(|(position, field)| Some((Step::Field(u32::try_from(position).ok()?), field.ty)))
                .collect(),
            Some(CheckedNominalKind::Enum { variants }) => variants
                .iter()
                .flat_map(|variant| {
                    variant.fields.iter().enumerate().filter_map(|(position, field)| {
                        Some((
                            Step::Payload {
                                variant: variant.tag,
                                field: u32::try_from(position).ok()?,
                            },
                            field.ty,
                        ))
                    })
                })
                .collect(),
            // A read keys a `Box`'s `inner` as its field 0.
            Some(CheckedNominalKind::Box { content, .. }) if !content.is_frozen() => {
                vec![(Step::Field(0), content.read())]
            }
            _ => Vec::new(),
        },
        CheckedType::Array { element, .. } | CheckedType::Buffer { element } | CheckedType::Window { element, .. } => {
            types
                .element_type(element)
                .map(|element| vec![(subscript(), element)])
                .unwrap_or_default()
        }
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
    let clause = subscripts > 0 || carried.through_payload();
    let lifting = Lifting::of(carried, subject, clause);
    let lifted = formed.map_keys(&mut |read| Linear::term(lifting.read(read)));
    if !clause {
        return Ok(lifted);
    }
    let path_binders = (0..subscripts).map(|_| (Linear::constant(0), Linear::constant(SUBSCRIPT_END)));
    // INV-2 conditions the whole invariant on the carrying path. Reading
    // the binder itself keeps that path even when no term survived.
    let path_reads = vec![part(carried, subject)];
    Ok(Formed::Forall(match lifted {
        Formed::Plain(relation) => RangeClause {
            binders: path_binders.collect(),
            endpoints: Vec::new(),
            path_reads,
            guards: Vec::new(),
            conclusions: vec![relation],
            written: Default::default(),
            guard_reads: Vec::new(),
            conclusion_reads: vec![Vec::new()],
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

/// The read of the part `carried`'s path reaches below `subject`, holding
/// where the path is defined.
pub(crate) fn part(carried: &Carried, subject: &Subject) -> Read {
    Lifting::of(carried, subject, true).read(&Read {
        root: Root::Parameter(0),
        steps: Vec::new(),
        version: Version::AtPoint,
        domain: DomainSide::HoldsWhereDefined,
    })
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
}

impl<'l> Lifting<'l> {
    fn of(carried: &'l Carried, subject: &'l Subject, clause: bool) -> Self {
        Self {
            subject,
            path: &carried.path,
            shift: u32::try_from(carried.subscripts()).unwrap_or(u32::MAX),
            clause,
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
            Step::Index(offset) => Step::Index(self.linear(offset)),
            other => other.clone(),
        }));
        let root = match &read.root {
            Root::Parameter(0) => self.subject.root.clone(),
            Root::Bound(position) => Root::Bound(position + self.shift),
            Root::Apply(application) => Root::Apply(Box::new(Application {
                row: application.row.clone(),
                operands: application.operands.iter().map(|operand| self.linear(operand)).collect(),
            })),
            other => other.clone(),
        };
        Read {
            root,
            steps,
            version: if binder { self.subject.version } else { read.version },
            domain: if self.clause {
                DomainSide::HoldsWhereDefined
            } else {
                read.domain
            },
        }
    }

    /// An offset or an operand with each read rewritten, its terms sorted
    /// again: the rewriting is one to one, so no two terms merge.
    fn linear(&self, linear: &Linear<Read>) -> Linear<Read> {
        let mut terms = linear
            .terms
            .iter()
            .map(|(read, coefficient)| (self.read(read), coefficient.clone()))
            .collect::<Vec<_>>();
        terms.sort_by(|left, right| left.0.cmp(&right.0));
        Linear {
            terms,
            constant: linear.constant.clone(),
        }
    }
}
