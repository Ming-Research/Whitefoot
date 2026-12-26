//! The parts of a value equality [OP-16, RANGE-1]: what `left == right`
//! states of two values of one equality type, part by part. The formation
//! of a written relation and the state's reading of a computed truth value
//! [STATE-2] take them from here.

use std::collections::BTreeMap;

use super::super::super::model::CheckedType;
use super::super::number::Num;
use super::{Atom, CompareAtom, CompareOp, Linear, Read, Relation, Shared, Step, Sum, Written, compare};

/// The most parts one value equality lists: an equality of more has more
/// atoms than a problem holds [DER-2].
const MAX_PARTS: usize = 4096;

/// The parts of a value of one type.
pub(crate) enum Parts {
    Integer,
    Struct(Vec<(u32, CheckedType)>),
    /// Each variant's number and payload fields.
    Enum(Vec<(u32, Vec<(u32, CheckedType)>)>),
    Array(u64, CheckedType),
    /// A value of an equality type whose parts no finite list gives, such as
    /// an array whose length is a symbolic const: a compiler limit.
    Unlisted,
    /// A value of a type that is not an equality type [OP-16].
    Opaque,
}

/// One part of a value equality, and the variants a payload part needs.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Part {
    pub(crate) relation: Relation<Read>,
    /// The tag comparisons a plain relation guards a payload part with; a
    /// range conclusion's reads carry their payload steps instead.
    pub(crate) guards: Vec<Relation<Read>>,
}

impl Part {
    /// The relation the part states of two values whatever variant they hold.
    pub(crate) fn whole(self) -> Relation<Read> {
        if self.guards.is_empty() {
            return self.relation;
        }
        let mut alternatives = self
            .guards
            .into_iter()
            .map(|guard| Relation::Not(Box::new(guard)))
            .collect::<Vec<_>>();
        alternatives.push(self.relation);
        Relation::Or(alternatives)
    }
}

/// Why a value equality has no list of parts.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum NoParts {
    /// More than [`MAX_PARTS`]: the first of them, one more than a problem
    /// holds atoms, so that a problem an instance of them enters is over the
    /// atoms' ceiling [DER-2].
    Past(Vec<Part>),
    /// A type with [`Parts::Unlisted`]: a compiler limit.
    Unlisted,
    /// A part of a type that is not an equality type [OP-16].
    Opaque,
}

/// The parts of `left == right` at type `ty`, `parts` giving those of each
/// type: each integer part, each pair of tags, and each payload part, which
/// relates the two sides where both hold its variant.
pub(crate) fn equality_parts(
    left: &Read,
    right: &Read,
    ty: CheckedType,
    parts: &dyn Fn(CheckedType) -> Parts,
) -> Result<Vec<Part>, NoParts> {
    let mut expansion = Expansion {
        types: parts,
        parts: Vec::new(),
    };
    let expanded = expansion.expand(left, right, ty, &[]);
    if expansion.parts.len() > MAX_PARTS {
        expansion.parts.truncate(MAX_PARTS + 1);
        return Err(NoParts::Past(expansion.parts));
    }
    expanded.map(|()| expansion.parts)
}

/// The parts a value equality has expanded into so far. The expansion ends: a
/// type holds itself only through a `Box`, which is no equality type [OP-16]
/// and has [`Parts::Opaque`].
struct Expansion<'p> {
    types: &'p dyn Fn(CheckedType) -> Parts,
    parts: Vec<Part>,
}

impl Expansion<'_> {
    fn expand(&mut self, left: &Read, right: &Read, ty: CheckedType, guards: &[Relation<Read>]) -> Result<(), NoParts> {
        // Past the last part listed, what is left changes nothing.
        if self.parts.len() > MAX_PARTS {
            return Err(NoParts::Unlisted);
        }
        match (self.types)(ty) {
            Parts::Integer => self.equal(left.clone(), right.clone(), guards),
            Parts::Struct(fields) => {
                for (field, field_type) in fields {
                    let step = Step::Field(field);
                    self.expand(&below(left, &step), &below(right, &step), field_type, guards)?;
                }
            }
            Parts::Array(length, element) => {
                for index in 0..length {
                    let before = self.parts.len();
                    let step = Step::Index(Shared::new(Linear::constant(i128::from(index))));
                    self.expand(&below(left, &step), &below(right, &step), element, guards)?;
                    // Every element has the parts of the first, so an
                    // element with none leaves the whole array with none.
                    if self.parts.len() == before {
                        break;
                    }
                }
            }
            Parts::Enum(variants) => {
                let tag = below(left, &Step::Tag);
                self.equal(tag.clone(), below(right, &Step::Tag), guards);
                for (variant, fields) in variants {
                    if fields.is_empty() {
                        continue;
                    }
                    let mut guarded = guards.to_vec();
                    guarded.push(compare(
                        &Sum::term(tag.clone()),
                        Written::Equal,
                        &Sum::constant(Num::from(i128::from(variant))),
                    ));
                    for (field, field_type) in fields {
                        let step = Step::Payload { variant, field };
                        self.expand(&below(left, &step), &below(right, &step), field_type, &guarded)?;
                    }
                }
            }
            Parts::Unlisted => return Err(NoParts::Unlisted),
            Parts::Opaque => return Err(NoParts::Opaque),
        }
        Ok(())
    }

    fn equal(&mut self, left: Read, right: Read, guards: &[Relation<Read>]) {
        self.parts.push(Part {
            relation: compare(&Sum::term(left), Written::Equal, &Sum::term(right)),
            guards: guards.to_vec(),
        });
    }
}

/// `relation` with each variant that guards a payload part read of the lesser
/// of the two sides' tags, so that a value equality, or its negation, has one
/// form in either order of its sides [PRF-1]. [`equality_parts`] guards a
/// part by the left side's tag, beside the part that, under the guards before
/// it, sets the two tags equal: only such a tag is replaced, so the form holds
/// exactly where the relation does.
pub(crate) fn in_one_order<K: Clone + Ord>(relation: &Relation<K>) -> Relation<K> {
    let parts = match relation {
        Relation::Not(inner) => return Relation::Not(Box::new(in_one_order(inner))),
        Relation::And(parts) => parts,
        _ => return relation.clone(),
    };
    // The lesser of the two values each part sets equal, by the greater, with
    // the guards the part has.
    let mut lesser = BTreeMap::<&K, (&K, &[Relation<K>])>::new();
    for part in parts {
        let (equal, guards) = match part {
            Relation::Or(alternatives) => match alternatives.split_last() {
                Some(split) => split,
                None => continue,
            },
            part => (part, &[][..]),
        };
        if let Relation::Atom(Atom::Compare(atom)) = equal
            && atom.op == CompareOp::Eq
            && atom.constant.is_zero()
            && let [(low, _), (high, _)] = atom.terms.as_slice()
        {
            lesser.insert(high, (low, guards));
        }
    }
    let rewritten = |alternatives: &[Relation<K>]| {
        let guard = |(position, alternative): (usize, &Relation<K>)| {
            if let Relation::Not(inner) = alternative
                && let Relation::Atom(Atom::Compare(atom)) = &**inner
                && let [(tag, coefficient)] = atom.terms.as_slice()
                && let Some((low, guards)) = lesser.get(tag)
                && alternatives[..position] == **guards
            {
                let atom = CompareAtom {
                    terms: vec![((*low).clone(), coefficient.clone())],
                    ..atom.clone()
                };
                return Relation::Not(Box::new(Relation::Atom(Atom::Compare(atom))));
            }
            alternative.clone()
        };
        alternatives.iter().enumerate().map(guard).collect::<Vec<_>>()
    };
    let part = |part: &Relation<K>| match part {
        Relation::Or(alternatives) => Relation::Or(rewritten(alternatives)),
        part => part.clone(),
    };
    Relation::And(parts.iter().map(part).collect())
}

/// `read` with one more step.
fn below(read: &Read, step: &Step) -> Read {
    let mut read = read.clone();
    read.steps.push(step.clone());
    read
}
