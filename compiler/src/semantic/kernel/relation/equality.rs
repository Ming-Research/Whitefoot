//! The parts of a value equality [OP-16, REL-1]: what `left == right`
//! states of two values of one equality type, part by part. The formation
//! of a written relation and the state's reading of a computed truth value
//! [STATE-2] take them from here.

use std::collections::{BTreeMap, HashMap};

use super::super::super::model::CheckedType;
use super::super::number::Num;
use super::{
    Atom, CompareAtom, CompareOp, Linear, Read, Relation, Shared, Step, Sum, Written, compare,
    unlisted, whole,
};

/// The most parts one value equality lists: an equality of more has more
/// atoms than a problem holds [DER-2].
const MAX_PARTS: u64 = 4096;

/// The most parts of an array that an equality lists [REL-1].
const MAX_ARRAY_PARTS: u64 = 512;

/// The parts of a value of one type.
pub(crate) enum Parts {
    Integer,
    Struct(Vec<(u32, CheckedType)>),
    /// Each variant's number and payload fields.
    Enum(Vec<(u32, Vec<(u32, CheckedType)>)>),
    /// An array's length, where this instance fixes it, and its element.
    Array(Option<u64>, CheckedType),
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

/// A value equality of a type that is not an equality type, or has a part of
/// one that is not [OP-16].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct NoEquality;

/// The parts of `left == right` at type `ty`, `parts` giving those of each
/// type: each integer part, each pair of tags, and each payload part, which
/// relates the two sides where both hold its variant [REL-1]. An array of more
/// than [`MAX_ARRAY_PARTS`] parts, or of a number this instance does not fix,
/// is one part, the [`whole`] equality of its two values. An equality of more parts than
/// [`MAX_PARTS`] is one [`unlisted`] part.
pub(crate) fn equality_parts(
    left: &Read,
    right: &Read,
    ty: CheckedType,
    parts: &dyn Fn(CheckedType) -> Parts,
) -> Result<Vec<Part>, NoEquality> {
    let mut expansion = Expansion {
        types: parts,
        counts: HashMap::new(),
        parts: Vec::new(),
    };
    if expansion.count(ty)?.listed > MAX_PARTS {
        return Ok(vec![Part {
            relation: unlisted(Linear::term(left.clone()), Linear::term(right.clone())),
            guards: Vec::new(),
        }]);
    }
    expansion.expand(left, right, ty, &[])?;
    Ok(expansion.parts)
}

/// How many parts a type has, up to the greatest number a `u64` holds.
#[derive(Clone, Copy)]
struct Count {
    /// Its integer parts and variant tags, those of every variant's payload
    /// included; the greatest number where an instance fixes none.
    parts: u64,
    /// Those an equality lists, an array read whole counting as one.
    listed: u64,
}

impl Count {
    const NONE: Self = Self {
        parts: 0,
        listed: 0,
    };
    const ONE: Self = Self {
        parts: 1,
        listed: 1,
    };
    const MOST: Self = Self {
        parts: u64::MAX,
        listed: u64::MAX,
    };

    const fn plus(self, other: Self) -> Self {
        Self {
            parts: self.parts.saturating_add(other.parts),
            listed: self.listed.saturating_add(other.listed),
        }
    }

    /// The count of an array of `length` elements of this count.
    fn array(self, length: Option<u64>) -> Self {
        if self.parts == 0 {
            return Self::NONE;
        }
        let parts = length.map_or(u64::MAX, |length| self.parts.saturating_mul(length));
        Self {
            parts,
            listed: match length {
                Some(length) if parts <= MAX_ARRAY_PARTS => self.listed.saturating_mul(length),
                _ => 1,
            },
        }
    }
}

/// The parts a value equality has expanded into so far.
struct Expansion<'p> {
    types: &'p dyn Fn(CheckedType) -> Parts,
    /// Each type's count, formed once.
    counts: HashMap<CheckedType, Count>,
    parts: Vec<Part>,
}

impl Expansion<'_> {
    fn count(&mut self, ty: CheckedType) -> Result<Count, NoEquality> {
        if let Some(count) = self.counts.get(&ty) {
            return Ok(*count);
        }
        // A type that holds itself has no greatest number of parts.
        self.counts.insert(ty, Count::MOST);
        let count = match (self.types)(ty) {
            Parts::Integer => Count::ONE,
            Parts::Struct(fields) => self.sum(&fields)?,
            Parts::Enum(variants) => {
                let mut count = Count::ONE;
                for (_, fields) in &variants {
                    count = count.plus(self.sum(fields)?);
                }
                count
            }
            Parts::Array(length, element) => self.count(element)?.array(length),
            Parts::Opaque => return Err(NoEquality),
        };
        self.counts.insert(ty, count);
        Ok(count)
    }

    fn sum(&mut self, fields: &[(u32, CheckedType)]) -> Result<Count, NoEquality> {
        let mut count = Count::NONE;
        for (_, field) in fields {
            count = count.plus(self.count(*field)?);
        }
        Ok(count)
    }

    /// Adds the parts of a type that lists at most [`MAX_PARTS`].
    fn expand(
        &mut self,
        left: &Read,
        right: &Read,
        ty: CheckedType,
        guards: &[Relation<Read>],
    ) -> Result<(), NoEquality> {
        let count = self.count(ty)?;
        match (self.types)(ty) {
            Parts::Integer => self.equal(left.clone(), right.clone(), guards),
            Parts::Struct(fields) => {
                for (field, field_type) in fields {
                    let step = Step::Field(field);
                    self.expand(
                        &below(left, &step),
                        &below(right, &step),
                        field_type,
                        guards,
                    )?;
                }
            }
            Parts::Array(..) if count.parts == 0 => {}
            Parts::Array(Some(length), element) if count.parts <= MAX_ARRAY_PARTS => {
                for index in 0..length {
                    let step = Step::Index(Shared::new(Linear::constant(i128::from(index))));
                    self.expand(&below(left, &step), &below(right, &step), element, guards)?;
                }
            }
            Parts::Array(..) => self.parts.push(Part {
                relation: whole(Linear::term(left.clone()), Linear::term(right.clone())),
                guards: guards.to_vec(),
            }),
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
                        self.expand(
                            &below(left, &step),
                            &below(right, &step),
                            field_type,
                            &guarded,
                        )?;
                    }
                }
            }
            Parts::Opaque => return Err(NoEquality),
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
        alternatives
            .iter()
            .enumerate()
            .map(guard)
            .collect::<Vec<_>>()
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
