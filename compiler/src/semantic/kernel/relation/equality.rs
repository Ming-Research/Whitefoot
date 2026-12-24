//! The parts of a value equality [OP-16, RANGE-1]: what `left == right`
//! states of two values of one equality type, part by part. The formation
//! of a written relation and the state's reading of a computed truth value
//! [STATE-2] take them from here.

use super::super::super::model::CheckedType;
use super::super::number::Num;
use super::{Linear, Read, Relation, Shared, Step, Sum, Written, compare};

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
    /// A type met again inside itself, or a type with [`Parts::Unlisted`]: a
    /// compiler limit.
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
        within: Vec::new(),
    };
    let expanded = expansion.expand(left, right, ty, &[]);
    if expansion.parts.len() > MAX_PARTS {
        expansion.parts.truncate(MAX_PARTS + 1);
        return Err(NoParts::Past(expansion.parts));
    }
    expanded.map(|()| expansion.parts)
}

/// The parts a value equality has expanded into so far, and the types of the
/// values it is inside. A type met again inside itself holds itself through
/// a `Box`, so expanding it has no end, with parts on the way or none.
struct Expansion<'p> {
    types: &'p dyn Fn(CheckedType) -> Parts,
    parts: Vec<Part>,
    within: Vec<CheckedType>,
}

impl Expansion<'_> {
    fn expand(&mut self, left: &Read, right: &Read, ty: CheckedType, guards: &[Relation<Read>]) -> Result<(), NoParts> {
        // Past the last part listed, what is left changes nothing.
        assert!(!self.within.contains(&ty), "TRIAL a type met again inside itself: {ty:?}");
        if self.parts.len() > MAX_PARTS || self.within.contains(&ty) {
            return Err(NoParts::Unlisted);
        }
        let parts = (self.types)(ty);
        if matches!(parts, Parts::Integer) {
            self.equal(left.clone(), right.clone(), guards);
            return Ok(());
        }
        self.within.push(ty);
        match parts {
            Parts::Integer => {}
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
        self.within.pop();
        Ok(())
    }

    fn equal(&mut self, left: Read, right: Read, guards: &[Relation<Read>]) {
        self.parts.push(Part {
            relation: compare(&Sum::term(left), Written::Equal, &Sum::term(right)),
            guards: guards.to_vec(),
        });
    }
}

/// `read` with one more step.
fn below(read: &Read, step: &Step) -> Read {
    let mut read = read.clone();
    read.steps.push(step.clone());
    read
}
