//! Forming one written relation from its syntax and an environment
//! [REL-1].
//!
//! The walk is the same for every site: the syntax decides the shape, and
//! the environment answers only what a name denotes, which version of the
//! state a read takes, the types below it, and the binder a type invariant
//! reads. A form some site's environment cannot bind is refused as not in
//! the environment; no site keeps a list of the shapes it admits. Each
//! refusal names how the form fails a condition of [REL-5], at the smallest
//! node that fails it.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::syntax::NodeId;
use crate::syntax::terminal::{FixedTerminal, TerminalPredicate};
use crate::syntax::views::{
    PlaceSuffix, RelationForm, SyntaxView, SyntaxViewFailure, TruthOperation,
};
use crate::{DeclarationId, NodePath, Production};

use super::super::super::model::{CheckedMeasure, CheckedType, FloatType, IntegerType};
use super::super::number::Num;
use super::super::state::truth_tag;
#[cfg(test)]
use super::super::tallies::{self, Tally};
use super::{
    Application, Atom, Bound, DomainAtom, DomainSide, Endpoint, FormationFailure, Formed, Linear,
    Meaning, NoEquality, Part, Parts, RangeClause, RangePart, Read, ReadCheck, ReadCondition,
    ReadWhole, Refusal, Relation, Root, SelectedRow, Shared, Step, Sum, Version, Written,
    WrittenComparison, bound, compare, equality_parts,
};

/// The expression nodes a relation, or one part of a range clause, is formed
/// over at most, its definitions substituted [REL-2].
pub(super) const NODES: usize = 4096;

/// What of a relation is over [`NODES`], which decides the source change
/// that brings it within them.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Oversized {
    /// The values an atom reads, or an end of a range.
    Value,
    /// A conjunction, each of whose conjuncts is within the count by itself.
    Conjunction(Conjoined),
    /// Another truth combination.
    Truth,
}

/// Where a conjunction stands, which decides how its conjuncts are split.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Conjoined {
    /// The whole relation of a clause or an invariant.
    Relation,
    Guard,
    Conclusion,
}

/// What a site supplies to formation.
pub(crate) trait Env {
    fn tree(&self) -> &SyntaxView<'_>;
    /// Who answers for a plain relation's reads being defined.
    fn domain_side(&self) -> DomainSide;
    /// The version a read of `root` takes, written with `entry(..)` or not;
    /// `None` where the environment has no such version.
    fn version(&self, root: &Root, entry: bool) -> Option<Version>;
    /// The root a relation at this place must read: a type invariant's
    /// binder [REL-5].
    fn binder(&self) -> Option<Root>;
    /// The declaration a range binder declares.
    fn binder_declaration(&self, binder: NodeId) -> Option<DeclarationId>;
    /// The declaration a place base uses, where it uses one.
    fn used_declaration(&self, pbase: NodeId) -> Option<DeclarationId>;
    /// A resolved name unavailable at this proof point [REL-3].
    fn pending_read(&self, pbase: NodeId) -> Option<super::PendingRead>;
    /// What a place base names, other than a range binder.
    fn name(&self, place: NodeId, pbase: NodeId) -> Result<Name, Unanswered>;
    /// A numeric literal's value and type; a generic numeric identity at a
    /// symbolic instance has its type parameter's type.
    fn literal(&self, atom: NodeId, token: usize) -> Result<Literal, Unanswered>;
    /// One step below `selected`: the suffix `suffix`, followed by `next`.
    fn step(
        &self,
        selected: Selected,
        suffix: NodeId,
        next: Option<NodeId>,
    ) -> Result<StepForm, Unanswered>;
    /// The integer the named const `declaration` holds at the end of the
    /// field path `fields` [CONST-2]; `None` where it holds none there.
    fn const_field(&self, declaration: DeclarationId, fields: &[u32]) -> Option<Num>;

    /// The name a const generic is declared with.
    fn const_generic_name(&self, declaration: DeclarationId) -> Option<String>;

    /// The parts value equality compares in a value of `ty`, or
    /// [`Parts::Opaque`] where `ty` is not an equality type [OP-16].
    fn parts(&self, ty: CheckedType) -> Parts;
    /// Whether `ty` is the argument of a type parameter at a concrete
    /// instance of the relation's function [REL-3].
    fn argument(&self, ty: CheckedType) -> bool;
    /// The number of the variant `variant` names in `ty`.
    fn variant(&self, ty: CheckedType, variant: NodeId) -> Result<u32, Unanswered>;
    /// What a call in a relation denotes, over operands of the formed types `operands`: the row
    /// their types select [OP-17].
    fn call(&self, call: NodeId, operands: &[CheckedType]) -> Result<CallForm, Unanswered>;
    /// What an infix operator other than a comparison or an exact `+`, `-`
    /// or `*` denotes over operands of the formed types `operands`.
    fn infix(&self, operator: NodeId, operands: &[CheckedType]) -> Result<CallForm, Unanswered>;
}

/// Why an environment gives no answer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Unanswered {
    /// The written form fails a condition of [REL-5].
    Refused(Refusal),
    /// A reference is not followed by `^` before a step below its referent,
    /// which [TYPE-7] rejects, a rule defined before REL-5 [DIAG-4].
    Unfollowed,
    /// An operation's operands or written type arguments meet no row of its
    /// family [OP-7].
    Untyped(Untyped),
    /// The selected value has no step of the written form, which the rule of
    /// that form rejects, one defined before REL-5 [DIAG-4]: a range step
    /// over a base that gives no range kind [REF-4], a referent step after no
    /// reference [TYPE-7], a subscript of a value without elements [OP-4], or
    /// a member the value's type does not declare [TYPE-5].
    Stepless(Selected),
    /// The environment's own state broke an invariant: a compiler failure,
    /// never a source verdict.
    Malformed,
}

/// How an operation as written meets no row of its family [OP-7].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Untyped {
    /// Too few operands, or written types no row takes.
    Row,
    /// The operand at this position is beyond the row's, or has a type none
    /// of the family's rows takes.
    At(usize),
    /// The operand at `position` has the type `found` where the row takes
    /// `expected`.
    Operand {
        position: usize,
        expected: CheckedType,
        found: CheckedType,
    },
}

impl From<Refusal> for Unanswered {
    fn from(reason: Refusal) -> Self {
        Self::Refused(reason)
    }
}

/// A numeric literal.
pub(crate) enum Literal {
    Integer(i128, CheckedType),
    Float(FloatType, u64),
}

/// What a place base names.
pub(crate) enum Name {
    Value {
        root: Root,
        selected: Selected,
    },
    /// An integer the instance fixes: a named const's value, or a const
    /// generic's argument as an affine sum over the const generics it names.
    Integer {
        value: Sum<Root>,
        ty: IntegerType,
    },
    /// A `define`, by the expression it abbreviates.
    Define(NodeId),
}

/// What a place's suffixes have selected so far.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Selected {
    Value(CheckedType),
    /// A reference binding not yet followed by `^`; a range reference's
    /// referent is a run.
    Holder {
        ty: CheckedType,
        range: bool,
    },
    /// The run a range reference or a segment names, of this element type.
    Run(CheckedType),
    /// The pages of a paged window, each a run of this element type.
    Pages(CheckedType),
}

/// One step an environment types.
pub(crate) enum StepForm {
    Referent(Selected),
    Field(u32, CheckedType),
    Payload {
        variant: u32,
        field: u32,
        ty: CheckedType,
    },
    /// A measure, ending the place; `consumed` suffixes, the first included.
    Measure {
        measure: CheckedMeasure,
        consumed: usize,
    },
    /// One element, the one after a subscript.
    Element(Selected),
    /// A paged window's pages, which a subscript selects one of.
    Pages(CheckedType),
    /// The content of a `Box`, which the same suffix then applies to: a
    /// measure a prelude clause writes on a boxed window reads the window
    /// inside.
    Content(CheckedType),
}

/// What a call or an infix operation denotes in a relation.
pub(crate) enum CallForm {
    /// A conversion every value survives unchanged, within one type or into a
    /// wider one. An integer's stands for its operand at the destination type
    /// everywhere but in a row's operand, where it is a row like any other
    /// [REL-2]. A float's is that row everywhere, since no result fact makes
    /// it its operand [OP-17].
    Widening(CheckedType),
    /// A domain query's row, whose atom states its operands' domain.
    Domain(SelectedRow),
    /// A pure, total row, whose result over the operands is a term.
    Apply {
        row: SelectedRow,
        result: CheckedType,
    },
    /// A Boolean operation over Bool operands [REL-1].
    Connective(TruthOperation),
}

/// What a formation keeps of a relation beside its normalized form.
#[derive(Clone, Debug, Default)]
pub(crate) struct WrittenText {
    /// A type invariant's integer comparison as DER-1 writes it, before
    /// normalization, for repetition against a comparison step [PRF-1].
    pub(crate) type_bound: Option<Box<Bound<Read>>>,
    /// Each value of the present state the relation reads through a name of
    /// its scope, with its text as written, a name of its own `define`s
    /// expanded.
    pub(crate) reads: Vec<(Read, String)>,
    /// Each name of the relation's scope that is no parameter's, result's or
    /// binding's, and what it stands for.
    pub(crate) names: Vec<(String, Meaning)>,
    /// Each subscript the relation's reads form, its `define`s' included.
    pub(crate) subscripts: Vec<Subscript>,
    /// Each payload selection the relation's reads write, the same.
    pub(crate) payloads: Vec<PayloadRead>,
    /// What is over the count of nodes, where the formation is refused for it.
    pub(crate) oversized: Option<Oversized>,
}

/// One subscript of a relation's read, which owes its bound [REL-4] even
/// where the normalized relation no longer holds the read.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Subscript {
    /// The suffix that writes it.
    pub(crate) node: NodePath,
    /// The read it subscripts, and that read's text.
    pub(crate) base: Read,
    pub(crate) base_text: String,
    pub(crate) offset: Linear<Read>,
    pub(crate) offset_text: String,
}

/// One payload selection of a relation's read, which owes that the value it
/// selects from holds its variant [REL-4], even where the relation states
/// nothing of the read's value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PayloadRead {
    /// The suffix that writes it.
    pub(crate) node: NodePath,
    /// The read it selects from, and that read's text.
    pub(crate) base: Read,
    pub(crate) base_text: String,
    /// The number and the name of the variant.
    pub(crate) variant: u32,
    pub(crate) name: String,
    /// How many of the relation's subscripts are read before it.
    after: usize,
}

impl PayloadRead {
    /// That the value holds the variant.
    pub(crate) fn held(&self) -> Relation<Read> {
        compare(
            &Sum::term(projected(self.base.clone(), Step::Tag)),
            Written::Equal,
            &Sum::constant(Num::from(i128::from(self.variant))),
        )
    }

    /// The same as written.
    pub(crate) fn text(&self) -> String {
        format!("{} is {}", self.base_text, self.name)
    }
}

/// One selection a relation's read makes, which owes that it is defined.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Selection<'r> {
    Subscript(&'r Subscript),
    Payload(&'r PayloadRead),
}

/// The selections of a relation's reads, in the order they are owed [REL-4].
pub(crate) fn selections<'r>(
    subscripts: &'r [Subscript],
    payloads: &'r [PayloadRead],
) -> Vec<Selection<'r>> {
    let mut found = Vec::with_capacity(subscripts.len() + payloads.len());
    let mut payloads = payloads.iter().peekable();
    for (position, subscript) in subscripts.iter().enumerate() {
        while let Some(payload) = payloads.next_if(|payload| payload.after <= position) {
            found.push(Selection::Payload(payload));
        }
        found.push(Selection::Subscript(subscript));
    }
    found.extend(payloads.map(Selection::Payload));
    found
}

/// Forms the relation written at `node`: a clause's relation, a
/// `range_clause`, a `header_invariant`, an `invariant_stmt`, a
/// `type_invariant`, or a certificate step's comparison [PRF-1]; and keeps in
/// `text` what a payload or a read's bound needs of it.
pub(crate) fn form_with_text(
    node: NodeId,
    env: &dyn Env,
    text: &mut WrittenText,
) -> Result<Formed<Read>, FormationFailure> {
    let mut former = Former::new(env);
    let formed = former.formed(node).map_err(|failure| {
        text.oversized = former.oversized;
        failure.at(env.tree(), node)
    })?;
    // [REL-5] condition 4: a type invariant's relation reads its binder, as
    // written: a read multiplied by zero is still read.
    if former.binder.is_some() && !former.binder_read {
        return Err(Failure::refused(node, Refusal::BinderUnread).at(env.tree(), node));
    }
    if let Formed::Plain(relation) = &formed {
        former
            .note_applications(relation)
            .map_err(|failure| failure.at(env.tree(), node))?;
    }
    *text = WrittenText {
        type_bound: former.written_bound.map(Box::new),
        reads: former.reads,
        names: former.names,
        subscripts: former.subscripts,
        payloads: former.payloads,
        oversized: None,
    };
    Ok(formed)
}

/// One value a named certificate step writes [PRF-2]: an affine integer
/// sum at its integer type, or a non-integer value read through its
/// projections, with the atom that writes it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Operand {
    Integer(Linear<Read>, CheckedType),
    Place(Read, CheckedType, NodePath),
}

/// A named step owes its arguments' reads at the step, even where the
/// instance at their values is vacuous [REL-4, PRF-2].
#[derive(Clone, Debug)]
pub(crate) struct Arguments {
    pub(crate) values: Vec<Operand>,
    pub(crate) checks: Vec<ReadCheck<Read>>,
}

impl Arguments {
    /// The atom of the first value from position `first` on that is no
    /// integer, `first` being that of the value written for a range fact's
    /// first bound variable, which is an integer [REL-3].
    pub(crate) fn non_integer(&self, first: usize) -> Option<&NodePath> {
        self.values
            .iter()
            .skip(first)
            .find_map(|value| match value {
                Operand::Place(_, _, node) => Some(node),
                Operand::Integer(..) => None,
            })
    }
}

/// Forms the values `atoms` of a named certificate step, in order, each as
/// a relation's atom forms [REL-1].
pub(crate) fn form_atoms(atoms: &[NodeId], env: &dyn Env) -> Result<Arguments, FormationFailure> {
    let mut former = Former::new(env);
    former.read_checks = Some(Vec::new());
    // A step's values are no relation.
    former.nodes = None;
    let values = atoms
        .iter()
        .map(|&node| {
            former
                .written_value(node)
                .map_err(|failure| failure.at(env.tree(), node))
        })
        .collect::<Result<_, _>>()?;
    Ok(Arguments {
        values,
        checks: former.read_checks.expect("forming named arguments"),
    })
}

/// Why the `define` expression at `node` has no value a relation can name;
/// `None` where it has one, or is a reference or a run, below which a relation
/// that names the definition reads [REL-1].
pub(crate) fn value_failure(node: NodeId, env: &dyn Env) -> Option<FormationFailure> {
    let mut former = Former::new(env);
    let failure = former.define(node, &[], false).err()?;
    if matches!(failure.kind, FailureKind::Preceded(_))
        && former.stands_for(node, failure.node).unwrap_or(false)
    {
        return None;
    }
    Some(failure.at(env.tree(), node))
}

/// The comparison a step writes at `node`, `affine_expr compare_op
/// affine_expr`: its operator as written and, where both sides form as
/// integers, the comparison as DER-1 writes it, which a multiplied step
/// scales and a repeat is judged by [PRF-1].
pub(crate) fn written_comparison(
    node: NodeId,
    env: &dyn Env,
) -> Result<WrittenComparison<Read>, FormationFailure> {
    Former::new(env)
        .written_comparison(node)
        .map_err(|failure| failure.at(env.tree(), node))
}

/// A failure before its node is known: the node it arose at, if any.
struct Failure {
    node: Option<NodeId>,
    kind: FailureKind,
}

enum FailureKind {
    Pending(Box<super::PendingRead>),
    Refused(Refusal),
    Preceded(ReadWhole),
    Untyped(Option<(CheckedType, CheckedType)>),
    Stepless(Selected),
    Malformed,
}

impl Failure {
    fn refused(node: NodeId, reason: Refusal) -> Self {
        Self {
            node: Some(node),
            kind: FailureKind::Refused(reason),
        }
    }
    fn preceded(node: NodeId, whole: ReadWhole) -> Self {
        Self {
            node: Some(node),
            kind: FailureKind::Preceded(whole),
        }
    }
    fn malformed(node: NodeId) -> Self {
        Self {
            node: Some(node),
            kind: FailureKind::Malformed,
        }
    }
    /// Whether the form is refused for its count of nodes.
    fn over_the_count(&self) -> bool {
        matches!(self.kind, FailureKind::Refused(Refusal::TooManyNodes))
    }
    /// The environment's answer at `node` that gave no value.
    fn unanswered(node: NodeId, answer: Unanswered) -> Self {
        Self {
            node: Some(node),
            kind: match answer {
                Unanswered::Refused(reason) => FailureKind::Refused(reason),
                Unanswered::Unfollowed => FailureKind::Preceded(ReadWhole::Reference),
                Unanswered::Untyped(Untyped::Operand {
                    expected, found, ..
                }) => FailureKind::Untyped(Some((expected, found))),
                Unanswered::Untyped(Untyped::Row | Untyped::At(_)) => FailureKind::Untyped(None),
                Unanswered::Stepless(base) => FailureKind::Stepless(base),
                Unanswered::Malformed => FailureKind::Malformed,
            },
        }
    }
    /// The environment's answer for the operation at `node` over the
    /// operands `written`, at the operand it is about where it is about one.
    fn unselected(node: NodeId, written: &[NodeId], answer: Unanswered) -> Self {
        let position = match answer {
            Unanswered::Untyped(Untyped::At(position) | Untyped::Operand { position, .. }) => {
                Some(position)
            }
            _ => None,
        };
        let at = position
            .and_then(|position| written.get(position))
            .copied()
            .unwrap_or(node);
        Self::unanswered(at, answer)
    }
    fn at(self, tree: &SyntaxView<'_>, fallback: NodeId) -> FormationFailure {
        let node = tree
            .path(self.node.unwrap_or(fallback))
            .or_else(|_| tree.path(fallback))
            .cloned()
            .unwrap_or_else(|_| NodePath {
                components: Vec::new(),
            });
        match self.kind {
            FailureKind::Pending(read) => FormationFailure::Pending(read),
            FailureKind::Refused(reason) => FormationFailure::Refused { node, reason },
            FailureKind::Preceded(whole) => FormationFailure::Preceded { node, whole },
            FailureKind::Untyped(operand) => FormationFailure::Untyped { node, operand },
            FailureKind::Stepless(base) => FormationFailure::Stepless { node, base },
            FailureKind::Malformed => FormationFailure::Malformed { node },
        }
    }
}

impl From<SyntaxViewFailure> for Failure {
    fn from(_: SyntaxViewFailure) -> Self {
        Self {
            node: None,
            kind: FailureKind::Malformed,
        }
    }
}

type Formation<T> = Result<T, Failure>;

/// A value a side of a relation denotes.
#[derive(Clone)]
enum Value {
    /// An affine integer sum, at its integer type.
    Integer(Sum<Read>, CheckedType),
    /// A non-integer value, read through its projections.
    Place(Read, CheckedType),
    /// A Bool value formed as a relation.
    Relation(Relation<Read>),
}

impl Value {
    /// The type the value is formed at, which selects a row over it.
    fn ty(&self) -> CheckedType {
        match self {
            Self::Integer(_, ty) | Self::Place(_, ty) => *ty,
            Self::Relation(_) => CheckedType::Bool,
        }
    }
}

/// The variants a range relation requires and excludes [REL-5] condition 5,
/// each keyed by its read up to the value with variants, so two keys are one
/// exactly where they are written identically after formation.
#[derive(Clone, Default)]
struct Variants {
    required: BTreeMap<Read, BTreeSet<u32>>,
    excluded: BTreeMap<Read, BTreeSet<u32>>,
}

impl Variants {
    fn require(&mut self, key: Read, variant: u32) {
        self.required.entry(key).or_default().insert(variant);
    }

    fn exclude(&mut self, key: Read, variant: u32) {
        self.excluded.entry(key).or_default().insert(variant);
    }

    fn extend(&mut self, other: Self) {
        for (key, variants) in other.required {
            self.required.entry(key).or_default().extend(variants);
        }
        for (key, variants) in other.excluded {
            self.excluded.entry(key).or_default().extend(variants);
        }
    }

    /// Whether some key is required to hold two variants, or a variant it
    /// is also excluded from.
    fn conflict(&self) -> bool {
        self.required.iter().any(|(key, required)| {
            required.len() > 1
                || self
                    .excluded
                    .get(key)
                    .is_some_and(|excluded| !excluded.is_disjoint(required))
        })
    }
}

/// How a `define` is used: its expression, the suffixes written after its name,
/// whether the use is in a row's operand, and whether it is at entry.
type DefineUse = (NodeId, Vec<NodeId>, bool, bool);

struct Former<'env> {
    env: &'env dyn Env,
    /// Each operation applied so far, by [`Shared::address`], with the call or
    /// infix expression that writes it.
    applications: HashMap<usize, (Shared<Application>, NodeId)>,
    /// Each range binder's position, and the integer type its range gives it.
    binders: HashMap<DeclarationId, (u32, CheckedType)>,
    domain: DomainSide,
    /// The `define`s being expanded, innermost last.
    defines: Vec<NodeId>,
    /// The value of each `define` formed so far with the suffixes its use
    /// wrote, whether that use is in a row's operand, whose value is
    /// another than the relation's, and whether it is at entry: so each is
    /// formed at most four times however often it is named. What forming one records, the reads, names and
    /// subscripts it meets, is recorded once by the first use. Emptied where
    /// a range endpoint or a range relation begins, which record their own.
    /// Beside each value are the nodes it stands for, which every use outside
    /// an operand counts [REL-2].
    defined: HashMap<DefineUse, (Value, usize)>,
    /// Whether a row's operand is being formed: the value the program has
    /// where it computes what is written, each `+`, `-`, `*` and conversion a
    /// row of its own and each subscript below it such a value too, since two
    /// applications of a row are one value where their operands are one
    /// [STATE-3]. Elsewhere those are the integers of the relation [REL-2].
    in_operand: bool,
    /// Whether a range clause's guard or conclusion is being formed.
    in_range_relation: bool,
    range_reads: Vec<Read>,
    /// Collect the obligations of a range endpoint or named arguments
    /// while the selections and their source spellings are available.
    read_checks: Option<Vec<ReadCheck<Read>>>,
    /// The variants the range relation being formed requires and excludes:
    /// each payload selection it writes, and a guard's variant atom.
    variants: Variants,
    /// A type invariant's binder, and whether a read the relation writes
    /// begins at it [REL-5] condition 4.
    binder: Option<Root>,
    binder_read: bool,
    /// The current integer comparison of a type invariant or a range
    /// clause, before the common divisor is removed [PRF-1].
    written_bound: Option<Bound<Read>>,
    /// Each place the relation reads, with its text as written.
    reads: Vec<(Read, String)>,
    /// How many bytes of the place just formed come before the measure a
    /// prelude clause writes on a boxed window.
    unboxed_at: Option<usize>,
    names: Vec<(String, Meaning)>,
    subscripts: Vec<Subscript>,
    payloads: Vec<PayloadRead>,
    /// The expression nodes formed so far of the relation or the part of a
    /// range clause being formed, where they are limited [REL-2].
    nodes: Option<usize>,
    /// What went over that count.
    oversized: Option<Oversized>,
}

impl<'env> Former<'env> {
    fn new(env: &'env dyn Env) -> Self {
        Self {
            env,
            applications: HashMap::new(),
            binders: HashMap::new(),
            domain: env.domain_side(),
            defines: Vec::new(),
            defined: HashMap::new(),
            in_operand: false,
            in_range_relation: false,
            range_reads: Vec::new(),
            read_checks: None,
            variants: Variants::default(),
            binder: env.binder(),
            binder_read: false,
            written_bound: None,
            reads: Vec::new(),
            unboxed_at: None,
            names: Vec::new(),
            subscripts: Vec::new(),
            payloads: Vec::new(),
            nodes: Some(0),
            oversized: None,
        }
    }

    /// One written value of a named step.
    fn written_value(&mut self, node: NodeId) -> Formation<Operand> {
        match self.atom(node)? {
            Value::Integer(sum, ty) => Ok(Operand::Integer(sum.linear(), ty)),
            Value::Place(read, ty) => Ok(Operand::Place(read, ty, self.tree().path(node)?.clone())),
            // A truth value is no value a step writes [REL-2].
            Value::Relation(_) => Err(Failure::refused(node, Refusal::NotAValue)),
        }
    }

    /// A step's comparison: its operator, and for two integer sides the
    /// comparison as DER-1 writes it.
    fn written_comparison(&mut self, node: NodeId) -> Formation<WrittenComparison<Read>> {
        let RelationForm::Comparison {
            left,
            operator,
            right,
        } = self.tree().relation_form(node)?
        else {
            return Err(SyntaxViewFailure::InvalidCanonicalTree.into());
        };
        let written = self.written(operator)?;
        let left = self.expression(left)?;
        let right = self.expression(right)?;
        let bound = match (left, right) {
            (Value::Integer(left, _), Value::Integer(right, _)) => {
                Some(bound(&left, written, &right))
            }
            _ => None,
        };
        Ok(WrittenComparison { written, bound })
    }
}

impl Former<'_> {
    fn tree(&self) -> &SyntaxView<'_> {
        self.env.tree()
    }

    /// Counts one expression node, written at `node` [REL-2]: a literal, a
    /// name other than a definition's, `entry`, a step, an operation applied
    /// to its operands, a comparison, a variant atom and `unchanged` are one
    /// each, and parentheses and a definition's name are none.
    fn count(&mut self, node: NodeId) -> Formation<()> {
        self.count_all(node, 1)
    }

    /// Counts the `added` nodes that what is written at `node` stands for.
    fn count_all(&mut self, node: NodeId, added: usize) -> Formation<()> {
        if let Some(nodes) = &mut self.nodes {
            *nodes += added;
            if *nodes > NODES {
                return Err(Failure::refused(node, Refusal::TooManyNodes));
            }
        }
        Ok(())
    }

    /// Starts the count of the next part of a range clause: each end of a
    /// range, each guard and each conclusion is counted on its own.
    fn count_afresh(&mut self) {
        self.nodes = self.nodes.map(|_| 0);
    }

    fn formed(&mut self, node: NodeId) -> Formation<Formed<Read>> {
        let relation = match self.tree().production(node)? {
            Production::RangeClause => return Ok(Formed::Forall(self.range_clause(node)?)),
            Production::Relation => node,
            Production::HeaderInvariant | Production::TypeInvariant => {
                if let Some(range) = self
                    .tree()
                    .first_child_with(node, Production::RangeClause)?
                {
                    return Ok(Formed::Forall(self.range_clause(range)?));
                }
                self.tree()
                    .relation(node)?
                    .ok_or(SyntaxViewFailure::InvalidCanonicalTree)?
            }
            Production::InvariantStmt => self
                .tree()
                .relation(node)?
                .ok_or(SyntaxViewFailure::InvalidCanonicalTree)?,
            // A step's comparison in parentheses forms as a local
            // invariant's relation forms [PRF-1]; a named premise is no
            // relation of its own.
            Production::ProofUse => self
                .tree()
                .relation(node)?
                .ok_or_else(|| Failure::malformed(node))?,
            // Formation is asked only at the five places' nodes and at a
            // step's comparison.
            _ => return Err(Failure::malformed(node)),
        };
        let formed = self.clause(relation);
        Ok(Formed::Plain(self.sized(
            formed,
            relation,
            Conjoined::Relation,
        )?))
    }

    /// `formed`, the formation of the relation at `node`, keeping what of it
    /// is over the count of nodes where it is refused for that.
    fn sized<T>(&mut self, formed: Formation<T>, node: NodeId, place: Conjoined) -> Formation<T> {
        if formed.as_ref().is_err_and(Failure::over_the_count) {
            self.oversized = Some(self.oversized_relation(node, place)?);
        }
        formed
    }

    /// What of the relation at `node`, which is over the count, is over it: a
    /// conjunction where each conjunct is within the count by itself, else
    /// the first conjunct that is not.
    fn oversized_relation(&self, node: NodeId, place: Conjoined) -> Formation<Oversized> {
        let (mut met, mut pending) = (HashSet::new(), vec![node]);
        let mut conjoined = false;
        while let Some(node) = pending.pop() {
            let node = self.named_relation(node)?;
            // A definition named twice is one conjunct.
            if !met.insert(node) {
                continue;
            }
            let form = self.tree().relation_form(node)?;
            if let RelationForm::Truth {
                operation: TruthOperation::And,
                operands,
            } = form
            {
                conjoined = true;
                pending.extend(operands.into_iter().rev());
                continue;
            }
            let mut alone = Former::new(self.env);
            alone.binders = self.binders.clone();
            alone.domain = self.domain;
            if !alone
                .clause(node)
                .is_err_and(|failure| failure.over_the_count())
            {
                continue;
            }
            return Ok(match form {
                RelationForm::Truth { .. } => Oversized::Truth,
                _ => Oversized::Value,
            });
        }
        // A relation that is one conjunct was refused as a whole above.
        Ok(if conjoined {
            Oversized::Conjunction(place)
        } else {
            Oversized::Value
        })
    }

    /// The relation at `node`, or the one it stands for where it is a
    /// definition's name alone.
    fn named_relation(&self, mut node: NodeId) -> Formation<NodeId> {
        while let RelationForm::Affine(expression) = self.tree().relation_form(node)?
            && let Some(place) = self.tree().sole_place(expression)?
            && let &[pbase] = self.tree().children(place)?
            && let Ok(Name::Define(relation)) = self.env.name(place, pbase)
            && self.tree().production(relation)? == Production::Relation
        {
            node = relation;
        }
        Ok(node)
    }

    /// `left operator right`, the comparison written at `node`.
    fn comparison_parts(
        &mut self,
        node: NodeId,
        left: NodeId,
        operator: NodeId,
        right: NodeId,
    ) -> Formation<Vec<Part>> {
        let written = self.written(operator)?;
        let left = self.expression(left)?;
        let right = self.expression(right)?;
        self.count(node)?;
        if (self.binder.is_some() || self.in_range_relation)
            && self.defines.is_empty()
            && let (Value::Integer(a, _), Value::Integer(b, _)) = (&left, &right)
        {
            self.written_bound = Some(bound(a, written, b));
        }
        self.compared(node, left, written, right)
    }

    fn written(&self, operator: NodeId) -> Formation<Written> {
        let [token] = self.tree().direct_token_indices(operator)? else {
            return Err(SyntaxViewFailure::InvalidCanonicalTree.into());
        };
        Ok(match self.tree().token_bytes(*token)? {
            b"==" => Written::Equal,
            b"!=" => Written::NotEqual,
            b"<" => Written::Less,
            b"<=" => Written::LessEqual,
            b">" => Written::Greater,
            b">=" => Written::GreaterEqual,
            _ => return Err(SyntaxViewFailure::InvalidCanonicalTree.into()),
        })
    }

    /// A plain relation joins the parts of a value equality into one.
    fn joined(&self, parts: Vec<Part>) -> Relation<Read> {
        let mut relations = parts.into_iter().map(Part::whole).collect::<Vec<_>>();
        if relations.len() == 1 {
            relations.pop().expect("one relation")
        } else {
            Relation::And(relations)
        }
    }

    /// The relation written at `node`.
    fn clause(&mut self, node: NodeId) -> Formation<Relation<Read>> {
        // Only a bare expression states the relation its own value is; every
        // other form states one of its own.
        let at = match self.tree().relation_form(node)? {
            RelationForm::Affine(expression) => expression,
            _ => node,
        };
        let value = self.relation_value(node)?;
        self.stated(at, value)
    }

    /// The value the relation written at `node` has where a definition names
    /// it [REL-1]: that of its one expression, or a truth value.
    fn relation_value(&mut self, node: NodeId) -> Formation<Value> {
        let relation = match self.tree().relation_form(node)? {
            RelationForm::Affine(expression) => return self.expression(expression),
            RelationForm::Domain {
                left,
                operator,
                right,
            } => {
                let operands = vec![self.expression(left)?, self.expression(right)?];
                return self.infix_applied(node, operator, &[left, right], operands);
            }
            RelationForm::Comparison {
                left,
                operator,
                right,
            } => {
                let parts = self.comparison_parts(node, left, operator, right)?;
                self.joined(parts)
            }
            RelationForm::Unchanged(selection) => self.unchanged(node, selection)?,
            RelationForm::Variant {
                operand,
                named,
                negated,
            } => {
                let value = self.expression(operand)?;
                self.count(node)?;
                self.variant_relation(node, value, named, negated)?.0
            }
            RelationForm::Truth {
                operation,
                operands,
            } => {
                let count = operation.operand_count();
                if operands.len() != count {
                    let node = operands.get(count).copied().or(Some(node));
                    return Err(Failure {
                        node,
                        kind: FailureKind::Untyped(None),
                    });
                }
                let formed = operands
                    .iter()
                    .map(|operand| self.clause(*operand))
                    .collect::<Formation<Vec<_>>>();
                // An operand's comparison is not the relation's.
                self.written_bound = None;
                let formed = formed?;
                self.count(node)?;
                connected(node, operation, formed)?
            }
        };
        Ok(Value::Relation(relation))
    }

    /// The relation the form at `node` states as a clause or as a truth
    /// row's operand. A `Bool` value states none: a relation names its variant
    /// with `is` [REL-1].
    fn stated(&mut self, node: NodeId, value: Value) -> Formation<Relation<Read>> {
        if matches!(value, Value::Place(_, CheckedType::Bool)) {
            return Err(Failure::refused(node, Refusal::BareTruth));
        }
        self.truth(node, value)
    }

    /// A Bool value as the relation that holds where it is `True`: one formed
    /// as a relation, or a read of its tag.
    fn truth(&mut self, node: NodeId, value: Value) -> Formation<Relation<Read>> {
        match value {
            Value::Relation(relation) => Ok(relation),
            Value::Place(read, CheckedType::Bool) => {
                let tag = projected(read, Step::Tag);
                Ok(compare(&Sum::term(tag), Written::Equal, &true_tag()))
            }
            _ => Err(Failure::refused(node, Refusal::NotARelation)),
        }
    }

    /// `P unchanged`: the whole selection's read at the exit equals the one
    /// at the entry. A selection with no second version, such as a value
    /// that is no read or a read the place gives one version, fails
    /// [REL-5] condition 2.
    fn unchanged(&mut self, node: NodeId, expression: NodeId) -> Formation<Relation<Read>> {
        let place = self.tree().sole_place(expression)?;
        let Some(place) = place else {
            return Err(Failure::refused(node, Refusal::NoTwoVersions));
        };
        self.count(node)?;
        let exit = match self.place(place, &[], false)? {
            Value::Place(read, _) => read,
            Value::Integer(sum, _) => match sum.as_single_term() {
                Some(read) => read,
                None => return Err(Failure::refused(node, Refusal::NoTwoVersions)),
            },
            Value::Relation(_) => return Err(Failure::refused(node, Refusal::NoTwoVersions)),
        };
        let version = self
            .env
            .version(&exit.root, true)
            .ok_or_else(|| Failure::refused(node, Refusal::NoTwoVersions))?;
        let exit = projected(exit, Step::WholeSelection);
        let mut entry = exit.clone();
        entry.version = version;
        Ok(compare(&Sum::term(exit), Written::Equal, &Sum::term(entry)))
    }

    fn range_clause(&mut self, clause: NodeId) -> Formation<RangeClause<Read>> {
        let outer = self.domain;
        self.domain = DomainSide::HoldsWhereDefined;
        let formed = self.range_clause_body(clause);
        self.domain = outer;
        formed
    }

    fn range_clause_body(&mut self, clause: NodeId) -> Formation<RangeClause<Read>> {
        let mut binders = Vec::new();
        let mut endpoints = Vec::new();
        for binder in self.tree().children_with(clause, Production::RangeBinder)? {
            let [start, end] = self.tree().range_ends(binder)?;
            // A binder's endpoints see the binders before it, never itself.
            let (start, ty) = self.endpoint(start, binders.len(), &mut endpoints)?;
            let (end, _) = self.endpoint(end, binders.len(), &mut endpoints)?;
            let declaration = self
                .env
                .binder_declaration(binder)
                .ok_or(SyntaxViewFailure::InvalidCanonicalTree)?;
            let position = u32::try_from(binders.len()).map_err(|_| Failure::malformed(binder))?;
            // The binder ranges over values of its endpoints' type.
            self.binders.insert(declaration, (position, ty));
            binders.push((start.linear(), end.linear()));
        }
        // [REL-5] condition 5: one or two bound variables.
        if binders.len() > 2 {
            return Err(Failure::refused(clause, Refusal::ManyBinders));
        }
        let colon = self
            .tree()
            .direct_token_with(clause, TerminalPredicate::Fixed(FixedTerminal::Colon))?
            .ok_or(SyntaxViewFailure::InvalidCanonicalTree)?;
        let colon_start = usize::try_from(
            self.tree()
                .token_subcoordinate(colon, 0, 1)?
                .start()
                .value(),
        )
        .map_err(|_| Failure::malformed(clause))?;
        let mut guards = Vec::new();
        let mut conclusions = Vec::new();
        let mut guard_reads = Vec::new();
        let mut conclusion_reads = Vec::new();
        let mut written = BTreeMap::new();
        let mut guarded = Variants::default();
        let mut concluded = Vec::new();
        for relation in self.tree().range_relations(clause)? {
            let is_guard = self.tree().byte_range(relation)?.0 < colon_start;
            let (formed, variants) = self.range_relation(relation, is_guard)?;
            if let Some(bound) = self.written_bound.take() {
                let part = if is_guard {
                    RangePart::Guard(guards.len())
                } else {
                    RangePart::Conclusion(conclusions.len())
                };
                written.insert(part, bound);
            }
            if is_guard {
                guard_reads.append(&mut self.range_reads);
                guards.extend(formed);
                guarded.extend(variants);
            } else {
                conclusion_reads.extend(std::iter::repeat_n(
                    std::mem::take(&mut self.range_reads),
                    formed.len(),
                ));
                conclusions.extend(formed);
                concluded.push((relation, variants));
            }
        }
        // [REL-5] condition 5: a conclusion requires the variants its own
        // reads and its guards' reads select and each guard `e is V`, and
        // excludes each guard `e is not V`; none requires two variants at
        // one key or one its guards exclude.
        for (relation, variants) in concluded {
            let mut required = guarded.clone();
            required.extend(variants);
            if required.conflict() {
                return Err(Failure::refused(relation, Refusal::ConflictingVariants));
            }
        }
        Ok(RangeClause {
            binders,
            endpoints,
            path_reads: Vec::new(),
            guards,
            conclusions,
            written: written.into(),
            guard_reads,
            conclusion_reads,
        })
    }

    /// Keep each endpoint separate, even when both simplify to the
    /// same constant. A definition expands inside this capture [REL-1].
    fn endpoint(
        &mut self,
        node: NodeId,
        scope: usize,
        endpoints: &mut Vec<Endpoint<Read>>,
    ) -> Formation<(Sum<Read>, CheckedType)> {
        self.count_afresh();
        self.defined.clear();
        self.read_checks = Some(Vec::new());
        let value = match self.tree().production(node)? {
            Production::Atom => self.atom(node),
            _ => self.expression(node),
        };
        if value.as_ref().is_err_and(Failure::over_the_count) {
            self.oversized = Some(Oversized::Value);
        }
        let value = value?;
        let checks = self
            .read_checks
            .take()
            .expect("an endpoint cannot contain a range clause");
        let reads = std::mem::take(&mut self.range_reads);
        if !reads.is_empty() {
            endpoints.push(Endpoint {
                scope,
                reads,
                checks,
            });
        }
        self.integer_value(node, value)
    }

    /// One guard or conclusion of a range clause, a comparison's value
    /// equality yielding one conclusion per part [REL-1], and the variants
    /// it requires and excludes.
    fn range_relation(
        &mut self,
        node: NodeId,
        is_guard: bool,
    ) -> Formation<(Vec<Relation<Read>>, Variants)> {
        self.count_afresh();
        self.defined.clear();
        self.in_range_relation = true;
        self.variants = Variants::default();
        let place = if is_guard {
            Conjoined::Guard
        } else {
            Conjoined::Conclusion
        };
        let formed = self.range_relation_parts(node, is_guard);
        let formed = self.sized(formed, node, place);
        self.in_range_relation = false;
        let variants = std::mem::take(&mut self.variants);
        Ok((formed?, variants))
    }

    fn range_relation_parts(
        &mut self,
        node: NodeId,
        is_guard: bool,
    ) -> Formation<Vec<Relation<Read>>> {
        match self.tree().relation_form(node)? {
            RelationForm::Variant {
                operand,
                named,
                negated,
            } => {
                let value = self.expression(operand)?;
                self.count(node)?;
                let (relation, key, number) = self.variant_relation(node, value, named, negated)?;
                if is_guard {
                    if negated {
                        self.variants.exclude(key, number);
                    } else {
                        self.variants.require(key, number);
                    }
                }
                Ok(vec![relation])
            }
            RelationForm::Comparison {
                left,
                operator,
                right,
            } => {
                let parts = self.comparison_parts(node, left, operator, right)?;
                if is_guard {
                    // A guard is one condition: its parts hold together.
                    return Ok(vec![self.joined(parts)]);
                }
                Ok(parts.into_iter().map(|part| part.relation).collect())
            }
            RelationForm::Affine(_)
            | RelationForm::Domain { .. }
            | RelationForm::Unchanged(_)
            | RelationForm::Truth { .. } => Ok(vec![self.clause(node)?]),
        }
    }

    /// `e is V` or `e is not V`, with the read of `e` and V's number. Its
    /// operand is a read whose type has variants, V one of them [REL-5]
    /// condition 2.
    fn variant_relation(
        &mut self,
        node: NodeId,
        value: Value,
        variant: NodeId,
        negated: bool,
    ) -> Formation<(Relation<Read>, Read, u32)> {
        let (read, ty) = match value {
            Value::Place(read, ty) => (read, ty),
            _ => return Err(Failure::refused(node, Refusal::NotAVariant)),
        };
        let number = self
            .env
            .variant(ty, variant)
            .map_err(|answer| Failure::unanswered(node, answer))?;
        let tag = projected(read.clone(), Step::Tag);
        let relation = compare(
            &Sum::term(tag),
            if negated {
                Written::NotEqual
            } else {
                Written::Equal
            },
            &Sum::constant(Num::from(i128::from(number))),
        );
        Ok((relation, read, number))
    }

    /// `left written right`: an integer comparison, or a value equality's
    /// parts.
    fn compared(
        &mut self,
        node: NodeId,
        left: Value,
        written: Written,
        right: Value,
    ) -> Formation<Vec<Part>> {
        match (left, right) {
            (Value::Integer(left, _), Value::Integer(right, _)) => Ok(vec![Part {
                relation: compare(&left, written, &right),
                guards: Vec::new(),
            }]),
            (left, right) => {
                // Value equality and its complement are the relations
                // between non-integer values [OP-16]; a comparison orders
                // affine integer expressions alone [REL-1].
                if !matches!(written, Written::Equal | Written::NotEqual) {
                    return Err(Failure::refused(node, Refusal::NotAnInteger));
                }
                let parts = match (&left, &right) {
                    (Value::Relation(_), _) | (_, Value::Relation(_)) => {
                        return Err(Failure::refused(node, Refusal::RelationAsValue));
                    }
                    (Value::Place(_, ty), _) | (_, Value::Place(_, ty)) => {
                        let ty = *ty;
                        // At a concrete instance only `==` is a value
                        // equality between two values of a type parameter
                        // that is no integer there [REL-3].
                        if self.in_range_relation
                            && written == Written::NotEqual
                            && self.env.argument(ty)
                        {
                            return Err(Failure::refused(node, Refusal::NotAnInteger));
                        }
                        self.equality(node, left, right, ty)?
                    }
                    // Two integers compared above.
                    _ => return Err(Failure::malformed(node)),
                };
                if written == Written::Equal {
                    return Ok(parts);
                }
                // `!=` is the exact complement of the whole equality, one
                // relation however many parts it has. A payload part's reads
                // are inside it, so the relation holds or not whatever variant
                // either value holds, and says of neither which.
                Ok(vec![Part {
                    relation: Relation::Not(Box::new(self.joined(parts))),
                    guards: Vec::new(),
                }])
            }
        }
    }

    /// The parts of `left == right` at type `ty`.
    fn equality(
        &self,
        node: NodeId,
        left: Value,
        right: Value,
        ty: CheckedType,
    ) -> Formation<Vec<Part>> {
        if matches!(self.env.parts(ty), Parts::Integer) {
            return Ok(vec![Part {
                relation: compare(
                    &self.integer_of(node, left)?,
                    Written::Equal,
                    &self.integer_of(node, right)?,
                ),
                guards: Vec::new(),
            }]);
        }
        let (left, right) = (
            self.place_read(node, &left)?,
            self.place_read(node, &right)?,
        );
        equality_parts(&left, &right, ty, &|ty| self.env.parts(ty))
            .map_err(|NoEquality| Failure::refused(node, Refusal::NotAnEqualityType))
    }

    /// An integer part of a value equality's side; a truth value there
    /// leaves the two sides of different types.
    fn integer_of(&self, node: NodeId, value: Value) -> Formation<Sum<Read>> {
        match value {
            Value::Integer(sum, _) => Ok(sum),
            Value::Place(read, _) => Ok(Sum::term(read)),
            Value::Relation(_) => Err(Failure::refused(node, Refusal::NotAnEqualityType)),
        }
    }

    /// The read of a non-integer side of a value equality; a side of
    /// another kind is of another type.
    fn place_read(&self, node: NodeId, value: &Value) -> Formation<Read> {
        match value {
            Value::Place(read, _) => Ok(read.clone()),
            _ => Err(Failure::refused(node, Refusal::NotAnEqualityType)),
        }
    }

    /// An `affine_expr`.
    fn expression(&mut self, node: NodeId) -> Formation<Value> {
        let children = self.tree().children(node)?.to_vec();
        let Some((&first, rest)) = children.split_first() else {
            return Err(SyntaxViewFailure::InvalidCanonicalTree.into());
        };
        let first = self.term(first)?;
        if rest.is_empty() {
            return Ok(first);
        }
        if rest.len() % 2 != 0 {
            return Err(SyntaxViewFailure::InvalidCanonicalTree.into());
        }
        let (mut sum, ty) = self.integer_value(node, first)?;
        for pair in rest.chunks(2) {
            let [token] = self.tree().direct_token_indices(pair[0])? else {
                return Err(SyntaxViewFailure::InvalidCanonicalTree.into());
            };
            let sign = match self.tree().token_bytes(*token)? {
                b"+" => Num::ONE,
                b"-" => Num::from(-1_i128),
                _ => return Err(SyntaxViewFailure::InvalidCanonicalTree.into()),
            };
            let term = self.term(pair[1])?;
            let (term, _) = self.integer_value(pair[1], term)?;
            self.count(node)?;
            sum = self.added(sum, &term, &sign, ty);
        }
        Ok(Value::Integer(sum, ty))
    }

    /// `left + sign * right` at the type `ty`.
    fn added(
        &self,
        mut left: Sum<Read>,
        right: &Sum<Read>,
        sign: &Num,
        ty: CheckedType,
    ) -> Sum<Read> {
        if self.in_operand {
            let family = if sign.is_negative() { "-" } else { "+" };
            return applied_row(family, vec![ty], &[&left, right]);
        }
        left.add_scaled(right, sign);
        left
    }

    /// `left * right` at `node`, of the type `ty` [REL-2]: a factor that is a
    /// constant scales the other. A constant expression that names a const
    /// generic this instance does not fix is a constant [MSR-6] whose value
    /// no integer states, so a product by it is one term, which
    /// [`super::super::state::State::product`] reads. A product of two factors
    /// neither of which is a constant expression fails [REL-5] condition 1.
    /// An operand's was admitted when the relation's own value was formed,
    /// where a constant a `define` computes is still one.
    fn multiplied(
        &mut self,
        node: NodeId,
        left: &Sum<Read>,
        right: &Sum<Read>,
        ty: CheckedType,
    ) -> Formation<Sum<Read>> {
        if self.in_operand {
            return Ok(applied_row("*", vec![ty], &[left, right]));
        }
        match (left.as_constant(), right.as_constant()) {
            (Some(scale), _) => Ok(right.scaled(scale)),
            (_, Some(scale)) => Ok(left.scaled(scale)),
            (None, None)
                if left.names_only_const_generics() || right.names_only_const_generics() =>
            {
                #[cfg(test)]
                tallies::add(Tally::Application);
                let product = Shared::new(Application {
                    row: SelectedRow::product(),
                    operands: vec![left.linear(), right.linear()],
                });
                self.applications
                    .insert(product.address(), (product.clone(), node));
                Ok(Sum::term(computed(Root::Apply(product))))
            }
            (None, None) => Err(Failure::refused(node, Refusal::Product)),
        }
    }

    fn integer_value(&self, node: NodeId, value: Value) -> Formation<(Sum<Read>, CheckedType)> {
        match value {
            Value::Integer(sum, ty) => Ok((sum, ty)),
            _ => Err(Failure::refused(node, Refusal::NotAnInteger)),
        }
    }

    /// An `affine_term`: one factor, or a product whose one factor is a
    /// constant.
    fn term(&mut self, node: NodeId) -> Formation<Value> {
        let factors = self.tree().children_with(node, Production::AffineFactor)?;
        match factors.as_slice() {
            [factor] => self.factor(*factor),
            [left, right] => {
                let left = self.factor(*left)?;
                let (left, ty) = self.integer_value(node, left)?;
                let right = self.factor(*right)?;
                let (right, _) = self.integer_value(node, right)?;
                self.count(node)?;
                Ok(Value::Integer(
                    self.multiplied(node, &left, &right, ty)?,
                    ty,
                ))
            }
            _ => Err(SyntaxViewFailure::InvalidCanonicalTree.into()),
        }
    }

    fn factor(&mut self, node: NodeId) -> Formation<Value> {
        if let Some(nested) = self.tree().first_child_with(node, Production::AffineExpr)? {
            return self.expression(nested);
        }
        if let Some(atom) = self.tree().first_child_with(node, Production::Atom)? {
            return self.atom(atom);
        }
        if let Some(call) = self.tree().first_child_with(node, Production::Call)? {
            return self.call(call);
        }
        Err(SyntaxViewFailure::InvalidCanonicalTree.into())
    }

    fn integer_atom(&mut self, node: NodeId) -> Formation<Sum<Read>> {
        let value = self.atom(node)?;
        Ok(self.integer_value(node, value)?.0)
    }

    fn atom(&mut self, node: NodeId) -> Formation<Value> {
        if let Some(literal) = self
            .tree()
            .direct_token_with(node, TerminalPredicate::Literal)?
        {
            self.count(node)?;
            return match self
                .env
                .literal(node, literal)
                .map_err(|answer| Failure::unanswered(node, answer))?
            {
                Literal::Integer(value, ty) => {
                    Ok(Value::Integer(Sum::constant(Num::from(value)), ty))
                }
                Literal::Float(ty, bits) => Ok(Value::Place(
                    computed(Root::Float { ty, bits }),
                    CheckedType::Float(ty),
                )),
            };
        }
        // A relation moves and borrows nothing [REL-2].
        if self.tree().has_fixed(node, FixedTerminal::Move)? {
            return Err(Failure::refused(node, Refusal::NotAValue));
        }
        let Some(place) = self.tree().first_child_with(node, Production::Place)? else {
            return Err(Failure::refused(node, Refusal::NotAValue));
        };
        self.place(place, &[], false)
    }

    /// A call: its operands, formed first, select the row it applies.
    fn call(&mut self, node: NodeId) -> Formation<Value> {
        let atoms = match self.tree().first_child_with(node, Production::AtomList)? {
            Some(list) => self.tree().children_with(list, Production::Atom)?,
            None => Vec::new(),
        };
        let mut operands = Vec::with_capacity(atoms.len());
        for atom in &atoms {
            operands.push(self.atom(*atom)?);
        }
        let types = operands.iter().map(Value::ty).collect::<Vec<_>>();
        let form = self.env.call(node, &types);
        let form = self.selected(node, &atoms, form)?;
        let operands = self.row_operands(&form, &atoms, operands)?;
        self.applied(node, form, &atoms, operands)
    }

    /// An infix operation's value over its formed operands, written at
    /// `written`.
    fn infix_applied(
        &mut self,
        node: NodeId,
        operator: NodeId,
        written: &[NodeId],
        operands: Vec<Value>,
    ) -> Formation<Value> {
        let types = operands.iter().map(Value::ty).collect::<Vec<_>>();
        let form = self.env.infix(operator, &types);
        let form = self.selected(node, written, form)?;
        // The grammar of a relation writes no infix operator but the exact
        // arithmetic, the comparisons and the domain queries [REL-1].
        if matches!(form, CallForm::Apply { .. }) {
            return Err(Failure::refused(node, Refusal::NotAValue));
        }
        let operands = self.row_operands(&form, written, operands)?;
        self.applied(node, form, written, operands)
    }

    /// The form the operation at `node` over the operands `written` has, by
    /// the environment's answer. A row's operand that is a range binder or an
    /// affine expression over one is refused, whichever type a row of the
    /// family takes there: it has none [REL-3].
    fn selected(
        &self,
        node: NodeId,
        written: &[NodeId],
        answer: Result<CallForm, Unanswered>,
    ) -> Formation<CallForm> {
        if !matches!(
            answer,
            Ok(CallForm::Connective(_)) | Err(Unanswered::Refused(_))
        ) {
            for operand in written {
                if self.is_over_binder(*operand)? {
                    return Err(Failure::refused(*operand, Refusal::BinderOperand));
                }
            }
        }
        answer.map_err(|answer| Failure::unselected(node, written, answer))
    }

    /// Whether the value written at `node` is a range binder or an affine
    /// expression with one among its terms.
    fn is_over_binder(&self, node: NodeId) -> Formation<bool> {
        if self.binders.is_empty() {
            return Ok(false);
        }
        Ok(match self.tree().production(node)? {
            Production::Place => {
                let base = self.tree().first_child_with(node, Production::Pbase)?;
                base.and_then(|base| self.env.used_declaration(base))
                    .is_some_and(|declaration| self.binders.contains_key(&declaration))
            }
            Production::AffineExpr
            | Production::AffineTerm
            | Production::AffineFactor
            | Production::Atom => {
                for child in self.tree().children(node)? {
                    if self.is_over_binder(*child)? {
                        return Ok(true);
                    }
                }
                false
            }
            _ => false,
        })
    }

    /// The operands `form` takes: `operands`, or for a row's application, a
    /// float's conversion within its type among them, the values of the atoms
    /// `written` as operands. What their formation owes and selects was
    /// recorded, and their nodes counted, when `operands` were formed; only the
    /// texts of their reads are kept again, an operand's being its own.
    fn row_operands(
        &mut self,
        form: &CallForm,
        written: &[NodeId],
        operands: Vec<Value>,
    ) -> Formation<Vec<Value>> {
        let applies = match form {
            CallForm::Apply { .. } => true,
            CallForm::Widening(_) => !operands
                .iter()
                .all(|operand| matches!(operand, Value::Integer(..))),
            CallForm::Domain(_) | CallForm::Connective(_) => false,
        };
        if self.in_operand || !applies {
            return Ok(operands);
        }
        let range_reads = std::mem::take(&mut self.range_reads);
        let read_checks = std::mem::take(&mut self.read_checks);
        let variants = std::mem::take(&mut self.variants);
        let subscripts = std::mem::take(&mut self.subscripts);
        let payloads = std::mem::take(&mut self.payloads);
        let nodes = self.nodes.take();
        self.in_operand = true;
        let formed = written.iter().map(|atom| self.atom(*atom)).collect();
        self.in_operand = false;
        self.range_reads = range_reads;
        self.read_checks = read_checks;
        self.variants = variants;
        self.subscripts = subscripts;
        self.payloads = payloads;
        self.nodes = nodes;
        formed
    }

    /// The value `form` denotes over `operands`, written at `written`.
    fn applied(
        &mut self,
        node: NodeId,
        form: CallForm,
        written: &[NodeId],
        operands: Vec<Value>,
    ) -> Formation<Value> {
        self.count(node)?;
        match form {
            CallForm::Widening(ty) => match <[Value; 1]>::try_from(operands) {
                Ok([Value::Integer(sum, _)]) if !self.in_operand => Ok(Value::Integer(sum, ty)),
                Ok([operand]) => {
                    let row = SelectedRow {
                        family: "cvt",
                        types: vec![operand.ty(), ty],
                    };
                    self.application(node, row, vec![operand], ty)
                }
                Err(_) => Err(Failure::malformed(node)),
            },
            CallForm::Domain(row) => {
                Ok(Value::Relation(Relation::Atom(Atom::Domain(DomainAtom {
                    row,
                    operands: self.operands(node, operands)?,
                    positive: true,
                }))))
            }
            CallForm::Apply { row, result } => self.application(node, row, operands, result),
            CallForm::Connective(connective) => {
                let mut formed = Vec::with_capacity(operands.len());
                for (operand, at) in operands.into_iter().zip(written) {
                    formed.push(self.stated(*at, operand)?);
                }
                let relation = connected(node, connective, formed)?;
                Ok(Value::Relation(relation))
            }
        }
    }

    /// The result, of type `result`, of `row` applied at `node` to `operands`.
    fn application(
        &mut self,
        node: NodeId,
        row: SelectedRow,
        operands: Vec<Value>,
        result: CheckedType,
    ) -> Formation<Value> {
        #[cfg(test)]
        tallies::add(Tally::Application);
        let application = Shared::new(Application {
            row,
            operands: self.operands(node, operands)?,
        });
        self.applications
            .insert(application.address(), (application.clone(), node));
        let read = computed(Root::Apply(application));
        Ok(match self.env.parts(result) {
            Parts::Integer => Value::Integer(Sum::term(read), result),
            _ => Value::Place(read, result),
        })
    }

    fn operands(&self, node: NodeId, operands: Vec<Value>) -> Formation<Vec<Linear<Read>>> {
        operands
            .into_iter()
            .map(|operand| self.operand(node, operand))
            .collect()
    }

    /// A domain atom's operand: an affine integer sum, or a non-integer
    /// value as the one term of its read.
    fn operand(&self, node: NodeId, value: Value) -> Formation<Linear<Read>> {
        match value {
            Value::Integer(sum, _) => Ok(sum.linear()),
            Value::Place(read, _) => Ok(Linear::term(read)),
            // A truth value is no operand of a row [REL-2].
            Value::Relation(_) => Err(Failure::refused(node, Refusal::NotAValue)),
        }
    }

    /// A `place`, followed by `following` suffixes a `define` written with
    /// suffixes adds after its own expression.
    fn place(&mut self, place: NodeId, following: &[NodeId], at_entry: bool) -> Formation<Value> {
        let pbase = self
            .tree()
            .first_child_with(place, Production::Pbase)?
            .ok_or(SyntaxViewFailure::InvalidCanonicalTree)?;
        let entry = at_entry || self.tree().has_fixed(pbase, FixedTerminal::Entry)?;
        let mut suffixes = self.tree().children_with(place, Production::Psuffix)?;
        suffixes.extend_from_slice(following);
        if entry {
            self.count(pbase)?;
        }
        // A version the environment does not give: an entry version has two
        // versions to choose from or none [REL-5] condition 2, refused at the
        // entry former, and any other read begins at a root the place does
        // not admit.
        let (unbound, at) = if entry {
            (Refusal::NoTwoVersions, pbase)
        } else {
            (Refusal::UnboundRoot, place)
        };
        if let Some(declaration) = self.env.used_declaration(pbase)
            && let Some(&(position, ty)) = self.binders.get(&declaration)
        {
            self.count(pbase)?;
            // A bound variable is an integer with one version.
            if entry {
                return Err(Failure::refused(pbase, Refusal::NoTwoVersions));
            }
            if !suffixes.is_empty() {
                return Err(Failure::refused(place, Refusal::NoSuchStep));
            }
            let read = Read {
                root: Root::Bound(position),
                steps: Vec::new(),
                version: Version::AtPoint,
                domain: self.domain,
            };
            return Ok(Value::Integer(Sum::term(read), ty));
        }
        if let Some(read) = self.env.pending_read(pbase) {
            return Err(Failure {
                node: Some(pbase),
                kind: FailureKind::Pending(Box::new(read)),
            });
        }
        match self
            .env
            .name(place, pbase)
            .map_err(|answer| Failure::unanswered(place, answer))?
        {
            Name::Integer { value, ty } => {
                self.count(pbase)?;
                if !suffixes.is_empty() {
                    return Err(Failure::refused(place, Refusal::NoSuchStep));
                }
                let mut sum = Sum::constant(value.constant.clone());
                for (root, coefficient) in &value.terms {
                    self.binder_read |= self.binder.as_ref() == Some(root);
                    let version = self
                        .env
                        .version(root, entry)
                        .ok_or_else(|| Failure::refused(at, unbound))?;
                    let read = Read {
                        root: root.clone(),
                        steps: Vec::new(),
                        version,
                        domain: self.domain,
                    };
                    sum.add_term(read, coefficient);
                }
                let value = Value::Integer(sum, CheckedType::Integer(ty));
                if !entry {
                    self.note_read(place, following, &value)?;
                }
                let text = match &value {
                    Value::Integer(sum, _) => match (
                        sum.as_constant(),
                        sum.as_single_term().map(|read| read.root),
                    ) {
                        (Some(constant), _) => Some(format!("{constant}_{}", ty.name())),
                        (None, Some(Root::ConstGeneric(declaration, _))) => {
                            self.env.const_generic_name(declaration)
                        }
                        _ => None,
                    },
                    _ => None,
                };
                self.note_name(pbase, Meaning::Constant(text))?;
                Ok(value)
            }
            Name::Define(expression) => {
                let text = self.tree().source_spelling(expression)?;
                self.note_name(pbase, Meaning::Define(text))?;
                if self.defines.contains(&expression) {
                    return Err(SyntaxViewFailure::InvalidCanonicalTree.into());
                }
                let named = (expression, suffixes, self.in_operand, entry);
                if let Some((value, nodes)) = self.defined.get(&named) {
                    let (value, nodes) = (value.clone(), *nodes);
                    self.count_all(place, nodes)?;
                    return Ok(value);
                }
                let before = self.nodes;
                self.defines.push(expression);
                #[cfg(test)]
                tallies::add(Tally::Define);
                let value = self.define(expression, &named.1, entry);
                self.defines.pop();
                // The nodes a definition stands for are past the count where
                // the relation names it.
                let value = value.map_err(|mut failure| {
                    if failure.over_the_count() {
                        failure.node = Some(place);
                    }
                    // What has no value at entry is refused at the former.
                    if entry && matches!(failure.kind, FailureKind::Refused(Refusal::NoTwoVersions))
                    {
                        failure.node = Some(pbase);
                    }
                    failure
                })?;
                let nodes = self
                    .nodes
                    .zip(before)
                    .map_or(0, |(after, before)| after - before);
                self.defined.insert(named, (value.clone(), nodes));
                Ok(value)
            }
            Name::Value { root, selected } => {
                self.count(pbase)?;
                self.binder_read |= self.binder.as_ref() == Some(&root);
                let version = self
                    .env
                    .version(&root, entry)
                    .ok_or_else(|| Failure::refused(at, unbound))?;
                let read = Read {
                    root,
                    steps: Vec::new(),
                    version,
                    domain: self.domain,
                };
                let value = self.suffixes(place, pbase, read, selected, &suffixes)?;
                if !entry {
                    self.note_read(place, following, &value)?;
                }
                Ok(value)
            }
        }
    }

    /// Keeps the text of the place `place` where it is written whole and
    /// reads one value, with the content step a prelude clause leaves out,
    /// which a program writes; the suffixes of a `define`'s use, `following`, are
    /// written elsewhere.
    fn note_read(&mut self, place: NodeId, following: &[NodeId], value: &Value) -> Formation<()> {
        let unboxed_at = self.unboxed_at.take();
        let read = match value {
            Value::Integer(sum, _) => sum.as_single_term(),
            Value::Place(read, _) => Some(read.clone()),
            Value::Relation(_) => None,
        };
        if let Some(read) = read.filter(|_| following.is_empty())
            && !self.reads.iter().any(|(noted, _)| *noted == read)
        {
            let mut text = self.tree().source_spelling(place)?;
            if let Some(at) = unboxed_at {
                text.insert_str(at, ".inner");
            }
            self.reads.push((read, text));
        }
        Ok(())
    }

    /// Keeps the text of each operation whose result a term of `relation` is,
    /// or whose result's variant one is, as the clause or its `define`
    /// applies it.
    fn note_applications(&mut self, relation: &Relation<Read>) -> Formation<()> {
        let mut terms = Vec::new();
        relation_terms(relation, &mut terms);
        for read in terms {
            if let Root::Apply(application) = &read.root
                && matches!(read.steps.as_slice(), [] | [Step::Tag])
                && let Some((_, node)) = self.applications.get(&application.address())
            {
                let applied = Read {
                    steps: Vec::new(),
                    ..read.clone()
                };
                if self.reads.iter().any(|(noted, _)| *noted == applied) {
                    continue;
                }
                let text = self.env.tree().source_spelling(*node)?;
                self.reads.push((applied, text));
            }
        }
        Ok(())
    }

    /// Keeps what the name `pbase` stands for, where the name is one of the
    /// relation's own scope and no parameter's or result's.
    fn note_name(&mut self, pbase: NodeId, meaning: Meaning) -> Formation<()> {
        let name = self.tree().source_spelling(pbase)?;
        if !self.names.iter().any(|(noted, _)| *noted == name) {
            self.names.push((name, meaning));
        }
        Ok(())
    }

    /// A `define`'s expression, substituted where it is named. Steps written
    /// after a definition apply only to one that is a read [REL-2],
    /// and so does `entry`, an entry former written around the name [REL-1]:
    /// `entry(t)` is `entry(n)` where `t` is `n`.
    fn define(&mut self, expression: NodeId, suffixes: &[NodeId], entry: bool) -> Formation<Value> {
        if entry {
            let place = self.defined_place(expression)?;
            // Only a place, and one no former reads at entry already, stands
            // inside a former.
            let place =
                place.ok_or_else(|| Failure::refused(expression, Refusal::NoTwoVersions))?;
            if self
                .tree()
                .first_child_with(place, Production::Pbase)?
                .is_none_or(|pbase| {
                    self.tree()
                        .has_fixed(pbase, FixedTerminal::Entry)
                        .unwrap_or(true)
                })
            {
                return Err(Failure::refused(expression, Refusal::NoTwoVersions));
            }
            return self.place(place, suffixes, true);
        }
        match self.tree().production(expression)? {
            Production::AffineExpr => {
                if suffixes.is_empty() {
                    return self.expression(expression);
                }
                match self.tree().sole_place(expression)? {
                    Some(place) => self.place(place, suffixes, false),
                    None => Err(Failure::refused(expression, Refusal::NoSuchStep)),
                }
            }
            Production::Relation => match self.tree().relation_form(expression)? {
                RelationForm::Affine(value) => self.define(value, suffixes, false),
                _ if suffixes.is_empty() => self.relation_value(expression),
                _ => Err(Failure::refused(expression, Refusal::NoSuchStep)),
            },
            Production::Expr => {
                if let Some(tail) = self
                    .tree()
                    .first_child_with(expression, Production::InfixTail)?
                {
                    if !suffixes.is_empty() {
                        return Err(Failure::refused(expression, Refusal::NoSuchStep));
                    }
                    return self.infix(expression, tail);
                }
                let child = self.tree().only_child(expression)?;
                match self.tree().production(child)? {
                    Production::Atom => {
                        if suffixes.is_empty() {
                            return self.atom(child);
                        }
                        if self.tree().has_fixed(child, FixedTerminal::Move)? {
                            return Err(Failure::refused(expression, Refusal::NotAValue));
                        }
                        match self.tree().first_child_with(child, Production::Place)? {
                            Some(place) => self.place(place, suffixes, false),
                            None => Err(Failure::refused(expression, Refusal::NoSuchStep)),
                        }
                    }
                    Production::Call if suffixes.is_empty() => self.call(child),
                    Production::Call => Err(Failure::refused(expression, Refusal::NoSuchStep)),
                    _ => Err(Failure::refused(expression, Refusal::NotAValue)),
                }
            }
            _ => Err(Failure::refused(expression, Refusal::NotAValue)),
        }
    }

    /// The place a `define`'s expression is, where it is a single place.
    fn defined_place(&self, expression: NodeId) -> Formation<Option<NodeId>> {
        match self.tree().production(expression)? {
            Production::AffineExpr => return Ok(self.tree().sole_place(expression)?),
            Production::Relation => {
                return match self.tree().relation_form(expression)? {
                    RelationForm::Affine(value) => Ok(self.tree().sole_place(value)?),
                    _ => Ok(None),
                };
            }
            _ => {}
        }
        let [atom] = self.tree().children(expression)? else {
            return Ok(None);
        };
        if self.tree().production(*atom)? != Production::Atom
            || self.tree().has_fixed(*atom, FixedTerminal::Move)?
        {
            return Ok(None);
        }
        Ok(self.tree().first_child_with(*atom, Production::Place)?)
    }

    /// Whether the `define` expression `expression` is the place `at`, or
    /// names, through other definitions, the one that is.
    fn stands_for(&self, mut expression: NodeId, at: Option<NodeId>) -> Formation<bool> {
        while let Some(place) = self.defined_place(expression)? {
            if Some(place) == at {
                return Ok(true);
            }
            let Some(pbase) = self.tree().first_child_with(place, Production::Pbase)? else {
                break;
            };
            let Ok(Name::Define(named)) = self.env.name(place, pbase) else {
                break;
            };
            expression = named;
        }
        Ok(false)
    }

    /// `atom op atom` in a `define`'s expression.
    fn infix(&mut self, expression: NodeId, tail: NodeId) -> Formation<Value> {
        let left = self
            .tree()
            .first_child_with(expression, Production::Atom)?
            .ok_or(SyntaxViewFailure::InvalidCanonicalTree)?;
        let right = self
            .tree()
            .first_child_with(tail, Production::Atom)?
            .ok_or(SyntaxViewFailure::InvalidCanonicalTree)?;
        let written = [left, right];
        let left = self.atom(left)?;
        let right = self.atom(right)?;
        if let Some(compare) = self.tree().first_child_with(tail, Production::CompareOp)? {
            let operator = self.written(compare)?;
            self.count(expression)?;
            let parts = self.compared(expression, left, operator, right)?;
            return Ok(Value::Relation(self.joined(parts)));
        }
        let operator = self
            .tree()
            .first_child_with(tail, Production::InfixOp)?
            .ok_or(SyntaxViewFailure::InvalidCanonicalTree)?;
        let [token] = self.tree().direct_token_indices(operator)? else {
            return Err(SyntaxViewFailure::InvalidCanonicalTree.into());
        };
        // Exact `+`, `-` and `*` read as the affine expression the same
        // operands written inline form [REL-3].
        let sign = match self.tree().token_bytes(*token)? {
            b"+" => Some(Num::ONE),
            b"-" => Some(Num::from(-1_i128)),
            b"*" => None,
            _ => return self.infix_applied(expression, operator, &written, vec![left, right]),
        };
        let (left, ty) = self.integer_value(expression, left)?;
        let (right, _) = self.integer_value(expression, right)?;
        self.count(expression)?;
        let sum = match sign {
            Some(sign) => self.added(left, &right, &sign, ty),
            None => self.multiplied(expression, &left, &right, ty)?,
        };
        Ok(Value::Integer(sum, ty))
    }

    /// The value `read`'s written suffixes select.
    fn suffixes(
        &mut self,
        place: NodeId,
        pbase: NodeId,
        mut read: Read,
        mut selected: Selected,
        suffixes: &[NodeId],
    ) -> Formation<Value> {
        let mut position = 0;
        while position < suffixes.len() {
            let suffix = suffixes[position];
            let next = suffixes.get(position + 1).copied();
            let nodes = self.nodes;
            let offset = match self.tree().place_suffix(suffix)? {
                PlaceSuffix::Index { offset } => {
                    let sum = self.integer_atom(offset)?;
                    Some(sum.linear())
                }
                PlaceSuffix::Dereference | PlaceSuffix::Member(_) | PlaceSuffix::Range { .. } => {
                    None
                }
            };
            let step = self
                .env
                .step(selected, suffix, next)
                .map_err(|answer| Failure::unanswered(suffix, answer))?;
            self.count(suffix)?;
            match (step, offset) {
                (StepForm::Content(content), _) => {
                    // The same suffix applies again, to the content.
                    self.unboxed_at = Some(self.selected_text(pbase, &suffixes[..position])?.len());
                    read.steps.push(Step::Field(0));
                    selected = Selected::Value(content);
                    self.nodes = nodes;
                    continue;
                }
                (StepForm::Element(element), Some(offset)) => {
                    self.note_subscript(pbase, &suffixes[..position], suffix, &read, &offset)?;
                    read.steps.push(Step::Index(Shared::new(offset)));
                    selected = element;
                }
                (StepForm::Pages(element), None) => {
                    read.steps.push(Step::Pages);
                    selected = Selected::Pages(element);
                }
                (StepForm::Referent(referent), None) => {
                    read.steps.push(Step::Referent);
                    selected = referent;
                }
                (StepForm::Field(field, ty), None) => {
                    read.steps.push(Step::Field(field));
                    selected = Selected::Value(ty);
                }
                (StepForm::Payload { variant, field, ty }, None) => {
                    // A written payload selection in a range relation
                    // requires its variant of the value it selects from
                    // [REL-5] condition 5.
                    if self.in_range_relation {
                        self.variants.require(read.clone(), variant);
                    }
                    self.note_payload(pbase, &suffixes[..position], suffix, &read, variant)?;
                    read.steps.push(Step::Payload { variant, field });
                    selected = Selected::Value(ty);
                }
                (StepForm::Measure { measure, consumed }, None) => {
                    // A measure is a read's last step [REL-2].
                    if position + consumed != suffixes.len() {
                        return Err(Failure::refused(suffix, Refusal::NoSuchStep));
                    }
                    read.steps.push(Step::Measure(measure));
                    self.range_read(&read);
                    return Ok(Value::Integer(
                        Sum::term(read),
                        CheckedType::Integer(IntegerType::U64),
                    ));
                }
                _ => return Err(SyntaxViewFailure::InvalidCanonicalTree.into()),
            }
            if self.read_checks.is_some() {
                self.check_selection(pbase, &suffixes[..position], suffix, &read)?;
            }
            position += 1;
        }
        self.range_read(&read);
        match selected {
            Selected::Value(ty) => match self.env.parts(ty) {
                Parts::Integer => {
                    let held = self.const_field(&read);
                    Ok(Value::Integer(held.unwrap_or_else(|| Sum::term(read)), ty))
                }
                _ => Ok(Value::Place(read, ty)),
            },
            // [TYPE-7] a reference not followed by `^`, or a run read whole.
            Selected::Holder { range: false, .. } => {
                Err(Failure::preceded(place, ReadWhole::Reference))
            }
            Selected::Holder { range: true, .. } => {
                Err(Failure::preceded(place, ReadWhole::RangeReference))
            }
            Selected::Run(_) => Err(Failure::preceded(place, ReadWhole::Run)),
            Selected::Pages(_) => Err(Failure::preceded(place, ReadWhole::Pages)),
        }
    }

    /// The integer a read of a named const's field is [CONST-2], as a read of
    /// a named integer const is its value. A read below a subscript keeps
    /// its root: which element it is depends on the state.
    fn const_field(&self, read: &Read) -> Option<Sum<Read>> {
        let Root::Const(declaration) = read.root else {
            return None;
        };
        let fields = read
            .steps
            .iter()
            .map(|step| match step {
                Step::Field(field) => Some(*field),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        self.env
            .const_field(declaration, &fields)
            .map(Sum::constant)
    }

    /// Keeps the subscript `suffix` of `base`, once for a `define` named
    /// more than once.
    fn note_subscript(
        &mut self,
        pbase: NodeId,
        prefix: &[NodeId],
        suffix: NodeId,
        base: &Read,
        offset: &Linear<Read>,
    ) -> Formation<()> {
        let tree = self.tree();
        let PlaceSuffix::Index { offset: written } = tree.place_suffix(suffix)? else {
            return Err(SyntaxViewFailure::InvalidCanonicalTree.into());
        };
        let subscript = Subscript {
            node: tree.path(suffix)?.clone(),
            base: base.clone(),
            base_text: self.selected_text(pbase, prefix)?,
            offset: offset.clone(),
            offset_text: tree.source_spelling(written)?,
        };
        if !self.subscripts.contains(&subscript) {
            self.subscripts.push(subscript);
        }
        Ok(())
    }

    /// Keeps the payload selection `suffix` of `base`, as
    /// [`Self::note_subscript`] keeps a subscript.
    fn note_payload(
        &mut self,
        pbase: NodeId,
        prefix: &[NodeId],
        suffix: NodeId,
        base: &Read,
        variant: u32,
    ) -> Formation<()> {
        let node = self.tree().path(suffix)?.clone();
        if self
            .payloads
            .iter()
            .any(|payload| payload.node == node && payload.base == *base)
        {
            return Ok(());
        }
        self.payloads.push(PayloadRead {
            node,
            base: base.clone(),
            base_text: self.selected_text(pbase, prefix)?,
            variant,
            name: self.variant_name(suffix)?,
            after: self.subscripts.len(),
        });
        Ok(())
    }

    /// The variant the payload selection `suffix` names.
    fn variant_name(&self, suffix: NodeId) -> Formation<String> {
        let tree = self.tree();
        let PlaceSuffix::Member(member) = tree.place_suffix(suffix)? else {
            return Err(SyntaxViewFailure::InvalidCanonicalTree.into());
        };
        let token = member
            .variant
            .ok_or(SyntaxViewFailure::InvalidCanonicalTree)?;
        Ok(std::str::from_utf8(tree.token_bytes(token)?)
            .map_err(|_| SyntaxViewFailure::InvalidCanonicalTree)?
            .to_owned())
    }

    /// The text of the place `pbase` with the suffixes `prefix`.
    fn selected_text(&self, pbase: NodeId, prefix: &[NodeId]) -> Formation<String> {
        let mut text = self.tree().source_spelling(pbase)?;
        for &part in prefix {
            text.push_str(&self.tree().source_spelling(part)?);
        }
        Ok(text)
    }

    /// Record the domain atoms while their source names are available.
    /// A definition can contribute the base and its use further suffixes.
    fn check_selection(
        &mut self,
        pbase: NodeId,
        prefix: &[NodeId],
        suffix: NodeId,
        read: &Read,
    ) -> Formation<()> {
        let Some(step) = read
            .steps
            .last()
            .filter(|step| !step.conditions().is_empty())
        else {
            return Ok(());
        };
        let tree = self.tree();
        let base = self.selected_text(pbase, prefix)?;
        let name = match tree.place_suffix(suffix)? {
            PlaceSuffix::Index { offset } => tree.source_spelling(offset)?,
            PlaceSuffix::Member(_) => self.variant_name(suffix)?,
            _ => return Err(SyntaxViewFailure::InvalidCanonicalTree.into()),
        };
        let checks = self
            .read_checks
            .as_mut()
            .expect("collecting read obligations");
        for &condition in step.conditions() {
            let spelling = match condition {
                ReadCondition::Nonnegative => format!("0_u64 <= {name}"),
                ReadCondition::BelowLength => format!("{name} < {base}.len"),
                ReadCondition::HasVariant => format!("{base} is {name}"),
            };
            if !checks
                .iter()
                .any(|check| check.condition == condition && check.selection == *read)
            {
                checks.push(ReadCheck {
                    selection: read.clone(),
                    condition,
                    spelling,
                });
            }
        }
        Ok(())
    }

    /// Keep the whole path before arithmetic can cancel it. Prefixes
    /// supply definedness, but only the complete read selects a tuple.
    fn range_read(&mut self, read: &Read) {
        if (self.in_range_relation
            || self.domain == DomainSide::HoldsWhereDefined && self.read_checks.is_some())
            && read
                .steps
                .iter()
                .any(|step| matches!(step, Step::Index(_) | Step::Payload { .. }))
            && !self.range_reads.contains(read)
        {
            self.range_reads.push(read.clone());
        }
    }
}

/// The relation the truth operation `operation`, written at `node`, states
/// over the relations `formed`.
fn connected(
    node: NodeId,
    operation: TruthOperation,
    formed: Vec<Relation<Read>>,
) -> Formation<Relation<Read>> {
    Ok(match (operation, <[Relation<Read>; 2]>::try_from(formed)) {
        (TruthOperation::And, Ok(both)) => Relation::And(both.into()),
        (TruthOperation::Or, Ok(both)) => Relation::Or(both.into()),
        (TruthOperation::ExclusiveOr, Ok([left, right])) => Relation::xor(left, right),
        (TruthOperation::Not, Err(mut one)) if one.len() == 1 => {
            Relation::Not(Box::new(one.remove(0)))
        }
        _ => return Err(Failure::malformed(node)),
    })
}

/// The reads the atoms of `relation` are over, those below a read's
/// subscripts and operands left out.
fn relation_terms<'r>(relation: &'r Relation<Read>, terms: &mut Vec<&'r Read>) {
    match relation {
        Relation::True | Relation::False => {}
        Relation::Atom(Atom::Compare(compare)) => {
            terms.extend(compare.terms().iter().map(|(read, _)| read))
        }
        Relation::Atom(Atom::Domain(domain)) => {
            terms.extend(
                domain
                    .operands
                    .iter()
                    .flat_map(|operand| &operand.terms)
                    .map(|(read, _)| read),
            );
        }
        Relation::Atom(Atom::Whole(whole)) => {
            terms.extend(
                whole
                    .operands()
                    .iter()
                    .flat_map(|operand| &operand.terms)
                    .map(|(read, _)| read),
            );
        }
        Relation::Not(inner) => relation_terms(inner, terms),
        Relation::And(parts) | Relation::Or(parts) => {
            for part in parts {
                relation_terms(part, terms);
            }
        }
        Relation::Xor(sides) => {
            for side in sides.iter() {
                relation_terms(side, terms);
            }
        }
    }
}

/// The result of the row `family` of `types` applied to `operands`.
fn applied_row(
    family: &'static str,
    types: Vec<CheckedType>,
    operands: &[&Sum<Read>],
) -> Sum<Read> {
    #[cfg(test)]
    tallies::add(Tally::Application);
    Sum::term(computed(Root::Apply(Shared::new(Application {
        row: SelectedRow { family, types },
        operands: operands.iter().map(|operand| operand.linear()).collect(),
    }))))
}

impl Sum<Read> {
    /// Whether every term of the sum is a const generic the instance does not
    /// fix or a const expression over such, so that the sum is a constant expression [REL-2].
    fn names_only_const_generics(&self) -> bool {
        self.terms.keys().all(|read| {
            read.steps.is_empty()
                && match &read.root {
                    Root::ConstGeneric(..) | Root::DerivedConst(..) => true,
                    Root::Apply(application) => {
                        application.row.is_product()
                            && application
                                .operands
                                .iter()
                                .all(|side| side.sum().names_only_const_generics())
                    }
                    _ => false,
                }
        })
    }
}

/// The number of Bool's `True` [PRE-1].
fn true_tag() -> Sum<Read> {
    Sum::constant(Num::from(i128::from(truth_tag(true))))
}

/// The read of a computed value: it names no state, so it is read at the
/// point and is defined wherever its operands are.
pub(crate) const fn computed(root: Root) -> Read {
    Read {
        root,
        steps: Vec::new(),
        version: Version::AtPoint,
        domain: DomainSide::ProvedBefore,
    }
}

/// `read` with one more step.
fn projected(mut read: Read, step: Step) -> Read {
    read.steps.push(step);
    read
}

impl<K: Ord + Clone> Sum<K> {
    /// The one key of a sum that is exactly that key.
    fn as_single_term(&self) -> Option<K> {
        let mut terms = self.terms.iter();
        match (terms.next(), terms.next()) {
            (Some((key, coefficient)), None)
                if *coefficient == Num::ONE && self.constant.is_zero() =>
            {
                Some(key.clone())
            }
            _ => None,
        }
    }
}
