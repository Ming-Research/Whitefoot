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

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::syntax::NodeId;
use crate::syntax::terminal::{FixedTerminal, TerminalPredicate};
use crate::syntax::views::{PlaceSuffix, SyntaxView, SyntaxViewFailure};
use crate::{DeclarationId, NodePath, Production};

use super::super::super::model::{CheckedMeasure, CheckedType, FloatType, IntegerType};
use super::{
    Application, Atom, Bound, DomainAtom, DomainSide, Endpoint, Exact, Formed, FormationFailure, Limit, Linear,
    RangeClause, RangePart, Read, ReadCheck, ReadCondition, Refusal, Relation, Root, SelectedRow, Step, Sum, Version,
    Written, WrittenComparison, bound, compare,
};

/// The most parts one value equality expands into; a larger equality is a
/// compiler limit, as a final value outside `i128` is.
const MAX_EQUALITY_PARTS: usize = 4096;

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
    fn const_field(&self, declaration: DeclarationId, fields: &[u32]) -> Option<Exact>;
    /// The parts value equality compares in a value of `ty`, or
    /// [`Parts::Opaque`] where `ty` is not an equality type [OP-16].
    fn parts(&self, ty: CheckedType) -> Parts;
    /// The number of the variant `variant` names in `ty`.
    fn variant(&self, ty: CheckedType, variant: NodeId) -> Result<u32, Unanswered>;
    /// What a call in a relation denotes, over operands of the formed types
    /// `operands`: the row the active judgment selects from them [OP-2].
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
    /// A rule the draft defines before REL-5 rejects the form at this node
    /// [DIAG-4].
    Preceded(&'static str),
    /// A compiler limit, never a source verdict.
    Unsupported(Limit),
    /// The environment's own state broke an invariant: a compiler failure,
    /// never a source verdict.
    Malformed,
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
    Value { root: Root, selected: Selected },
    /// An integer the instance fixes: a named const's value, or a const
    /// generic's argument as an affine sum over the const generics it names.
    Integer { value: Sum<Root>, ty: IntegerType },
    /// A `define`, by the expression it abbreviates.
    Define(NodeId),
}

/// What a place's suffixes have selected so far.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Selected {
    Value(CheckedType),
    /// A reference binding not yet followed by `^`; a range reference's
    /// referent is a run.
    Holder { ty: CheckedType, range: bool },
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
    /// measure written on a boxed window reads the window inside.
    Content(CheckedType),
}

/// The parts of a value value equality compares [RANGE-1].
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

/// What a call or an infix operation denotes in a relation.
pub(crate) enum CallForm {
    /// A conversion every value survives unchanged, which stands for its
    /// operand at the destination type.
    Widening(CheckedType),
    /// A domain query's row, whose atom states its operands' domain.
    Domain(SelectedRow),
    /// A pure, total row, whose result over the operands is a term.
    Apply { row: SelectedRow, result: CheckedType },
    /// A Boolean operation over Bool operands.
    Connective(Connective),
}

/// The Boolean operations a relation combines its atoms with [REL-1].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Connective {
    And,
    Or,
    Xor,
    Not,
}

/// Forms the relation written at `node`: a `clause_expr`, a `range_clause`,
/// a `header_invariant`, an `invariant_stmt`, a `type_invariant`, or a
/// certificate step's `use_premise` comparison [PRF-1].
pub(crate) fn form(node: NodeId, env: &dyn Env) -> Result<Formed<Read>, FormationFailure> {
    form_with_text(node, env, &mut WrittenText::default())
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
    /// Each subscript the relation's reads form, its `define`s' included.
    pub(crate) subscripts: Vec<Subscript>,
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

/// [`form`], also keeping what `text` holds.
pub(crate) fn form_with_text(
    node: NodeId,
    env: &dyn Env,
    text: &mut WrittenText,
) -> Result<Formed<Read>, FormationFailure> {
    let mut former = Former::new(env);
    let formed = former
        .formed(node)
        .map_err(|failure| failure.at(env.tree(), node))?;
    // [REL-5] condition 4: a type invariant's relation reads its binder, as
    // written: a read multiplied by zero is still read.
    if former.binder.is_some() && !former.binder_read {
        return Err(Failure::refused(node, Refusal::BinderUnread).at(env.tree(), node));
    }
    *text = WrittenText {
        type_bound: former.written_bound.map(Box::new),
        reads: former.reads,
        subscripts: former.subscripts,
    };
    Ok(formed)
}

/// One value a named certificate step writes [PRF-2]: an affine integer
/// sum at its integer type, or a non-integer value read through its
/// projections.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Operand {
    Integer(Linear<Read>, CheckedType),
    Place(Read, CheckedType),
}

/// A named step owes its arguments' reads at the step, even where the
/// instance at their values is vacuous [REL-4, PRF-2].
#[derive(Clone, Debug)]
pub(crate) struct Arguments {
    pub(crate) values: Vec<Operand>,
    pub(crate) checks: Vec<ReadCheck<Read>>,
}

/// Forms the values `atoms` of a named certificate step, in order, each as
/// a relation's atom forms [REL-1].
pub(crate) fn form_atoms(atoms: &[NodeId], env: &dyn Env) -> Result<Arguments, FormationFailure> {
    let mut former = Former::new(env);
    former.read_checks = Some(Vec::new());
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

/// The comparison a step writes at `node`, `affine_expr compare_op
/// affine_expr`: its operator as written and, where both sides form as
/// integers, the comparison as DER-1 writes it, which a multiplied step
/// scales and a repeat is judged by [PRF-1].
pub(crate) fn written_comparison(node: NodeId, env: &dyn Env) -> Result<WrittenComparison<Read>, FormationFailure> {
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
    Preceded(&'static str),
    Unsupported(Limit),
    Malformed,
}

impl Failure {
    fn refused(node: NodeId, reason: Refusal) -> Self {
        Self {
            node: Some(node),
            kind: FailureKind::Refused(reason),
        }
    }
    fn preceded(node: NodeId, rule: &'static str) -> Self {
        Self {
            node: Some(node),
            kind: FailureKind::Preceded(rule),
        }
    }
    fn unsupported(node: NodeId, limit: Limit) -> Self {
        Self {
            node: Some(node),
            kind: FailureKind::Unsupported(limit),
        }
    }
    fn malformed(node: NodeId) -> Self {
        Self {
            node: Some(node),
            kind: FailureKind::Malformed,
        }
    }
    /// The environment's answer at `node` that gave no value.
    fn unanswered(node: NodeId, answer: Unanswered) -> Self {
        Self {
            node: Some(node),
            kind: match answer {
                Unanswered::Refused(reason) => FailureKind::Refused(reason),
                Unanswered::Preceded(rule) => FailureKind::Preceded(rule),
                Unanswered::Unsupported(limit) => FailureKind::Unsupported(limit),
                Unanswered::Malformed => FailureKind::Malformed,
            },
        }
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
            FailureKind::Preceded(rule) => FormationFailure::Preceded { node, rule },
            FailureKind::Unsupported(limit) => FormationFailure::Unsupported { node, limit },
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

/// A value equality's expansion so far: its parts, and the types of the
/// values it is inside. A type met again inside itself holds itself through
/// a `Box`, so expanding it has no end, with parts on the way or none.
#[derive(Default)]
struct Expansion {
    parts: Vec<Part>,
    within: Vec<CheckedType>,
}

/// One part of a value equality, and the variant a payload part needs.
struct Part {
    relation: Relation<Read>,
    /// The tag comparisons a plain relation guards a payload part with; a
    /// range conclusion's reads carry their payload steps instead.
    guards: Vec<Relation<Read>>,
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

struct Former<'env> {
    env: &'env dyn Env,
    /// Each range binder's position, and the integer type its range gives it.
    binders: HashMap<DeclarationId, (u32, CheckedType)>,
    domain: DomainSide,
    /// The `define`s being expanded, innermost last.
    defines: Vec<NodeId>,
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
    subscripts: Vec<Subscript>,
}

impl<'env> Former<'env> {
    fn new(env: &'env dyn Env) -> Self {
        Self {
            env,
            binders: HashMap::new(),
            domain: env.domain_side(),
            defines: Vec::new(),
            in_range_relation: false,
            range_reads: Vec::new(),
            read_checks: None,
            variants: Variants::default(),
            binder: env.binder(),
            binder_read: false,
            written_bound: None,
            reads: Vec::new(),
            subscripts: Vec::new(),
        }
    }

    /// One written value of a named step.
    fn written_value(&mut self, node: NodeId) -> Formation<Operand> {
        match self.atom(node)? {
            Value::Integer(sum, ty) => Ok(Operand::Integer(self.linear(node, &sum)?, ty)),
            Value::Place(read, ty) => Ok(Operand::Place(read, ty)),
            // A truth value is no value a step writes [REL-2].
            Value::Relation(_) => Err(Failure::refused(node, Refusal::NotAValue)),
        }
    }

    /// A step's comparison: its operator, and for two integer sides the
    /// comparison as DER-1 writes it.
    fn written_comparison(&mut self, node: NodeId) -> Formation<WrittenComparison<Read>> {
        let expressions = self.tree().children_with(node, Production::AffineExpr)?;
        let [left, right] = expressions.as_slice() else {
            return Err(SyntaxViewFailure::InvalidCanonicalTree.into());
        };
        let operator = self
            .tree()
            .first_child_with(node, Production::CompareOp)?
            .ok_or(SyntaxViewFailure::InvalidCanonicalTree)?;
        let written = self.written(operator)?;
        let left = self.expression(*left)?;
        let right = self.expression(*right)?;
        let bound = match (left, right) {
            (Value::Integer(left, _), Value::Integer(right, _)) => Some(bound(&left, written, &right)),
            _ => None,
        };
        Ok(WrittenComparison { written, bound })
    }
}

impl Former<'_> {
    fn tree(&self) -> &SyntaxView<'_> {
        self.env.tree()
    }

    fn formed(&mut self, node: NodeId) -> Formation<Formed<Read>> {
        match self.tree().production(node)? {
            Production::RangeClause => Ok(Formed::Forall(self.range_clause(node)?)),
            Production::ClauseExpr => Ok(Formed::Plain(self.clause(node)?)),
            Production::HeaderInvariant | Production::TypeInvariant => {
                if let Some(range) = self.tree().first_child_with(node, Production::RangeClause)? {
                    return Ok(Formed::Forall(self.range_clause(range)?));
                }
                if let Some(clause) = self.tree().first_child_with(node, Production::ClauseExpr)? {
                    return Ok(Formed::Plain(self.clause(clause)?));
                }
                Ok(Formed::Plain(self.comparison_node(node)?))
            }
            Production::InvariantStmt => Ok(Formed::Plain(self.comparison_node(node)?)),
            // A step's comparison in parentheses forms as a local
            // invariant's relation forms [PRF-1]; a named premise is no
            // relation of its own.
            Production::UsePremise if !self.tree().children_with(node, Production::AffineExpr)?.is_empty() => {
                Ok(Formed::Plain(self.comparison_node(node)?))
            }
            // Formation is asked only at the five places' nodes and at a
            // step's comparison.
            _ => Err(Failure::malformed(node)),
        }
    }

    /// `affine_expr compare_op affine_expr`, the children of `node`.
    fn comparison_node(&mut self, node: NodeId) -> Formation<Relation<Read>> {
        let parts = self.comparison_parts(node, node)?;
        Ok(self.joined(parts))
    }

    fn comparison_parts(&mut self, node: NodeId, operator: NodeId) -> Formation<Vec<Part>> {
        let expressions = self.tree().children_with(node, Production::AffineExpr)?;
        let [left, right] = expressions.as_slice() else {
            return Err(SyntaxViewFailure::InvalidCanonicalTree.into());
        };
        let operator = self
            .tree()
            .first_child_with(operator, Production::CompareOp)?
            .ok_or(SyntaxViewFailure::InvalidCanonicalTree)?;
        let written = self.written(operator)?;
        let left = self.expression(*left)?;
        let right = self.expression(*right)?;
        if (self.binder.is_some() || self.in_range_relation)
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
        let mut relations = parts
            .into_iter()
            .map(|part| {
                if part.guards.is_empty() {
                    part.relation
                } else {
                    let mut alternatives = part
                        .guards
                        .into_iter()
                        .map(|guard| Relation::Not(Box::new(guard)))
                        .collect::<Vec<_>>();
                    alternatives.push(part.relation);
                    Relation::Or(alternatives)
                }
            })
            .collect::<Vec<_>>();
        if relations.len() == 1 {
            relations.pop().expect("one relation")
        } else {
            Relation::And(relations)
        }
    }

    /// A `clause_expr`: one expression, two around a `clause_op`, or one
    /// followed by `unchanged`.
    fn clause(&mut self, node: NodeId) -> Formation<Relation<Read>> {
        let expressions = self.tree().children_with(node, Production::AffineExpr)?;
        if self.tree().has_fixed(node, FixedTerminal::Unchanged)? {
            let [selection] = expressions.as_slice() else {
                return Err(SyntaxViewFailure::InvalidCanonicalTree.into());
            };
            return self.unchanged(node, *selection);
        }
        if let Some(operator) = self.tree().first_child_with(node, Production::ClauseOp)? {
            if self
                .tree()
                .first_child_with(operator, Production::CompareOp)?
                .is_some()
            {
                let parts = self.comparison_parts(node, operator)?;
                return Ok(self.joined(parts));
            }
            let [left, right] = expressions.as_slice() else {
                return Err(SyntaxViewFailure::InvalidCanonicalTree.into());
            };
            let operands = vec![self.expression(*left)?, self.expression(*right)?];
            let value = self.infix_applied(node, operator, operands)?;
            return self.truth(node, value);
        }
        let [expression] = expressions.as_slice() else {
            return Err(SyntaxViewFailure::InvalidCanonicalTree.into());
        };
        let value = self.expression(*expression)?;
        self.truth(node, value)
    }

    /// A Bool-valued clause: a domain query, or a Bool value, which holds
    /// where it is `True`.
    fn truth(&mut self, node: NodeId, value: Value) -> Formation<Relation<Read>> {
        match value {
            Value::Relation(relation) => Ok(relation),
            Value::Place(read, CheckedType::Bool) => {
                let tag = projected(read, Step::Tag);
                self.compare(node, &Sum::term(tag), Written::Equal, &true_tag())
            }
            _ => Err(Failure::refused(node, Refusal::NotARelation)),
        }
    }

    fn linear(&self, node: NodeId, sum: &Sum<Read>) -> Formation<Linear<Read>> {
        sum.linear()
            .map_err(|_| Failure::unsupported(node, Limit::BeyondI128))
    }

    fn compare(
        &self,
        node: NodeId,
        left: &Sum<Read>,
        written: Written,
        right: &Sum<Read>,
    ) -> Formation<Relation<Read>> {
        compare(left, written, right).map_err(|_| Failure::unsupported(node, Limit::BeyondI128))
    }

    /// `P unchanged`: the whole selection's read at the exit equals the one
    /// at the entry. A selection with no second version, such as a value
    /// that is no read or a read the place gives one version, fails
    /// [REL-5] condition 2.
    fn unchanged(&mut self, node: NodeId, expression: NodeId) -> Formation<Relation<Read>> {
        let place = self.sole_place(expression)?;
        let Some(place) = place else {
            return Err(Failure::refused(node, Refusal::NoTwoVersions));
        };
        let exit = match self.place(place, &[])? {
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
        self.compare(node, &Sum::term(exit), Written::Equal, &Sum::term(entry))
    }

    /// The place an `affine_expr` is, where it is a single place.
    fn sole_place(&self, expression: NodeId) -> Formation<Option<NodeId>> {
        let mut selected = expression;
        for production in [
            Production::AffineTerm,
            Production::AffineFactor,
            Production::Atom,
            Production::Place,
        ] {
            let children = self.tree().children(selected)?;
            let [child] = children else {
                return Ok(None);
            };
            if self.tree().production(*child)? != production {
                return Ok(None);
            }
            selected = *child;
        }
        Ok(Some(selected))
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
            let bounds = self.tree().children_with(binder, Production::Atom)?;
            let [start, end] = bounds.as_slice() else {
                return Err(SyntaxViewFailure::InvalidCanonicalTree.into());
            };
            // A binder's endpoints see the binders before it, never itself.
            let (start, ty) = self.endpoint(*start, binders.len(), &mut endpoints)?;
            let (end, _) = self.endpoint(*end, binders.len(), &mut endpoints)?;
            let declaration = self
                .env
                .binder_declaration(binder)
                .ok_or(SyntaxViewFailure::InvalidCanonicalTree)?;
            let position = u32::try_from(binders.len()).map_err(|_| Failure::malformed(binder))?;
            // The binder ranges over values of its endpoints' type.
            self.binders.insert(declaration, (position, ty));
            binders.push((self.linear(binder, &start)?, self.linear(binder, &end)?));
        }
        // [REL-5] condition 5: one or two bound variables.
        if binders.len() > 2 {
            return Err(Failure::refused(clause, Refusal::ManyBinders));
        }
        let colon = self
            .tree()
            .direct_token_with(clause, TerminalPredicate::Fixed(FixedTerminal::Colon))?
            .ok_or(SyntaxViewFailure::InvalidCanonicalTree)?;
        let colon_start = usize::try_from(self.tree().token_subcoordinate(colon, 0, 1)?.start().value())
            .map_err(|_| Failure::malformed(clause))?;
        let mut guards = Vec::new();
        let mut conclusions = Vec::new();
        let mut guard_reads = Vec::new();
        let mut conclusion_reads = Vec::new();
        let mut written = BTreeMap::new();
        let mut guarded = Variants::default();
        let mut concluded = Vec::new();
        for relation in self.tree().children_with(clause, Production::RangeRelation)? {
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
                conclusion_reads.extend(std::iter::repeat_n(std::mem::take(&mut self.range_reads), formed.len()));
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
        self.read_checks = Some(Vec::new());
        let value = self.atom(node)?;
        let checks = self.read_checks.take().expect("an endpoint cannot contain a range clause");
        let reads = std::mem::take(&mut self.range_reads);
        if !reads.is_empty() {
            endpoints.push(Endpoint { scope, reads, checks });
        }
        self.integer_value(node, value)
    }

    /// One `range_relation`: a comparison, whose value equality yields one
    /// conclusion per part [RANGE-1], a variant relation, or `unchanged`;
    /// and the variants it requires and excludes.
    fn range_relation(
        &mut self,
        node: NodeId,
        is_guard: bool,
    ) -> Formation<(Vec<Relation<Read>>, Variants)> {
        self.in_range_relation = true;
        self.variants = Variants::default();
        let formed = self.range_relation_parts(node, is_guard);
        self.in_range_relation = false;
        let variants = std::mem::take(&mut self.variants);
        Ok((formed?, variants))
    }

    fn range_relation_parts(
        &mut self,
        node: NodeId,
        is_guard: bool,
    ) -> Formation<Vec<Relation<Read>>> {
        if let Some(variant) = self.tree().first_child_with(node, Production::RangeVariant)? {
            let expression = self
                .tree()
                .first_child_with(node, Production::AffineExpr)?
                .ok_or(SyntaxViewFailure::InvalidCanonicalTree)?;
            let value = self.expression(expression)?;
            let negated = self.tree().has_fixed(variant, FixedTerminal::Not)?;
            let (relation, key, number) = self.variant_relation(node, value, variant, negated)?;
            if is_guard {
                if negated {
                    self.variants.exclude(key, number);
                } else {
                    self.variants.require(key, number);
                }
            }
            return Ok(vec![relation]);
        }
        if self.tree().has_fixed(node, FixedTerminal::Unchanged)? {
            let expression = self
                .tree()
                .first_child_with(node, Production::AffineExpr)?
                .ok_or(SyntaxViewFailure::InvalidCanonicalTree)?;
            return Ok(vec![self.unchanged(node, expression)?]);
        }
        let parts = self.comparison_parts(node, node)?;
        if is_guard {
            // A guard is one condition: its parts hold together.
            return Ok(vec![self.joined(parts)]);
        }
        Ok(parts.into_iter().map(|part| part.relation).collect())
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
        let relation = self.compare(
            node,
            &Sum::term(tag),
            if negated {
                Written::NotEqual
            } else {
                Written::Equal
            },
            &Sum::constant(Exact::from(i128::from(number))),
        )?;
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
                relation: self.compare(node, &left, written, &right)?,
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
                    // A Bool formed as a relation has no tag to read, so two
                    // Bools are equal where both hold or neither does.
                    (Value::Relation(_), _) | (_, Value::Relation(_)) => {
                        let left = self.truth(node, left)?;
                        let right = self.truth(node, right)?;
                        let neither = Relation::And(vec![
                            Relation::Not(Box::new(left.clone())),
                            Relation::Not(Box::new(right.clone())),
                        ]);
                        vec![Part {
                            relation: Relation::Or(vec![Relation::And(vec![left, right]), neither]),
                            guards: Vec::new(),
                        }]
                    }
                    (Value::Place(_, ty), _) | (_, Value::Place(_, ty)) => {
                        let ty = *ty;
                        let mut expansion = Expansion::default();
                        self.equality(node, left, right, ty, &[], &mut expansion)?;
                        expansion.parts
                    }
                    // Two integers compared above.
                    _ => return Err(Failure::malformed(node)),
                };
                if written == Written::Equal {
                    return Ok(parts);
                }
                // A range conclusion holds where the reads it depends on are
                // defined [REL-4], and a payload part's reads, inside the
                // equality `!=` complements, are not among them; this
                // formation's payload reads carry their own definedness, so
                // it states such a disequality in a plain relation alone.
                if self.in_range_relation && parts.iter().any(|part| !part.guards.is_empty()) {
                    return Err(Failure::unsupported(node, Limit::RangePayloadDisequality));
                }
                // In a plain relation `!=` is the exact complement of the
                // whole equality, one relation however many parts it has.
                Ok(vec![Part {
                    relation: Relation::Not(Box::new(self.joined(parts))),
                    guards: Vec::new(),
                }])
            }
        }
    }

    /// The parts of `left == right` at type `ty` [RANGE-1]: each integer
    /// part, each pair of tags, and each payload part, which relates the two
    /// sides where both hold its variant.
    fn equality(
        &mut self,
        node: NodeId,
        left: Value,
        right: Value,
        ty: CheckedType,
        guards: &[Relation<Read>],
        expansion: &mut Expansion,
    ) -> Formation<()> {
        if expansion.parts.len() >= MAX_EQUALITY_PARTS || expansion.within.contains(&ty) {
            return Err(Failure::unsupported(node, Limit::EqualityParts));
        }
        let parts = self.env.parts(ty);
        let aggregate = !matches!(parts, Parts::Integer);
        if aggregate {
            expansion.within.push(ty);
        }
        match parts {
            Parts::Integer => {
                let left = self.integer_of(node, left)?;
                let right = self.integer_of(node, right)?;
                expansion.parts.push(Part {
                    relation: self.compare(node, &left, Written::Equal, &right)?,
                    guards: guards.to_vec(),
                });
            }
            Parts::Struct(fields) => {
                for (field, field_type) in fields {
                    let left = self.field_of(node, &left, field, field_type)?;
                    let right = self.field_of(node, &right, field, field_type)?;
                    self.equality(node, left, right, field_type, guards, expansion)?;
                }
            }
            Parts::Array(length, element) => {
                for index in 0..length {
                    let before = expansion.parts.len();
                    let offset = Linear::constant(i128::from(index));
                    let left = self.element_of(node, &left, &offset, element)?;
                    let right = self.element_of(node, &right, &offset, element)?;
                    self.equality(node, left, right, element, guards, expansion)?;
                    // Every element has the parts of the first, so an
                    // element with none leaves the whole array with none.
                    if expansion.parts.len() == before {
                        break;
                    }
                }
            }
            Parts::Enum(variants) => {
                let left_tag = self.tag_of(node, &left)?;
                let right_tag = self.tag_of(node, &right)?;
                expansion.parts.push(Part {
                    relation: self.compare(node, &left_tag, Written::Equal, &right_tag)?,
                    guards: guards.to_vec(),
                });
                for (variant, fields) in variants {
                    if fields.is_empty() {
                        continue;
                    }
                    let mut guarded = guards.to_vec();
                    guarded.push(self.compare(
                        node,
                        &left_tag,
                        Written::Equal,
                        &Sum::constant(Exact::from(i128::from(variant))),
                    )?);
                    for (field, field_type) in fields {
                        let left = self.payload_of(node, &left, variant, field, field_type)?;
                        let right = self.payload_of(node, &right, variant, field, field_type)?;
                        self.equality(node, left, right, field_type, &guarded, expansion)?;
                    }
                }
            }
            Parts::Unlisted => return Err(Failure::unsupported(node, Limit::EqualityParts)),
            Parts::Opaque => return Err(Failure::refused(node, Refusal::NotAnEqualityType)),
        }
        if aggregate {
            expansion.within.pop();
        }
        Ok(())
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

    fn tag_of(&self, node: NodeId, value: &Value) -> Formation<Sum<Read>> {
        Ok(Sum::term(projected(self.place_read(node, value)?, Step::Tag)))
    }

    fn field_of(
        &self,
        node: NodeId,
        value: &Value,
        field: u32,
        ty: CheckedType,
    ) -> Formation<Value> {
        Ok(Value::Place(
            projected(self.place_read(node, value)?, Step::Field(field)),
            ty,
        ))
    }

    fn payload_of(
        &self,
        node: NodeId,
        value: &Value,
        variant: u32,
        field: u32,
        ty: CheckedType,
    ) -> Formation<Value> {
        Ok(Value::Place(
            projected(
                self.place_read(node, value)?,
                Step::Payload { variant, field },
            ),
            ty,
        ))
    }

    fn element_of(
        &self,
        node: NodeId,
        value: &Value,
        offset: &Linear<Read>,
        ty: CheckedType,
    ) -> Formation<Value> {
        Ok(Value::Place(
            projected(self.place_read(node, value)?, Step::Index(offset.clone())),
            ty,
        ))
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
                b"+" => Exact::one(),
                b"-" => Exact::from(-1_i128),
                _ => return Err(SyntaxViewFailure::InvalidCanonicalTree.into()),
            };
            let term = self.term(pair[1])?;
            let (term, _) = self.integer_value(pair[1], term)?;
            sum.add_scaled(&term, &sign);
        }
        Ok(Value::Integer(sum, ty))
    }

    fn integer_value(
        &self,
        node: NodeId,
        value: Value,
    ) -> Formation<(Sum<Read>, CheckedType)> {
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
                Ok(Value::Integer(product(node, &left, &right)?, ty))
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
            return match self
                .env
                .literal(node, literal)
                .map_err(|answer| Failure::unanswered(node, answer))?
            {
                Literal::Integer(value, ty) => {
                    Ok(Value::Integer(Sum::constant(Exact::from(value)), ty))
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
        self.place(place, &[])
    }

    /// A call: its operands, formed first, select the row it applies.
    fn call(&mut self, node: NodeId) -> Formation<Value> {
        let atoms = match self.tree().first_child_with(node, Production::AtomList)? {
            Some(list) => self.tree().children_with(list, Production::Atom)?,
            None => Vec::new(),
        };
        let mut operands = Vec::with_capacity(atoms.len());
        for atom in atoms {
            operands.push(self.atom(atom)?);
        }
        let types = operands.iter().map(Value::ty).collect::<Vec<_>>();
        let form = self
            .env
            .call(node, &types)
            .map_err(|answer| Failure::unanswered(node, answer))?;
        self.applied(node, form, operands)
    }

    /// An infix operation's value over its formed operands.
    fn infix_applied(
        &mut self,
        node: NodeId,
        operator: NodeId,
        operands: Vec<Value>,
    ) -> Formation<Value> {
        let types = operands.iter().map(Value::ty).collect::<Vec<_>>();
        let form = self
            .env
            .infix(operator, &types)
            .map_err(|answer| Failure::unanswered(node, answer))?;
        self.applied(node, form, operands)
    }

    /// The value `form` denotes over `operands`.
    fn applied(&mut self, node: NodeId, form: CallForm, operands: Vec<Value>) -> Formation<Value> {
        match form {
            CallForm::Widening(ty) => match <[Value; 1]>::try_from(operands) {
                Ok([Value::Integer(sum, _)]) => Ok(Value::Integer(sum, ty)),
                Ok([operand]) => Ok(operand),
                Err(_) => Err(Failure::malformed(node)),
            },
            CallForm::Domain(row) => Ok(Value::Relation(Relation::Atom(Atom::Domain(DomainAtom {
                row,
                operands: self.operands(node, operands)?,
                positive: true,
            })))),
            CallForm::Apply { row, result } => {
                let read = computed(Root::Apply(Box::new(Application {
                    row,
                    operands: self.operands(node, operands)?,
                })));
                Ok(match self.env.parts(result) {
                    Parts::Integer => Value::Integer(Sum::term(read), result),
                    _ => Value::Place(read, result),
                })
            }
            CallForm::Connective(connective) => {
                let mut formed = Vec::with_capacity(operands.len());
                for operand in operands {
                    formed.push(self.truth(node, operand)?);
                }
                let relation = match (connective, <[Relation<Read>; 2]>::try_from(formed)) {
                    (Connective::And, Ok(both)) => Relation::And(both.into()),
                    (Connective::Or, Ok(both)) => Relation::Or(both.into()),
                    (Connective::Xor, Ok([left, right])) => Relation::Or(vec![
                        Relation::And(vec![left.clone(), Relation::Not(Box::new(right.clone()))]),
                        Relation::And(vec![Relation::Not(Box::new(left)), right]),
                    ]),
                    (Connective::Not, Err(mut one)) if one.len() == 1 => {
                        Relation::Not(Box::new(one.remove(0)))
                    }
                    _ => return Err(Failure::malformed(node)),
                };
                Ok(Value::Relation(relation))
            }
        }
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
            Value::Integer(sum, _) => self.linear(node, &sum),
            Value::Place(read, _) => Ok(Linear {
                terms: vec![(read, 1)],
                constant: 0,
            }),
            // A truth value is no operand of a row [REL-2].
            Value::Relation(_) => Err(Failure::refused(node, Refusal::NotAValue)),
        }
    }

    /// A `place`, followed by `following` suffixes a `define` written with
    /// suffixes adds after its own expression.
    fn place(&mut self, place: NodeId, following: &[NodeId]) -> Formation<Value> {
        let pbase = self
            .tree()
            .first_child_with(place, Production::Pbase)?
            .ok_or(SyntaxViewFailure::InvalidCanonicalTree)?;
        let entry = self.tree().has_fixed(pbase, FixedTerminal::Entry)?;
        let mut suffixes = self.tree().children_with(place, Production::Psuffix)?;
        suffixes.extend_from_slice(following);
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
            return Err(Failure { node: Some(pbase), kind: FailureKind::Pending(Box::new(read)) });
        }
        match self
            .env
            .name(place, pbase)
            .map_err(|answer| Failure::unanswered(place, answer))?
        {
            Name::Integer { value, ty } => {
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
                Ok(value)
            }
            Name::Define(expression) => {
                if self.defines.contains(&expression) {
                    return Err(SyntaxViewFailure::InvalidCanonicalTree.into());
                }
                self.defines.push(expression);
                let value = self.define(expression, &suffixes);
                self.defines.pop();
                value
            }
            Name::Value { root, selected } => {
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
    /// reads one value; the suffixes of a `define`'s use, `following`, are
    /// written elsewhere.
    fn note_read(&mut self, place: NodeId, following: &[NodeId], value: &Value) -> Formation<()> {
        let read = match value {
            Value::Integer(sum, _) => sum.as_single_term(),
            Value::Place(read, _) => Some(read.clone()),
            Value::Relation(_) => None,
        };
        if let Some(read) = read.filter(|_| following.is_empty())
            && !self.reads.iter().any(|(noted, _)| *noted == read)
        {
            let text = self.tree().source_spelling(place)?;
            self.reads.push((read, text));
        }
        Ok(())
    }

    /// A `define`'s expression, substituted where it is named. Steps written
    /// after a definition apply only to one that is a read [REL-2].
    fn define(&mut self, expression: NodeId, suffixes: &[NodeId]) -> Formation<Value> {
        match self.tree().production(expression)? {
            Production::AffineExpr => {
                if suffixes.is_empty() {
                    return self.expression(expression);
                }
                match self.sole_place(expression)? {
                    Some(place) => self.place(place, suffixes),
                    None => Err(Failure::refused(expression, Refusal::NoSuchStep)),
                }
            }
            Production::Expr => {
                if let Some(tail) = self.tree().first_child_with(expression, Production::InfixTail)? {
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
                            Some(place) => self.place(place, suffixes),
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
        let left = self.atom(left)?;
        let right = self.atom(right)?;
        if let Some(compare) = self.tree().first_child_with(tail, Production::CompareOp)? {
            let written = self.written(compare)?;
            let parts = self.compared(expression, left, written, right)?;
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
        // operands written inline form [INV-1].
        let sign = match self.tree().token_bytes(*token)? {
            b"+" => Some(Exact::one()),
            b"-" => Some(Exact::from(-1_i128)),
            b"*" => None,
            _ => return self.infix_applied(expression, operator, vec![left, right]),
        };
        let (left, ty) = self.integer_value(expression, left)?;
        let (right, _) = self.integer_value(expression, right)?;
        let sum = match sign {
            Some(sign) => {
                let mut sum = left;
                sum.add_scaled(&right, &sign);
                sum
            }
            None => product(expression, &left, &right)?,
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
            let offset = match self.tree().place_suffix(suffix)? {
                // A read selects one value, and a range step selects many.
                PlaceSuffix::Range { .. } => {
                    return Err(Failure::refused(suffix, Refusal::NoSuchStep));
                }
                PlaceSuffix::Index { offset } => {
                    let sum = self.integer_atom(offset)?;
                    Some(self.linear(offset, &sum)?)
                }
                PlaceSuffix::Dereference | PlaceSuffix::Member(_) => None,
            };
            let step = self
                .env
                .step(selected, suffix, next)
                .map_err(|answer| Failure::unanswered(suffix, answer))?;
            match (step, offset) {
                (StepForm::Content(content), _) => {
                    // The same suffix applies again, to the content.
                    read.steps.push(Step::Field(0));
                    selected = Selected::Value(content);
                    continue;
                }
                (StepForm::Element(element), Some(offset)) => {
                    self.note_subscript(pbase, &suffixes[..position], suffix, &read, &offset)?;
                    read.steps.push(Step::Index(offset));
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
                (
                    StepForm::Payload {
                        variant,
                        field,
                        ty,
                    },
                    None,
                ) => {
                    // A written payload selection in a range relation
                    // requires its variant of the value it selects from
                    // [REL-5] condition 5.
                    if self.in_range_relation {
                        self.variants.require(read.clone(), variant);
                    }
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
            Selected::Holder { .. } | Selected::Run(_) | Selected::Pages(_) => {
                Err(Failure::preceded(place, "TYPE-7"))
            }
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
        self.env.const_field(declaration, &fields).map(Sum::constant)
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
    fn check_selection(&mut self, pbase: NodeId, prefix: &[NodeId], suffix: NodeId, read: &Read) -> Formation<()> {
        let Some(step) = read.steps.last().filter(|step| !step.conditions().is_empty()) else {
            return Ok(());
        };
        let tree = self.tree();
        let base = self.selected_text(pbase, prefix)?;
        let name = match tree.place_suffix(suffix)? {
            PlaceSuffix::Index { offset } => tree.source_spelling(offset)?,
            PlaceSuffix::Member(member) => {
                let token = member.variant.ok_or(SyntaxViewFailure::InvalidCanonicalTree)?;
                std::str::from_utf8(tree.token_bytes(token)?)
                    .map_err(|_| SyntaxViewFailure::InvalidCanonicalTree)?
                    .to_owned()
            }
            _ => return Err(SyntaxViewFailure::InvalidCanonicalTree.into()),
        };
        let checks = self.read_checks.as_mut().expect("collecting read obligations");
        for &condition in step.conditions() {
            let spelling = match condition {
                ReadCondition::Nonnegative => format!("0_u64 <= {name}"),
                ReadCondition::BelowLength => format!("{name} < {base}.len"),
                ReadCondition::HasVariant => format!("{base} is {name}"),
            };
            if !checks.iter().any(|check| check.condition == condition && check.selection == *read) {
                checks.push(ReadCheck { selection: read.clone(), condition, spelling });
            }
        }
        Ok(())
    }

    /// Keep the whole path before arithmetic can cancel it. Prefixes
    /// supply definedness, but only the complete read selects a tuple.
    fn range_read(&mut self, read: &Read) {
        if (self.in_range_relation || self.domain == DomainSide::HoldsWhereDefined && self.read_checks.is_some())
            && read.steps.iter().any(|step| matches!(step, Step::Index(_) | Step::Payload { .. }))
            && !self.range_reads.contains(read)
        {
            self.range_reads.push(read.clone());
        }
    }
}

/// `left * right` at `node` [REL-2]: a factor that is a constant scales the
/// other. A constant expression that names a const generic this instance
/// does not fix is a constant [MSR-6] whose value no integer coefficient
/// states, so a product by it stops at a compiler limit; a product of two
/// factors neither of which is a constant expression fails [REL-5]
/// condition 1.
fn product(node: NodeId, left: &Sum<Read>, right: &Sum<Read>) -> Formation<Sum<Read>> {
    match (left.as_constant(), right.as_constant()) {
        (Some(scale), _) => Ok(right.scaled(scale)),
        (_, Some(scale)) => Ok(left.scaled(scale)),
        (None, None) if left.names_only_const_generics() || right.names_only_const_generics() => {
            Err(Failure::unsupported(node, Limit::SymbolicFactor))
        }
        (None, None) => Err(Failure::refused(node, Refusal::Product)),
    }
}

impl Sum<Read> {
    /// Whether every term of the sum is a const generic the instance does not
    /// fix, so that the sum is a constant expression [REL-2].
    fn names_only_const_generics(&self) -> bool {
        self.terms
            .keys()
            .all(|read| matches!(read.root, Root::ConstGeneric(..)) && read.steps.is_empty())
    }
}

/// The number of Bool's `True`, its first variant [PRE-1].
fn true_tag() -> Sum<Read> {
    Sum::constant(Exact::default())
}

/// The read of a computed value: it names no state, so it is read at the
/// point and is defined wherever its operands are.
const fn computed(root: Root) -> Read {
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
        let linear = self.linear().ok()?;
        match linear.terms.as_slice() {
            [(key, 1)] if linear.constant == 0 => Some(key.clone()),
            _ => None,
        }
    }
}
