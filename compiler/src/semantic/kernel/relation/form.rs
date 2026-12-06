//! Forming one written relation from its syntax and an environment
//! [REL-1].
//!
//! The walk is the same for every site: the syntax decides the shape, and
//! the environment answers only what a name denotes, which version of the
//! state a read takes, and the types below it. A form some site's
//! environment cannot bind is refused as not in the environment; no site
//! keeps a list of the shapes it admits.

use std::collections::HashMap;

use crate::syntax::NodeId;
use crate::syntax::terminal::{FixedTerminal, TerminalPredicate};
use crate::syntax::views::{PlaceSuffix, SyntaxView, SyntaxViewFailure};
use crate::{DeclarationId, NodePath, Production};

use super::super::super::model::{CheckedMeasure, CheckedType, IntegerType};
use super::{
    Atom, DomainAtom, DomainRow, DomainSide, Exact, Formed, FormationFailure, Linear, RangeClause,
    Read, Refusal, Relation, Root, Step, Sum, Version, Written, compare,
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
    /// The declaration a range binder declares.
    fn binder_declaration(&self, binder: NodeId) -> Option<DeclarationId>;
    /// The declaration a place base uses, where it uses one.
    fn used_declaration(&self, pbase: NodeId) -> Option<DeclarationId>;
    /// What a place base names, other than a range binder.
    fn name(&self, place: NodeId, pbase: NodeId) -> Result<Name, Refusal>;
    /// An integer literal's value, and its type where this instance fixes
    /// it: a generic numeric identity at a symbolic instance has none.
    fn integer_literal(
        &self,
        atom: NodeId,
        token: usize,
    ) -> Result<(i128, Option<IntegerType>), Refusal>;
    /// One step below `selected`: the suffix `suffix`, followed by `next`.
    fn step(
        &self,
        selected: Selected,
        suffix: NodeId,
        next: Option<NodeId>,
    ) -> Result<StepForm, Refusal>;
    /// The parts value equality compares in a value of `ty`.
    fn parts(&self, ty: CheckedType) -> Parts;
    /// The number of the variant `variant` names in `ty`.
    fn variant(&self, ty: CheckedType, variant: NodeId) -> Result<u32, Refusal>;
    /// What a call in a relation denotes.
    fn call(&self, call: NodeId) -> Result<CallForm, Refusal>;
}

/// What a place base names.
pub(crate) enum Name {
    Value { root: Root, selected: Selected },
    Constant(i128, IntegerType),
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
    Integer(Option<IntegerType>),
    Struct(Vec<(u32, CheckedType)>),
    /// Each variant's number and payload fields.
    Enum(Vec<(u32, Vec<(u32, CheckedType)>)>),
    Array(u64, CheckedType),
    /// A value with no value equality.
    Opaque,
}

/// What a call denotes in a relation.
pub(crate) enum CallForm {
    /// A widening conversion, which stands for its operand.
    Widening(NodeId),
    /// A domain query: its row, type arguments and operand atoms.
    Domain {
        row: DomainRow,
        type_args: Vec<CheckedType>,
        operands: Vec<NodeId>,
    },
    /// A Boolean operation over Bool operand atoms.
    Connective {
        connective: Connective,
        operands: Vec<NodeId>,
    },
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
/// a `header_invariant`, an `invariant_stmt` or a `type_invariant`.
pub(crate) fn form(node: NodeId, env: &dyn Env) -> Result<Formed<Read>, FormationFailure> {
    let mut former = Former {
        env,
        binders: HashMap::new(),
        domain: env.domain_side(),
        defines: Vec::new(),
    };
    former.formed(node).map_err(|failure| failure.at(env.tree(), node))
}

/// A failure before its node is known: the node it arose at, if any.
struct Failure {
    node: Option<NodeId>,
    kind: FailureKind,
}

enum FailureKind {
    Refused(Refusal),
    Unsupported,
    Malformed,
}

impl Failure {
    fn refused(node: NodeId, reason: Refusal) -> Self {
        Self {
            node: Some(node),
            kind: FailureKind::Refused(reason),
        }
    }
    fn unsupported(node: NodeId) -> Self {
        Self {
            node: Some(node),
            kind: FailureKind::Unsupported,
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
            FailureKind::Refused(reason) => FormationFailure::Refused { node, reason },
            FailureKind::Unsupported => FormationFailure::Unsupported { node },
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
    Integer(Sum<Read>, Option<IntegerType>),
    /// A non-integer place, read through its projections.
    Place(Read, CheckedType),
    /// A Bool-valued domain query.
    Relation(Relation<Read>),
}

/// One part of a value equality, and the variant a payload part needs.
struct Part {
    relation: Relation<Read>,
    /// The tag comparisons a plain relation guards a payload part with; a
    /// range conclusion's reads carry their payload steps instead.
    guards: Vec<Relation<Read>>,
}

struct Former<'env> {
    env: &'env dyn Env,
    binders: HashMap<DeclarationId, u32>,
    domain: DomainSide,
    /// The `define`s being expanded, innermost last.
    defines: Vec<NodeId>,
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
            _ => Err(Failure::refused(node, Refusal::NoSiteAdmits)),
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
            let row = self.infix_domain_row(operator)?;
            let left = self.expression(*left)?;
            let right = self.expression(*right)?;
            return self.infix_domain(node, row, left, right);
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
            _ => Err(Failure::refused(node, Refusal::NonAffine)),
        }
    }

    fn infix_domain_row(&self, operator: NodeId) -> Formation<DomainRow> {
        let [token] = self.tree().direct_token_indices(operator)? else {
            return Err(SyntaxViewFailure::InvalidCanonicalTree.into());
        };
        Ok(DomainRow(match self.tree().token_bytes(*token)? {
            b"+defined" => "+defined",
            b"-defined" => "-defined",
            b"*defined" => "*defined",
            b"/defined" => "/defined",
            b"%defined" => "%defined",
            _ => return Err(SyntaxViewFailure::InvalidCanonicalTree.into()),
        }))
    }

    /// `left op right` for an infix `defined` query: its row at the operands'
    /// integer type.
    fn infix_domain(
        &mut self,
        node: NodeId,
        row: DomainRow,
        left: Value,
        right: Value,
    ) -> Formation<Relation<Read>> {
        let (Value::Integer(left, left_type), Value::Integer(right, right_type)) = (left, right)
        else {
            return Err(Failure::refused(node, Refusal::NonAffine));
        };
        let ty = left_type.or(right_type);
        Ok(Relation::Atom(Atom::Domain(DomainAtom {
            row,
            type_args: ty.map(CheckedType::Integer).into_iter().collect(),
            operands: vec![self.linear(node, &left)?, self.linear(node, &right)?],
            positive: true,
        })))
    }

    fn linear(&self, node: NodeId, sum: &Sum<Read>) -> Formation<Linear<Read>> {
        sum.linear().map_err(|_| Failure::unsupported(node))
    }

    fn compare(
        &self,
        node: NodeId,
        left: &Sum<Read>,
        written: Written,
        right: &Sum<Read>,
    ) -> Formation<Relation<Read>> {
        compare(left, written, right).map_err(|_| Failure::unsupported(node))
    }

    /// `P unchanged`: the whole selection's read at the exit equals the one
    /// at the entry.
    fn unchanged(&mut self, node: NodeId, expression: NodeId) -> Formation<Relation<Read>> {
        let place = self.sole_place(expression)?;
        let Some(place) = place else {
            return Err(Failure::refused(node, Refusal::NoSiteAdmits));
        };
        let exit = match self.place(place, &[])? {
            Value::Place(read, _) => read,
            Value::Integer(sum, _) => match sum.as_single_term() {
                Some(read) => read,
                None => return Err(Failure::refused(node, Refusal::NoSiteAdmits)),
            },
            _ => return Err(Failure::refused(node, Refusal::NoSiteAdmits)),
        };
        let version = self
            .env
            .version(&exit.root, true)
            .ok_or_else(|| Failure::refused(node, Refusal::Unbound))?;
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
        for binder in self.tree().children_with(clause, Production::RangeBinder)? {
            let endpoints = self.tree().children_with(binder, Production::Atom)?;
            let [start, end] = endpoints.as_slice() else {
                return Err(SyntaxViewFailure::InvalidCanonicalTree.into());
            };
            // A binder's endpoints see the binders before it, never itself.
            let start = self.integer_atom(*start)?;
            let end = self.integer_atom(*end)?;
            let declaration = self
                .env
                .binder_declaration(binder)
                .ok_or(SyntaxViewFailure::InvalidCanonicalTree)?;
            let position =
                u32::try_from(binders.len()).map_err(|_| Failure::unsupported(binder))?;
            self.binders.insert(declaration, position);
            binders.push((self.linear(binder, &start)?, self.linear(binder, &end)?));
        }
        let colon = self
            .tree()
            .direct_token_with(clause, TerminalPredicate::Fixed(FixedTerminal::Colon))?
            .ok_or(SyntaxViewFailure::InvalidCanonicalTree)?;
        let colon_start = usize::try_from(self.tree().token_subcoordinate(colon, 0, 1)?.start().value())
            .map_err(|_| Failure::unsupported(clause))?;
        let mut guards = Vec::new();
        let mut conclusions = Vec::new();
        for relation in self.tree().children_with(clause, Production::RangeRelation)? {
            let is_guard = self.tree().byte_range(relation)?.0 < colon_start;
            let formed = self.range_relation(relation, is_guard)?;
            if is_guard {
                guards.extend(formed);
            } else {
                conclusions.extend(formed);
            }
        }
        Ok(RangeClause {
            binders,
            guards,
            conclusions,
        })
    }

    /// One `range_relation`: a comparison, whose value equality yields one
    /// conclusion per part [RANGE-1], a variant relation, or `unchanged`.
    fn range_relation(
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
            return Ok(vec![self.variant_relation(node, value, variant, negated)?]);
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

    fn variant_relation(
        &mut self,
        node: NodeId,
        value: Value,
        variant: NodeId,
        negated: bool,
    ) -> Formation<Relation<Read>> {
        let (read, ty) = match value {
            Value::Place(read, ty) => (read, ty),
            _ => return Err(Failure::refused(node, Refusal::NoSiteAdmits)),
        };
        let number = self
            .env
            .variant(ty, variant)
            .map_err(|reason| Failure::refused(node, reason))?;
        let tag = projected(read, Step::Tag);
        self.compare(
            node,
            &Sum::term(tag),
            if negated {
                Written::NotEqual
            } else {
                Written::Equal
            },
            &Sum::constant(Exact::from(i128::from(number))),
        )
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
                let ty = match (&left, &right) {
                    (Value::Place(_, ty), _) | (_, Value::Place(_, ty)) => *ty,
                    _ => return Err(Failure::refused(node, Refusal::NoSiteAdmits)),
                };
                // Value equality is the one relation between non-integer
                // values [RANGE-1]; no site writes their disequality today.
                if written != Written::Equal {
                    return Err(Failure::refused(node, Refusal::NoSiteAdmits));
                }
                let mut parts = Vec::new();
                self.equality(node, left, right, ty, &[], &mut parts)?;
                Ok(parts)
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
        parts: &mut Vec<Part>,
    ) -> Formation<()> {
        if parts.len() >= MAX_EQUALITY_PARTS {
            return Err(Failure::unsupported(node));
        }
        match self.env.parts(ty) {
            Parts::Integer(_) => {
                let left = self.integer_of(node, left)?;
                let right = self.integer_of(node, right)?;
                parts.push(Part {
                    relation: self.compare(node, &left, Written::Equal, &right)?,
                    guards: guards.to_vec(),
                });
            }
            Parts::Struct(fields) => {
                for (field, field_type) in fields {
                    let left = self.field_of(node, &left, field, field_type)?;
                    let right = self.field_of(node, &right, field, field_type)?;
                    self.equality(node, left, right, field_type, guards, parts)?;
                }
            }
            Parts::Array(length, element) => {
                for index in 0..length {
                    if parts.len() >= MAX_EQUALITY_PARTS {
                        return Err(Failure::unsupported(node));
                    }
                    let offset = Linear::constant(i128::from(index));
                    let left = self.element_of(node, &left, &offset, element)?;
                    let right = self.element_of(node, &right, &offset, element)?;
                    self.equality(node, left, right, element, guards, parts)?;
                }
            }
            Parts::Enum(variants) => {
                let left_tag = self.tag_of(node, &left)?;
                let right_tag = self.tag_of(node, &right)?;
                parts.push(Part {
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
                        self.equality(node, left, right, field_type, &guarded, parts)?;
                    }
                }
            }
            Parts::Opaque => return Err(Failure::refused(node, Refusal::NoSiteAdmits)),
        }
        Ok(())
    }

    fn integer_of(&self, node: NodeId, value: Value) -> Formation<Sum<Read>> {
        match value {
            Value::Integer(sum, _) => Ok(sum),
            Value::Place(read, _) => Ok(Sum::term(read)),
            Value::Relation(_) => Err(Failure::refused(node, Refusal::NoSiteAdmits)),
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

    /// The read of a non-integer side of a value equality.
    fn place_read(&self, node: NodeId, value: &Value) -> Formation<Read> {
        match value {
            Value::Place(read, _) => Ok(read.clone()),
            _ => Err(Failure::refused(node, Refusal::NoSiteAdmits)),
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
        let (mut sum, mut ty) = self.integer_value(node, first)?;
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
            let (term, term_type) = self.integer_value(pair[1], term)?;
            sum.add_scaled(&term, &sign);
            ty = ty.or(term_type);
        }
        Ok(Value::Integer(sum, ty))
    }

    fn integer_value(
        &self,
        node: NodeId,
        value: Value,
    ) -> Formation<(Sum<Read>, Option<IntegerType>)> {
        match value {
            Value::Integer(sum, ty) => Ok((sum, ty)),
            _ => Err(Failure::refused(node, Refusal::NonAffine)),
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
                let (left, left_type) = self.integer_value(node, left)?;
                let right = self.factor(*right)?;
                let (right, right_type) = self.integer_value(node, right)?;
                let product = match (left.as_constant(), right.as_constant()) {
                    (Some(scale), _) => right.scaled(scale),
                    (_, Some(scale)) => left.scaled(scale),
                    (None, None) => return Err(Failure::refused(node, Refusal::NonAffine)),
                };
                Ok(Value::Integer(product, left_type.or(right_type)))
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
            let (value, ty) = self
                .env
                .integer_literal(node, literal)
                .map_err(|reason| Failure::refused(node, reason))?;
            return Ok(Value::Integer(Sum::constant(Exact::from(value)), ty));
        }
        if self.tree().has_fixed(node, FixedTerminal::Move)? {
            return Err(Failure::refused(node, Refusal::NoSiteAdmits));
        }
        let Some(place) = self.tree().first_child_with(node, Production::Place)? else {
            return Err(Failure::refused(node, Refusal::NonAffine));
        };
        self.place(place, &[])
    }

    fn call(&mut self, node: NodeId) -> Formation<Value> {
        match self
            .env
            .call(node)
            .map_err(|reason| Failure::refused(node, reason))?
        {
            CallForm::Widening(operand) => self.atom(operand),
            CallForm::Domain {
                row,
                type_args,
                operands,
            } => {
                let mut formed = Vec::new();
                for operand in operands {
                    let value = self.atom(operand)?;
                    formed.push(self.operand(operand, value)?);
                }
                Ok(Value::Relation(Relation::Atom(Atom::Domain(DomainAtom {
                    row,
                    type_args,
                    operands: formed,
                    positive: true,
                }))))
            }
            CallForm::Connective {
                connective,
                operands,
            } => {
                let mut formed = Vec::new();
                for operand in operands {
                    let value = self.atom(operand)?;
                    formed.push(self.truth(operand, value)?);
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
                    _ => return Err(SyntaxViewFailure::InvalidCanonicalTree.into()),
                };
                Ok(Value::Relation(relation))
            }
        }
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
            Value::Relation(_) => Err(Failure::refused(node, Refusal::NonAffine)),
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
        if let Some(declaration) = self.env.used_declaration(pbase)
            && let Some(position) = self.binders.get(&declaration)
        {
            if !suffixes.is_empty() || entry {
                return Err(Failure::refused(place, Refusal::NoSiteAdmits));
            }
            let read = Read {
                root: Root::Bound(*position),
                steps: Vec::new(),
                version: Version::AtPoint,
                domain: self.domain,
            };
            return Ok(Value::Integer(Sum::term(read), None));
        }
        match self
            .env
            .name(place, pbase)
            .map_err(|reason| Failure::refused(place, reason))?
        {
            Name::Constant(value, ty) => {
                if !suffixes.is_empty() {
                    return Err(Failure::refused(place, Refusal::NoSiteAdmits));
                }
                Ok(Value::Integer(Sum::constant(Exact::from(value)), Some(ty)))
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
                let version = self
                    .env
                    .version(&root, entry)
                    .ok_or_else(|| Failure::refused(place, Refusal::Unbound))?;
                let read = Read {
                    root,
                    steps: Vec::new(),
                    version,
                    domain: self.domain,
                };
                self.suffixes(place, read, selected, &suffixes)
            }
        }
    }

    /// A `define`'s expression, substituted where it is named.
    fn define(&mut self, expression: NodeId, suffixes: &[NodeId]) -> Formation<Value> {
        match self.tree().production(expression)? {
            Production::AffineExpr => {
                if suffixes.is_empty() {
                    return self.expression(expression);
                }
                match self.sole_place(expression)? {
                    Some(place) => self.place(place, suffixes),
                    None => Err(Failure::refused(expression, Refusal::NoSiteAdmits)),
                }
            }
            Production::Expr => {
                if let Some(tail) = self.tree().first_child_with(expression, Production::InfixTail)? {
                    if !suffixes.is_empty() {
                        return Err(Failure::refused(expression, Refusal::NoSiteAdmits));
                    }
                    return self.infix(expression, tail);
                }
                let child = self.tree().only_child(expression)?;
                match self.tree().production(child)? {
                    Production::Atom => {
                        if suffixes.is_empty() {
                            return self.atom(child);
                        }
                        match self.tree().first_child_with(child, Production::Place)? {
                            Some(place) if !self.tree().has_fixed(child, FixedTerminal::Move)? => {
                                self.place(place, suffixes)
                            }
                            _ => Err(Failure::refused(expression, Refusal::NoSiteAdmits)),
                        }
                    }
                    Production::Call if suffixes.is_empty() => self.call(child),
                    _ => Err(Failure::refused(expression, Refusal::NonAffine)),
                }
            }
            _ => Err(Failure::refused(expression, Refusal::NonAffine)),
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
        let spelling = self.tree().token_bytes(*token)?.to_vec();
        let row = match spelling.as_slice() {
            b"+defined" => Some("+defined"),
            b"-defined" => Some("-defined"),
            b"*defined" => Some("*defined"),
            b"/defined" => Some("/defined"),
            b"%defined" => Some("%defined"),
            _ => None,
        };
        if let Some(row) = row {
            return Ok(Value::Relation(self.infix_domain(
                expression,
                DomainRow(row),
                left,
                right,
            )?));
        }
        let (left, left_type) = self.integer_value(expression, left)?;
        let (right, right_type) = self.integer_value(expression, right)?;
        let ty = left_type.or(right_type);
        let sum = match spelling.as_slice() {
            b"+" => {
                let mut sum = left;
                sum.add_scaled(&right, &Exact::one());
                sum
            }
            b"-" => {
                let mut sum = left;
                sum.add_scaled(&right, &Exact::from(-1_i128));
                sum
            }
            b"*" => match (left.as_constant(), right.as_constant()) {
                (Some(scale), _) => right.scaled(scale),
                (_, Some(scale)) => left.scaled(scale),
                (None, None) => return Err(Failure::refused(expression, Refusal::NonAffine)),
            },
            _ => return Err(Failure::refused(expression, Refusal::NonAffine)),
        };
        Ok(Value::Integer(sum, ty))
    }

    /// The value `read`'s written suffixes select.
    fn suffixes(
        &mut self,
        place: NodeId,
        mut read: Read,
        mut selected: Selected,
        suffixes: &[NodeId],
    ) -> Formation<Value> {
        let mut position = 0;
        while position < suffixes.len() {
            let suffix = suffixes[position];
            let next = suffixes.get(position + 1).copied();
            let offset = match self.tree().place_suffix(suffix)? {
                PlaceSuffix::Range { .. } => {
                    return Err(Failure::refused(suffix, Refusal::NoSiteAdmits));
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
                .map_err(|reason| Failure::refused(suffix, reason))?;
            match (step, offset) {
                (StepForm::Content(content), _) => {
                    // The same suffix applies again, to the content.
                    read.steps.push(Step::Field(0));
                    selected = Selected::Value(content);
                    continue;
                }
                (StepForm::Element(element), Some(offset)) => {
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
                    read.steps.push(Step::Payload { variant, field });
                    selected = Selected::Value(ty);
                }
                (StepForm::Measure { measure, consumed }, None) => {
                    if position + consumed != suffixes.len() {
                        return Err(Failure::refused(suffix, Refusal::NoSiteAdmits));
                    }
                    read.steps.push(Step::Measure(measure));
                    return Ok(Value::Integer(Sum::term(read), Some(IntegerType::U64)));
                }
                _ => return Err(SyntaxViewFailure::InvalidCanonicalTree.into()),
            }
            position += 1;
        }
        match selected {
            Selected::Value(ty) => match self.env.parts(ty) {
                Parts::Integer(integer) => Ok(Value::Integer(Sum::term(read), integer)),
                _ => Ok(Value::Place(read, ty)),
            },
            Selected::Holder { .. } | Selected::Run(_) | Selected::Pages(_) => {
                Err(Failure::refused(place, Refusal::NoSiteAdmits))
            }
        }
    }
}

/// The number of Bool's `True`, its first variant [PRE-1].
fn true_tag() -> Sum<Read> {
    Sum::constant(Exact::default())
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
