//! The product of two integers, one of them a constant expression over the
//! function's const generics [REL-2, CONST-1].
//!
//! At a symbolic instance a const generic is a constant whose value nothing
//! fixes, so a product by it is no multiple by an integer. Every such product
//! is formed here: one a relation writes, one a const expression computes, and
//! the one an exact `*` of the body gives. It is distributed over the other
//! side's terms where one side is a single term, and the product of single
//! terms is one value for its factors, whatever their order and grouping. A
//! product of two sums is one value for the two, not distributed, since that
//! would double the terms at each factor of `(n + 1) * (m + 1) * ...`.

use super::super::super::model::{CheckedType, ConstOperation};
use super::super::number::Num;
use super::values::{Node, ValueId};
use super::{State, StateFailure};

/// `constant + sum coefficient * value`.
type Terms = (Vec<(ValueId, Num)>, Num);

impl State<'_> {
    /// Whether `value` is a const generic no integer fixes or a const
    /// expression that names one, such as an array's length [OP-17, CONST-1].
    pub(crate) fn is_symbolic_constant(&self, value: ValueId) -> bool {
        matches!(
            self.values.node(value),
            Node::ConstGeneric(_) | Node::DerivedConst(_)
        )
    }

    /// The integer `left * right`.
    pub(crate) fn product(
        &mut self,
        left: ValueId,
        right: ValueId,
    ) -> Result<ValueId, StateFailure> {
        let (left, right) = (self.const_computed(left)?, self.const_computed(right)?);
        let (lefts, rights) = (self.affine_parts(left), self.affine_parts(right));
        if let Some(scale) = constant(&lefts) {
            return self.sum(&[(right, scale)], &Num::ZERO);
        }
        if let Some(scale) = constant(&rights) {
            return self.sum(&[(left, scale)], &Num::ZERO);
        }
        let ((single, coefficient), (terms, constant)) = match (single(&lefts), single(&rights)) {
            (Some(left), _) => (left, rights),
            (None, Some(right)) => (right, lefts),
            (None, None) => return self.product_term(vec![left, right]),
        };
        let factors = self.factors_of(single);
        let mut out = Vec::with_capacity(terms.len() + 1);
        for (value, inner) in terms {
            let mut factors = factors.clone();
            factors.extend(self.factors_of(value));
            out.push((self.product_term(factors)?, inner.times(&coefficient)));
        }
        out.push((single, constant.times(&coefficient)));
        self.sum(&out, &Num::ZERO)
    }

    /// The product of `factors`, what each factor of one product is in an
    /// iteration of a problem over two.
    pub(crate) fn product_of(&mut self, factors: Vec<ValueId>) -> Result<ValueId, StateFailure> {
        if !factors.iter().any(|factor| {
            self.integer(*factor).is_some() || matches!(self.values.node(*factor), Node::Product(_))
        }) {
            return self.product_term(factors);
        }
        let mut factors = factors.into_iter();
        let mut product = factors
            .next()
            .ok_or_else(|| StateFailure("a product has no factor".to_owned()))?;
        for factor in factors {
            product = self.product(product, factor)?;
        }
        Ok(product)
    }

    /// `value` with each const expression in it read as what it computes,
    /// exactly in every instance [CONST-1]: a quotient or a remainder stays
    /// one value, of which nothing else is known.
    pub(crate) fn const_computed(&mut self, value: ValueId) -> Result<ValueId, StateFailure> {
        match self.values.node(value).clone() {
            Node::DerivedConst(id) => {
                if let Some(computed) = self.const_expressions.get(&value) {
                    return Ok(*computed);
                }
                let derived = self
                    .types
                    .derived_consts
                    .get(id.0 as usize)
                    .copied()
                    .ok_or_else(|| StateFailure(format!("no const expression {id:?}")))?;
                // Every term of a const expression has the type it has.
                let Some(CheckedType::Integer(ty)) = self.type_of(value) else {
                    return Err(StateFailure(format!(
                        "the const expression {id:?} has no integer type"
                    )));
                };
                let left = self.const_argument(derived.left, ty)?;
                let left = self.const_computed(left)?;
                let right = self.const_argument(derived.right, ty)?;
                let right = self.const_computed(right)?;
                let computed = match derived.operation {
                    ConstOperation::Add => {
                        self.sum(&[(left, Num::ONE), (right, Num::ONE)], &Num::ZERO)?
                    }
                    ConstOperation::Subtract => {
                        self.sum(&[(left, Num::ONE), (right, Num::from(-1))], &Num::ZERO)?
                    }
                    ConstOperation::Multiply => self.product(left, right)?,
                    ConstOperation::Divide | ConstOperation::Remainder => value,
                };
                self.const_expressions.insert(value, computed);
                Ok(computed)
            }
            Node::Sum { terms, constant } => {
                let mut read = Vec::with_capacity(terms.len());
                for (value, coefficient) in terms {
                    read.push((self.const_computed(value)?, coefficient));
                }
                self.sum(&read, &constant)
            }
            _ => Ok(value),
        }
    }

    /// The least and greatest integer a product of `factors` is, each being
    /// in the range its type gives it; `None` where one has no such range.
    pub(crate) fn product_range(&self, factors: &[ValueId]) -> Option<(Num, Num)> {
        let mut range = (Num::ONE, Num::ONE);
        for factor in factors {
            let (low, high) = self.exact_range(*factor)?;
            let corners = [
                range.0.times(&low),
                range.0.times(&high),
                range.1.times(&low),
                range.1.times(&high),
            ];
            range = (corners.iter().min()?.clone(), corners.iter().max()?.clone());
        }
        Some(range)
    }

    fn exact_range(&self, value: ValueId) -> Option<(Num, Num)> {
        match self.values.node(value) {
            Node::Binder(_) => None,
            Node::Product(factors) => self.product_range(factors),
            Node::Sum { terms, constant } => {
                let mut range = (constant.clone(), constant.clone());
                for (value, coefficient) in terms {
                    let (low, high) = self.exact_range(*value)?;
                    let (low, high) = if coefficient.is_negative() {
                        (high, low)
                    } else {
                        (low, high)
                    };
                    range = (
                        range.0.plus(&low.times(coefficient)),
                        range.1.plus(&high.times(coefficient)),
                    );
                }
                Some(range)
            }
            _ => self
                .range_of(value)
                .map(|(low, high)| (Num::from(low), Num::from(high))),
        }
    }

    fn affine_parts(&self, value: ValueId) -> Terms {
        if let Some(constant) = self.integer(value) {
            return (Vec::new(), constant);
        }
        match self.values.node(value) {
            Node::Sum { terms, constant } => (terms.clone(), constant.clone()),
            _ => (vec![(value, Num::ONE)], Num::ZERO),
        }
    }

    fn factors_of(&self, value: ValueId) -> Vec<ValueId> {
        match self.values.node(value) {
            Node::Product(factors) => factors.clone(),
            _ => vec![value],
        }
    }

    /// The one value of the product of `factors`, none a constant or a
    /// product.
    fn product_term(&mut self, mut factors: Vec<ValueId>) -> Result<ValueId, StateFailure> {
        factors.sort_unstable();
        Ok(self.values.intern(Node::Product(factors)))
    }
}

/// The integer `terms` are, where they are one.
fn constant((terms, constant): &Terms) -> Option<Num> {
    terms.is_empty().then(|| constant.clone())
}

/// The one term `terms` are a multiple of, with its coefficient.
fn single((terms, constant): &Terms) -> Option<(ValueId, Num)> {
    match terms.as_slice() {
        [(value, coefficient)] if constant.is_zero() => Some((*value, coefficient.clone())),
        _ => None,
    }
}
