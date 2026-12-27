# Certificate fold

How a written certificate scaled by a named multiplicity folds its degree-two products back into affine terms.

### decision fold-matches-by-value
A multiplied step's products fold to the exact multiplications whose two operands have the same values, whatever names hold them, and a step with a product that folds to none is refused.
- replaced: matching the operands by their declarations was on main; the owner changed it, because values are identified by what computed them, so a stride copied or computed twice is one value and needs no name of its own to match.

### decision unsigned-multiplicities-only
A named multiplicity must have an unsigned type.
- rejected: an agent proposed signed multiplicities; the owner rejected it, because a signed one would need its own nonnegativity obligation at the scaling step, and no program checked so far has needed one.

### decision one-monomial-per-fold
A product operand may itself be a product, and a multiplied step folds each product as it stands, expanding none.
- rejected: an agent proposed expanding product operands; the owner rejected it, because expanding can exceed degree two or replace a provable affine residual with one that cannot be proved.
