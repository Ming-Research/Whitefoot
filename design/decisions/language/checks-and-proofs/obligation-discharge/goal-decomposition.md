# Goal decomposition

How a Boolean goal is split into its parts and rebuilt from them.

### decision boolean-goal-decomposition
A relation built from truth rows is derived by its members: a negation moves to the atoms, and each case of a disjunction is tried.
- replaced: atomic goal evidence with no decomposition was on main; the owner changed it, because a negated disjunction guard and a conjoined range check were rejected although complete evidence was in hand.

### decision no-formula-synthesis
Composition of arbitrary formulas stays excluded.
- rejected: an agent proposed formula synthesis; the owner rejected it, because a true disjunction fixes neither member.
