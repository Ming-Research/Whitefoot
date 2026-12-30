# Range facts

Bounded facts over many elements of storage, how they are written, carried across calls, joins and writes, and how they are proved.

### decision range-fact-two-binders
A range fact binds one or two variables over any relation a contract may state.
- rejected: an agent proposed arbitrary nesting or alternation of quantifiers; the owner rejected it, because the facts the level cascade and scatter producers need are pointwise or pairwise, and every further binder multiplies the instances a derivation forms.
- rejected: an agent proposed three or more bound variables, such as distinctness within each segment; the owner rejected it, because a left inverse over two variables states the same distinctness at a fraction of the instances.

### decision fixed-range-derivation
One fixed derivation proves a range fact and every other obligation: instances at the values the problem's own reads select, cases, integer equality solving, read congruence and elimination.
- rejected: an agent proposed an SMT solver with quantifier instantiation; the owner rejected it, because each step of the fixed derivation is bounded by what the problem already holds, so it searches nothing and always ends.
- rejected: an agent proposed written instances for every obligation, as a certificate gives a loop; the owner rejected it, because a preservation proof would restate at every write instances the problem's own reads already select.
- replaced: a separate range judgment beside ordinary entailment and an affine family was on main; the owner changed it, because a fact one of them held could not be used by another, and a range clause elsewhere in a function changed verdicts on ordinary goals.

### decision operand-reads-select-range-instances
Range instantiation counts reads reached through the operands of a row value in the problem [DER-1].
- rejected: an agent proposed counting only reads named directly in the goal, facts or opened definitions; the owner rejected it, because a condition on a computed truth value would lose the range instance for the element that its computation reads.

### decision some-arm-facts-survive-joins
A fact of only some inputs of a join stays a fact after it under the condition that one of those inputs was taken.
- replaced: dropping every fact some arm lacks was on main; the owner changed it, because a loop that calls a length-preserving helper in one arm, as v2h's slot move does, needs the helper's ensures on its back edge.

### decision range-problem-size-ceilings
The derivation runs to completion, and only the problem's size is bounded: more than 4096 atoms, or 256 instances of one fact, is not proved and names the ceiling.
- rejected: an agent proposed ceilings on the branches a derivation opens and the inequalities one elimination holds; the owner rejected it, because both count work that depends on the split and elimination order, so two checkers could accept differently.

### decision an-exclusion-counts-its-expression
An exclusion of values counts one atom for its expression and one for each distinct value it excludes.
- rejected: an agent proposed counting the excluded values alone, as the new checker did; the overseer rejected it for the owner, because the count would differ from the language's then, and the Lean model's count and its proofs would change.

### decision tighten-literals-then-rational
The theory tightens each inequality a literal forms over the integers, a bound whose end a `!=` excludes included, then asks only for a rational solution.
- replaced: tightening an inequality only by the common divisor of its coefficients was on main; the overseer changed it for the owner, because the natural form of growing a full container was refused and a writer had to know to write `< 1` for `== 0`.
- rejected: an agent proposed treating only the ends of a type's range as strict where a `!=` excludes them; the overseer rejected it for the owner, because it is a special case and still gives no strict bound from `x >= 4` and `x != 4`.
- rejected: an agent proposed tightening at every elimination step; the owner rejected it, because elimination that also tightens what it derives refutes some sets in one order and not another, an order the specification does not state.

### decision integer-equality-solving
The theory solves a set's equalities over the integers, by integer changes of variables, so its verdict depends only on the set of literals and a contradiction stays one as literals are added.
- replaced: solving only the equalities that already had a unit coefficient was on main; the owner changed it, because which had one depended on the solving order, so `x == 3z, x == -2y, x == 3` was refuted in one order and open in the other.
- rejected: an agent proposed stating an order of solving in the specification; the owner rejected it, because a verdict would then depend on where the walk places each literal, and an added literal could undo a refutation.
- rejected: an agent proposed solving equalities over the rationals with each literal tightened in the problem's own atoms; the owner rejected it, because it loses refutations such as `i == 2k, j == 2m + 1, i == j`.

### decision split-on-any-open-item
A case is tried on any open item but a join's choice, which is probed and never split, so no order of trying changes the verdict.
- replaced: leaving unsplit a pair kept apart at two positions was on main; the owner changed it, because a refutation was found for a pair differing at one position and not at two, and a pair at strided indices was split again without end.
- rejected: an agent proposed a split order stated in the specification; the owner rejected it, because it would fix the checker's search and keep these differences.
- replaced: splitting on a join's arms as on any other open item was on main; the owner changed it, because the arms of consecutive joins multiply, while a join's recorded bounds and its probed choice give what the proofs need.

### decision bool-guard-is-true
A relation tests a `Bool` only as `e is True` or `e is False`, in every place a relation stands, and an `if` on a `Bool` gives each block that value.
- replaced: a bare Bool expression as a guard, a requirement or an invariant was on main; the owner changed it, because the variant relation `e is True` made it a second spelling of the same condition.
- rejected: an agent proposed payload-free variant constructions as comparison operands; the owner rejected it, because it keeps every guard a comparison but refuses the form the writer tests at run time.
- rejected: an agent proposed making payload-free variants named constants, or a Bool literal or integer tag; the owner rejected it, because constants serve no other need, and a literal or tag reverses the chosen data model.

### decision storage-copy-reads-source-version
A copy out of storage is the value the source held at the copy, and later writes of either place change only that place.
- replaced: a copy out of storage with unknown contents was on main; the owner changed it, because a stored order read with `let item = order^[k];` and matched must keep the relation between the matched payload and the fact stated over `order`.
- rejected: an agent proposed treating the copy as its source; the owner rejected it, because a write to the copy would then be taken for a write to the source.

### decision range-facts-cross-calls
A range fact crosses a call both ways: as the callee's requirement, owed at the call, and as its postcondition, owed at each selecting exit and taken by the caller.
- rejected: an agent proposed range facts that cross a call only as requirements, with the fill constructors' contents as a separate source; the owner rejected it, because a producer's facts then never leave it, so a validating walk could not be one function several passes call.

### decision routed-range-postcondition-selection
A routed postcondition is skipped at a return whose value is known to hold another variant, and is owed at every other reached return and at an error exit for an `Err` route.
- rejected: an agent proposed skipping only a construction of another variant; the owner rejected it, because it would owe a payload fact at a return of a value known to hold no payload of that variant.

### decision range-postcondition-must-select
An inhabited instance must select each of its range postconditions at some reachable exit.
- rejected: an agent proposed accepting an unselected range postcondition as vacuous; the owner rejected it, because a postcondition no exit selects promises a caller nothing and is a writer's mistake, such as a route that names the wrong variant.

### decision own-parameters-are-read-at-entry
A postcondition reads an `own` parameter, and every place below it, as the value its caller passed.
- replaced: refusing a written place rooted at an `own` aggregate parameter was on main; the owner changed it, because the value the caller passed stays a value after the call consumes its storage, so a promise about it needs no entry version of the storage.

### decision entry-storage-of-written-references
A range postcondition may read `entry(p)` storage of a reference parameter whose row writes through p, each selection denoting its entry version.
- rejected: an agent proposed admitting only exit reads; the owner rejected it, because an ordinary reserve helper must relate its exit elements to the elements it received without exposing its body.

### decision unchanged-element-conclusion
A range postcondition may conclude `P unchanged` for an element projection rooted at a written reference parameter, with no equality required of its type.
- rejected: an agent proposed expanding executable equality into projections, or a two-sided element relocation relation; the owner rejected it, because a generic append helper must keep facts about elements that own boxes and have no value equality.

### decision unchanged-by-whole-selection-read
`P unchanged` equates the whole selection's value at the two moments, so an element assigned its entry value whole satisfies it, and a known one gives the reads below it.
- rejected: an agent proposed comparing every field value; the owner rejected it, because one equality of the whole selection already says it, whatever its type.
- replaced: counting any write as a change, an array copied and assigned back included, was on main; the owner changed it, because it needs a rule of its own to tell a write from a change and refuses safe programs whose contents are equal.

### decision caller-expands-unchanged-lazily
At the caller, an `unchanged` conclusion gives only the reads the problem has of its selection and of the paths below it, within two instantiation rounds and the derivation's ceilings.
- rejected: an agent proposed expanding every possible projection at once, or adding instantiation rounds; the owner rejected it, because a caller needs only the projections it reads, and a generic instance's projections follow its element type.

### decision range-type-invariants
A struct may declare a range fact over its own stores as a type invariant, owed and assumed at exactly the sites any type invariant is, the parts that carry it included.
- replaced: live storage carrying no range fact across passes was on main; the owner changed it, because a structure whose writers keep a pointwise relation could not state it where used, and the experiment compiler refused every caller of Snowghost's sibling move.

### decision placed-window-writes
A window operation writes its window with the content its row gives, so every element it leaves in place keeps its value and the one it puts in is known at its index.
- replaced: forgetting the window at every window call was on main; the owner changed it, because a writer that appends cannot otherwise show that the element it appended satisfies a fact over the store.

### decision take-back-hands-over-element
The value `take_back` returns is the element the window held at its last index before the call, with all that was known of its fields, variant and owned parts.
- replaced: taking `take_back`'s result as new storage with unknown contents was on main; the owner changed it, because a writer that moves a prepared element from one store to another had to rewrite every field it had already proved.

### decision generic-range-clause-instances
In a generic function a relation, a type parameter's invariant included, is formed at the symbolic instance, and again at each concrete instance, where `==` is value equality.
- rejected: an agent proposed refusing range clauses over a type parameter's values; the owner rejected it, because the fill constructors' contents would then stay a rule of their own.
- rejected: an agent proposed a bound that admits only integer types; the owner rejected it, because a generic container's elements need not be integers, and value equality keeps `result[k] == value` meaningful for every equality type.
- rejected: an agent proposed a rule only for the fill constructors, their elements taken as copies of the value; the owner rejected it, because a user's generic function stating `result[k] == value` would still say nothing for a struct.
- replaced: refusing an invariant on a type with type parameters was on main; the owner changed it, because a generic container's own fields need relations as any type's do, and forming them is what a generic function's contract already does.

### decision range-clauses-judged-at-symbolic-instances
All a range clause owes is judged at a generic function's symbolic instance too: a call's requirement, a loop invariant, a postcondition and its selected exit.
- rejected: an agent proposed asking a range postcondition for a selected exit at concrete instances only; the architect rejected it for the owner, because FN-2 makes such a judgment at every instance and REL-5 condition 7 names no kind of postcondition apart.
- rejected: an agent proposed judging all of these at concrete instances only; the overseer rejected it for the owner, because a wrong clause would be reported only when someone used the function at a concrete type, and the specification would need a second rule that sets `forall` apart.

### decision sibling-field-writes-keep-values
A write below an element keeps the values of the element's other fields and of every other element.
- rejected: an agent proposed treating every write below an element as replacing the whole element; the owner rejected it, because two declared fields are disjoint storage, and a stored inverse must survive a write of a sibling field such as a block's position.

### decision variant-tag-integer-read
The variant an enum value holds is an integer, numbered in declaration order, and a payload read of a variant is defined only where that integer is the variant's.
- rejected: an agent proposed a separate finite case split per variant; the owner rejected it, because with an integer read the equality solving, read congruence and order-free splitting apply to variants with no new kind of open item.
- rejected: an agent proposed struct fields and `Box` content first, with enum payloads later; the owner rejected it, because the reported stored inverse, Snowghost's sibling move, reads its order through an enum payload.

### decision two-instantiation-rounds
Instantiation runs twice, the second round using first-round instances' reads for tuples and their comparisons and those of their opened definitions for families.
- rejected: an agent proposed limiting the second round to reads selecting tuples; the overseer rejected it for the owner, because a nested quotient would need an explicit intermediate bound.
- rejected: an agent proposed one round with a diagnostic pointing at the other spelling; the owner rejected it, because a writer's verdict would then depend on which of two equal spellings it chose.
- rejected: an agent proposed rounds until no new read appears; the owner rejected it, because that bounds work only by the ceilings, while a second round stays a fixed step that ends.

### decision match-exclusion-gaps
An open exclusion is tried by the sorted integer gaps between the values it excludes.
- rejected: an agent proposed an independent binary split for each excluded equality; the owner rejected it, because those enumerate combinations that contradict each other, while the gaps cover the exact complement with one more case than listed values.

### decision variant-relation-is-v
A range guard or conclusion may state that an enum datum holds a variant, `e is V`, or does not, `e is not V`.
- rejected: an agent proposed `e == V` and `e != V`; the owner rejected it, because `==` is the one value equality, and a tag comparison under it would hold between unequal values of one variant.
- rejected: an agent proposed a pattern form such as `e is V(..)` or `matches(e, V)`; the owner rejected it, because a range clause reaches payloads through `.V.f` and binds nothing, so the parentheses would suggest a binding that does not exist.
- rejected: an agent proposed an integer tag term such as `e.tag == 2`; the owner rejected it, because it exposes declaration order to writers.

### decision conclusions-own-definedness
Each conclusion of a range clause holds where its own reads and the reads of the clause's ranges and guards are defined, not the reads of the other conclusions.
- replaced: one shared definedness condition for each clause instance was on main; the owner changed it, because a clause listing each branch variant's target bound was accepted and claimed nothing, since no element holds every variant.
- rejected: an agent proposed asking writers to split such a clause into one clause per variant; the owner rejected it, because it multiplies instances and leaves the vacuous form silently accepted.

### decision range-reads-need-valid-references
Each read of a range clause names a live variable through valid references; only a subscript out of range or another variant's payload makes a conclusion state nothing.
- replaced: a guard's or conclusion's read through an ended reference stating nothing was on main; the overseer changed it for the owner, because a wrong condition would pass silently, ordinary invariants refuse the same read, and REF-2 would need an exception.

### decision impossible-conclusion-error
A conclusion whose instance needs two variants of one element, or a variant its guard excludes, is a hard error, elements being compared only as identically written projections.
- rejected: an agent proposed accepting the vacuous conclusion silently; the owner rejected it, because it hides a writer's mistake such as `code[j].Jump.t < code[j].Branch.t`.
- rejected: an agent proposed deciding which index terms name one element; the owner rejected it, because two subscript terms that are merely equal would need the derivation to decide equality.

### decision payload-binder-referent
The referent of a payload binder that a `match` through a reference binds is the matched value's payload projection.
- rejected: an agent proposed requiring the payload to be copied into an own-mode binding first; the owner rejected it, because it refuses the natural form, which branches on the variant and uses the field, for a value the state already holds.

### decision certificate-proves-body-invariants-again
In a separation judgment a member's own invariants, what its calls ensure and what its operations give count only where what they rest on is derived without an earlier member's facts.
- rejected: an agent proposed never using the body's invariants in such a certificate and taking operand ranges from the type; the owner rejected it, because it refuses more loops whose writes are apart, such as one whose inner `y <= r` one iteration proves alone.
- rejected: an agent proposed never using what a call ensures in such a certificate; the owner rejected it, because it refuses loops with no fault, such as one whose call's requirements one iteration proves alone.
- rejected: an agent proposed taking the result of every operation with a domain as unknown in such a certificate; the owner rejected it, because it refuses common correct loops, such as one that computes `k + 1_u64` and writes at that index.
