# Part L9 of the Lean model: the one derivation

Item 497 (L9) models the one derivation of chapter 11 of
`spec/next/kernel-spec.md`, DER-1 to DER-3, in the library `Whitefoot` in
`proof/`: `Whitefoot/Problem.lean` (the problem and its meaning),
`Whitefoot/Theory.lean` (step 3), `Whitefoot/Derivation.lean` (steps 1, 2
and 4, the outcome, the ceilings and the basis) and
`Whitefoot/DerivationStatements.lean` (seventeen statements in
`Whitefoot/theorems.txt`: eleven of DER-1 to DER-3, and six joints between
the pieces their proofs are split into). This note records the three
readings the model takes where the rules leave something open, what the
model hands to the parts that will form its problems, which problems
stand in for conformance cases until they can, and how the proofs of the
statements are split and handed over. It is a design record; it is
deleted with `spec/next/` at the switch (C13).

## The derivation as the model runs it

```mermaid
graph LR
  P[problem: facts with conditions, type ranges, join bounds, range facts, reads, versions, joins, the obligation] --> D1[step 2: open definitions]
  D1 --> I1[step 1: instances, round 1]
  I1 --> D2[step 2]
  D2 --> I2[step 1: round 2 at the first round's reads]
  I2 --> D3[step 2]
  D3 --> C{DER-2: over 4096 atoms or 256 instances of one fact?}
  C -- yes --> O[over a ceiling]
  C -- no --> S[step 4: settle each branch by probing joins and asserting entailed instances, then split an open item]
  S --> R[proved / refuted / open naming the undecided joins]
```

Every order the rules leave free is a parameter of the model (`Strategy`,
`TheoryChoice`): which equality, or which pair of reads ready to be made one
value, is solved next, interleaved as the choice picks them, and for which
atom; which atom Fourier-Motzkin elimination removes next; which join choice
a round of probing tries next; and which open item a branch is split on. The
model fixes none of them; that none changes the outcome is the statements
`DerTheoryChoiceFree` and `DerChoiceFree`, and the fixtures run each problem
under three strategies, the first, last and middle of every choice, and
require one outcome.

The derivation is total without a step count. Step 2 stops once a pass
opens nothing or the problem passes 4,096 atoms, which is DER-2's ceiling.
Before step 4 the model fixes the list of every item a branch can hold (the
combinations, exclusions and disequalities among every literal a branch can
gain, each definition, each pair of reads of one version and shape, and the
disequality of each position where such a pair differs); a branch gains
literals only from that list, and a split removes its item, so the
recursion is on the number of items not yet split. An item met again in a
branch after its split counts as split, its case already being a literal.

## Three readings

The rules leave three things open. The model takes one reading of each,
stated in the doc comment of `Derivation.lean`; whether a rule should state
it is for the item that owns chapter 11. This work changes no rule.

- **(a) The order of steps 1 and 2.** Step 1 forms instances "after step 2
  has added every definition", and step 2 opens every value "its instances"
  name. The model opens definitions, forms the first round of instances,
  opens again, forms the second round at the reads of the first round's
  instances, and opens again. DER-2's atoms are counted after the last
  opening, its instances over both rounds.
- **(b) A fact's condition.** STATE-1 gives each fact "the condition, over
  the branches taken, under which it holds" and leaves its form to the
  state. The model writes a condition as selector equalities, one for each
  join it depends on and the case that join took (decision
  `joins-record-their-bypasses` names `selector == arm`), and a fact with a
  condition holds in a branch once the branch's literals entail its
  condition, as an instance's premises are entailed. So no join's choice is
  split for a fact's condition, as DER-1 step 4 requires. A selector is the
  form of a condition, not a value, so a well-formed problem
  (`Problem.WellFormed`) names it only in the conditions of facts and of
  other joins' cases, each time as an equality `selector == k` that selects
  one of its join's cases; the statements speak only of such problems.
- **(c) The negation of an owed range clause.** REL-1 gives a range clause
  the meaning of a bounded `forall`, REL-6 makes its instance an
  obligation, and DER-1 says only "the obligation's negation". The active
  specification says it (`spec/kernel-spec.md`, "An owed clause holds when,
  for fresh bound variables within their ranges whose guards hold, each
  conclusion follows wherever every read it depends on is defined"); the
  draft does not. The model negates a clause as fresh atoms for its bound
  variables, each within its half-open range, every guard holding, and the
  disjunction over the conclusions of that conclusion's own reads defined
  (REL-4, decision `conclusions-own-definedness`) and the conclusion false.
  Its outcome proved equals deriving each conclusion apart. For refuted, the
  clause is added as a range fact that step 1 instantiates.

Two smaller points are read the same way and stated where the model makes
them: DER-1 step 4 holds a read pair apart by "a strict comparison among the
literals"; over the integers every bound `e <= 0` is the strict comparison
`e - 1 < 0`, so the model takes `e - 1` as its sides' difference. A read of a
written version strictly above the written place is a value of its own:
relations read integers, and a value above a place is an aggregate.

Where the rules say it, the model follows their words rather than a
narrower set:

- **A family's values.** Step 1 instantiates a family "at each value that a
  literal compares the fact's value with". The model takes every literal of
  the problem: the facts with no condition and the obligation's, the join
  bounds and type ranges (step 4 names both as literals), the conditions and
  conclusions of the facts with a condition, the instances, the cases of
  every definition and join choice opened, and the comparisons inside a
  combination.
- **The unchanged atom.** Step 2's last sentence, "an unchanged atom is the
  equality of the two versions' whole reads [MSR-3]", is the literal
  `same v p v' p'`: the read of `v` along `p` and the read of `v'` along `p'`
  equal as whole values, every path below them reading the same content.
  The theory step makes a read below the one and a read below the other
  along one rest of the path one value, as it makes two reads of one version
  one value, and finds a negated unchanged atom contradictory where its two
  reads are one read or the atom over them is a literal. It is what L7's
  `Rel.unchanged`, the relation `P unchanged`, becomes.
- **A domain atom's components** are values, affine expressions, so an
  instance's components are its tuple's values and two instances' atoms
  clash only where their components are equal.
- **Near.** A join's choice is near when a value it names is named by a
  literal of the branch, by an instance, by a definition of a written
  version or of a computed truth value, open or not, which names its value and the values its cases name,
  or by two reads that are an open item at the problem's root, which name
  themselves and their subscripts' values. The model finds those pairs once,
  at the root before probing (`Elab.ctx`, `Ctx.openPairAtoms`). A value is
  named only where its atom occurs (`Ctx.nearAtoms`): an atom the solutions
  make one value with a near one is not near through it. So the near atoms
  only grow along a branch. A choice names the value it defines, the values
  its join's inputs' facts name and the values all of its cases name, its
  selector apart, a condition counting as a fact of its input; the model
  fixes them when the choice is opened (`openChoice`), so a case probing
  drops still counts, as the inputs it stands for do not change.
- **A family's values from an exclusion.** An exclusion or membership
  compares its expression with each member of its set.
- **Reads in a fact's subscripts.** A range fact's read may be subscripted by
  its earlier reads, as in `inv[perm[k]]`; an instance replaces them in
  order, and REL-1's meaning gives each its value the same way.

Three smaller readings, each the narrower one, stated where the model makes
them (`derive`, `elaborate` and `Problem`):

- The outcome is over a ceiling when the obligation's problem, the one with
  its negation, exceeds one. The problem with the obligation in its place,
  asked only for refuted, is not refuted where it exceeds one.
- The second round of instances forms the tuples every bound variable of
  which a read of the first round's instances selects, not tuples that mix
  those values with the first round's.
- A join's bounds are the forms `F <= c` that STATE-4 records, so a bound
  holds no combination, disequality or exclusion to split.

DER-1 step 4 argues that the order of splits and probes does not change the
outcome from three facts: a set stays contradictory when literals are added,
the values that make a choice near only grow along a branch, and every split
covers its item's cases. As first drafted, the step made a choice near through
the items still open in the branch, which do not grow: item 803 found
well-formed problems whose outcome the order changed, and the step was
amended. [DER-1-ORDER.md](DER-1-ORDER.md) records the problems, their causes,
the readings compared and what a proof of `DerChoiceFree` needs. The
testing's `nearSelector` and `nearTwoJoins` exclude every case of a join at
once, through a fact about its selector or a second join whose cases hold
`s >= 2` and `s <= -1` over its selector `s`, while nothing names a value of
that join, so no probing reaches its choice. Both are outside
`Problem.WellFormed`, which `DerChoiceFree` and `DerBasisWithinDerivation`
take as a premise; item 840's proof of `DerChoiceFree` does not use it. Within it, a condition on a selector excludes all of that
join's cases but one, and excluding the remaining case needs a literal over a
value that case names, which makes the choice near; this is an argument, not
a proof.

## What the other parts hand to this one

L9 defines the layer the derivation reads and imports no other part. Part
L7, the relation language, is on main (PR676). L9 still does not import it,
because L7's relations become L9's literals only with what two other parts
give:
- the versions each read is of and the conditions each fact holds under,
  which are part L8's state;
- the meaning of a `call` term or a `defined` row, an operation table row,
  which is part L5's.

What joins them:

- **L7's derivation interface.** L7 states the derivation it needs in
  `proof/Whitefoot/Contract.lean`:
  - `structure Derivation (σ : RelSetting)`, with `State`, `derives` and
    `models`;
  - `DerivationSound σ D`, what is derived holds in every frame the state
    describes.

  Its statements `FormalBindingRefines` and `OwedInstancesHold`
  (`RelStatements.lean`) take `DerivationSound σ D` as a premise. Part L8's
  `stateDerivation` fills the structure with the derivation of the next
  section.

### The problem of a state's obligation (#1205)

`Whitefoot/ObligationProblem/` holds the map from part L8's state and an
obligation to a `Problem`, and `ObligationProblem.derives`, which asks
`deriveCanon` of it. `Translate.lean` gives the map:

- a `Rel.cmp` on integers by DER-1 line 2's rewriting (`cmpLit`), a value
  equality as its parts' comparisons, `Rel.isV` as a comparison of the tag,
  and `Rel.truth1` and `Rel.truth2` as the truth rows;
- the truth value a comparison, a truth row or a domain query computes: its
  relation holds exactly where its tag is `True`, by a `TruthDef` (`truthTr`)
  and a link from its atom to the tag (`tagTr`). A value that exists only on some branches
  has this under its own condition (`Env.openedAt`), and a join of such values
  has it in the case of the input that computed it (`joinTr`);
- where a join was reached, by the condition the state records for it: each
  case the join did not take under that condition, its bypass included, says
  that the condition's atom is 0 (`leftOut`), and a fact under the condition's
  selector equalities says that the atom is 1 (`joinedFact`). So once an outer
  join's input is known, a join nested in that input is probed among its own
  inputs alone;
- a domain query and `Rel.defined` as domain atoms, and as their value where
  every operand is constant (`domLit`);
- a range clause as a `Schema`, or as the goal `Goal.clause`;
- each value and version of the state as a version of the problem, its writes,
  joins and constructions as `VerDef`s, and each read as a `Read`;
- a version a call leaves as a write of an unknown value at the leading fields
  its effect row, or its operation table row, writes below
  (`Env.keptFields`), so that the root's other fields keep what they held;
- a read through a reference with several targets as one fact for each input of
  a join, under the condition that it was taken, and one for the whole condition
  of each target, which nested joins make of several inputs, beside the
  disjunction of all;
- `unchanged` of a reference's referent, or of a part of it, as the equalities
  of the integers both versions hold there;
- a fact's condition as comparisons with the joins' selectors, and a fact
  routed on a result's variant under that variant;
- a goal with the condition under which its reads are defined, so that an
  undefined read is not derived.

`StateDerivationSound` proves `DerivesSound` of it for every setting that
meets `StateLaws`. `ValueDerivationSound` is the same for a clause over the
state's own values, which answers chapter 7's questions about a loop head's
identities. `TheoryFieldsSound` proves the laws of a setting's `theoryContra`
and `theorySup` where they are `contra` and `sup` (`Theory.lean`), which run
DER-1's theory step on the relations. `Fixtures/DerivedObligations.lean` has a
derived obligation and a false neighbour for each form above.

What the translation does not say:

- **That an earlier version holds a value.** A state says of the names an
  obligation reads that each holds a value of its type. It says this of no
  version a write has replaced. A range fact over the version before a write
  is used at an index where the element is defined there [REL-4], which needs
  that version to hold a value. So the fact is lost after a write in one arm
  of a branch and after a write through a reference, though DER-1 derives it.
  A write that is no join's input and goes to a binding is not affected: the
  new version is defined as the old one with one place written. #1939 owes
  the missing statement. The guards marked `limit` in `ArmWrite` and
  `References` (`Fixtures/DerivedObligationsTesting.lean`) then become
  `derived`.
- **A read through a joined reference inside a relation.** Part L8's read map
  gives `r^` in a relation a value of its own where `r` has several targets
  (`valuesFor`), and nothing ties that value to the targets. `let c = r^;`
  reads them, and facts of `c` are derived. #1939 owes the map. The
  guard marked `limit` on `joined` in `References` then becomes `derived`.
- **Two values equal as a whole, as the goal.** The equality of two values,
  neither known to be an integer, gives as a fact the equalities of the
  integers both hold. The converse, that values with equal integers are equal,
  needs laws of `eqValue` that `StateLaws` does not state (#1880). The guard
  marked `limit` in `ValueEquality` then becomes `derived`. An owed `unchanged`
  of a referent that is no integer is such a goal where the state names its two
  versions apart. As a fact the equality covers the fields and the tag, and no
  element or measure below them.
- **What a call keeps elsewhere.** `Env.keptFields` reads a plain reference
  with one target. A target reached through a subscript keeps what lies apart
  from the fields before the subscript, and nothing where there are none. A
  reference with several targets, and a write to a window through a captured
  range (`Ver.slots`), give their version no definition. #1939 owes these.
- **Element counts.** A state holds one count of each reference
  (`State.lengthNode`), but each selection through a choice of a loop head
  adds a guarded copy of it. The problem states that the copies of one count
  through one choice are equal (`countFacts`).
- **The definedness of a range inside later ranges.** `r^` alone, where `r` is
  a range, is no value, so its definedness is taken from the reference
  (`rangeReferent`), which the obligation's premise says is valid. Under the
  binder of an earlier range of the same clause it is not derived.
- **What has no translation.** A relation the map has no form for is left out
  where it is a fact and refused where it is the goal, so a gap refuses an
  obligation and never proves one.
- **A loop's header version.** `verTr` gives a header version no definition,
  so a problem does not say that a part no step of the body changes is what it
  was when the loop was entered [STATE-5]. No form of `VerDef` serves: a
  write changes one place at one offset, where a changed place such as `w[*]`
  is an element at any. `HeaderVersionReads` states what the version keeps, of
  the parts of the stored content and not of the reads a problem names, and
  [LEAN-L8.md](LEAN-L8.md#changed-places-that-name-a-part-of-a-window-item-1903)
  says what a definition still needs (#1939).
- **L5 and L11.** A result fact's family and `when G:` clause (OP-17) and an
  invariant carried to a part (INV-2) are `Schema`s: a family names its value
  in `family` and has the one bound variable `j >= 0`.

## Which problems stand in for which cases

No conformance case runs through L9 alone: forming a problem from a program
needs parts L2, L7 and L8.
`proof/Fixtures/Derivation.lean` writes the deciding obligation of these
cases by hand and checks its outcome with `#guard`, under three strategies:

| Problem | Stands in for | Outcome checked |
| --- | --- | --- |
| `twoX` | chapter 11's row `x != 2` and `2x != 4` | proved; the basis decides it |
| `range2` | `range2-neg-ordinary-disjunction`, the call `need(x: x)` | proved |
| `rows216` | #216, a write under another outer subscript, the fact read at an equal subscript | proved |
| `writeUnder` with `k < l` | `state3-pos-a-write-under-another-outer-subscript-keeps-the-fact` (not yet in the ledger) | proved |
| `writeUnder` with `k <= l` | `state3-neg-a-write-at-an-equal-inner-subscript-reaches-the-fact` (not yet in the ledger) | open |
| `msr3` | `msr3-neg-a-boundary-row-carries-no-measure-through-the-slot`, `take_back` after `place_back` | proved; not redundant |
| `op5` | `op5-neg-redundant-literal` (target reject OP-5) | redundant |
| `fn8` | `fn8-pos-offset-range-lengths-are-equal` (target run, exit 0) | proved |
| `sharePos` | `share1-pos-frozen-range-read` (target run, exit 7), the postcondition of `fill` | proved |
| `shareNeg` | `share1-neg-frozen-range-wrong-value` (target reject DER-1) | refuted |
| `innerRange` | a clause whose range is strictly inside its read's definedness | proved |
| `domXor` | a range fact with a domain atom of its bound variable, instantiated at two values | open, not proved by a false clash |
| `sameRead`, `sameGoal` | `P unchanged` after a call, and owed | proved |
| `nearByDef` | a joined value named only by an open definition's case | open, no join undecided |
| `famCond` | a family instantiated at a value only a fact with a condition names | the state is contradictory |
| `famExcl` | a family instantiated at an exclusion's member | proved |
| `nearOrder` | a join's choice near through a definition whose case is among the literals | proved in every order; the state is contradictory |
| `nestedRead` | `forall (k in 0..2): a[b[k]] == k` read at `b[0]` and `b[1]` | open; the state is not contradictory |
| `nearSelector` | a fact about a join's selector, which no state has | not well formed |
| `twoJoins` | a join's cases conditioned on another join's selector: by `s >= 2` and `s <= -1` (`nearTwoJoins`), by `s == 2`, and by `s == 0` and `s == 1` | not well formed, not well formed, well formed |
| `nearBounds` | a join whose bounds exclude every case, near only through a definition's case | proved; the state is contradictory |
| `nearProbe` | a join excluded only by a literal another join's probe adds | proved; the state is contradictory |
| `nearSubscript` | a join near through the subscript of a read whose pair is open at the root | proved; the state is contradictory |
| `paramNear` | a joined value named only by a fact under a condition, beside an equality solved with a parameter | open, naming join 7; the state is not contradictory |
| `nearDropped` | a join of three cases near only through a value of a case probing drops | proved; the state is contradictory |
| `dupRead` | two reads of one atom, one of them paired: a pair's cases name the subscripts of the reads paired | open, naming join 7 |

Every other problem there is checked to be well formed, so each is one the
statements speak of. The last six rows are in
`proof/Fixtures/DerivationStatementChecks.lean`, each well formed and checked
under seven strategies; each had two outcomes before the fixes below.

`proof/Fixtures/DerivationTesting.lean`, written by the testing, checks the
model against REL-1's meaning evaluated at every point of a box that holds
every value a problem's ranges allow: the theory step over 455 sets of
literals under five orders (soundness, order, monotonicity), integer
solving, tightening and Fourier-Motzkin against integer and rational points,
the derivation over 330 integer problems and 25 problems of a join (one
outcome in three orders, no point against proved or refuted, the
contradictory state and the basis), a two-variable range clause, a read
below a written aggregate, and DER-2's ceilings at 4096/4097 atoms and
256/257 instances.

The rest check DER-1 step 3's arithmetic (integer solving in both orders,
tightening, a bound made strict where its end value is excluded and not where
the disequality always holds, no tightening after elimination), the exclusion gaps, DER-2's
ceilings and the atom count of an exclusion, a join left undecided and one
decided by probing, and one outcome under each of the six orders in which
three open items can be split.

## The pieces of the proofs

The statements' proofs are split into pieces, each an item, so that the
pieces can be written at the same time. Each piece proves its statements in
its own file under `proof/Whitefoot/DerivationProof/`, and takes another
piece's statement only as a premise, written as an implication
(`DerSolveExact → DerFMDecidesRational → DerTheorySound`), so no piece waits
for another to merge. A statement whose proof took a premise stayed `open` in
`Whitefoot/theorems.txt` until item 797 composed the implications
(`DerivationProof/Compose.lean`), so its row sat in item 797's group there;
each group of rows is under a comment line naming its item and file, and only
that item edits it. Every L9 row is now `proved`. A piece that starts
after the pieces it reads have merged, as item 841 does, reads their lemmas
directly and proves its statements with no premise.

```mermaid
graph LR
  S[798 Solve] --> T[800 Theory]
  F[799 FM] --> T
  S --> W[841 Setwise]
  F --> W
  T --> W
  T --> H[840 Choice]
  W --> H
  T --> Z[797 Compose]
  S --> Z
  F --> Z
  E[801 Elaborate] --> Z
  D[802 Decide] --> Z
  T --> D
  H --> Z
  W --> Z
```

| Item | File | Proves | May take as premises | A route |
| --- | --- | --- | --- | --- |
| 798 | `Solve.lean` | `DerSolveEqsExact`, `DerSolveExact` | none | `reduceEq`'s remainders `c_j emod c` lie below the pivot `c`, the least coefficient in absolute value, so the sum it recurs on falls; a new parameter is `x + Σ q_j·x_j`, which is one to one; part (iv) holds of a run of `solveWork`, not of any end state: a link fired in the smaller run has its differences zero on every solution of the larger run, by induction along the run |
| 799 | `FM.lean` | `DerFMDecidesRational` | none | completeness over one common denominator |
| 800 | `Theory.lean` | `DerTheorySound`, `DerTheoryChoiceFree`, `DerContradictionMonotone`, each as an implication | `DerSolveExact`, `DerFMDecidesRational` | tightening is unchanged by a unimodular change of parameters; monotonicity by `k·⌊B/(g·k)⌋ <= ⌊B/g⌋`, and, where a bound is made strict, by its last value being no excluded one (`row_end`, `strict_transfer`) |
| 801 | `Elaborate.lean` | `DerElaborationSound` | none | the valuation extended to each atom registered, a read by its version's content and a bound variable of a clause's negation by its witness |
| 802 | `Decide.lean` | `DerDecisionSound`; `DerBasisWithinDerivation` as an implication | `DerTheorySound` (in `DerDecisionSound` itself), `DerContradictionMonotone` | the exclusion's gaps cover every value outside its set, sorted or not, by the first member above it |
| 803 | `DerivationStatements.lean` and the fixtures | no statement: it found five problems whose outcome the order changed, amended DER-1 step 4 and fixed the model ("Fixes to the shared statements"), and wrote the three joints of the theory step over sets with their checks | | [DER-1-ORDER.md](DER-1-ORDER.md) |
| 840 | `Choice.lean` | `DerChoiceFree` as an implication, `derChoiceFree_of`, from `DerTheorySetMonotone`, `DerSolvedSetMonotone` and `DerInertLiterals`; it does not use `Problem.WellFormed` | `DerTheoryChoiceFree`, `DerContradictionMonotone`, `DerTheorySetMonotone`, `DerSolvedSetMonotone`, `DerInertLiterals`, and what it proves of `Lit.clos`; it may use `Decide.lean`'s lemmas, which are on main | DER-1-ORDER.md, "What a proof of `DerChoiceFree` needs under mode 6": the near atoms are the branch's literals' and a set fixed for the problem; a branch of either order whose literals are among a settled open leaf's, and literals the leaf's solutions decide, settles within it and stays open, so both orders settle the root to one set of literals and of undecided joins; and an open leaf of one order is walked to an open leaf of the other |
| 841 | `Setwise.lean` | `DerTheorySetMonotone`, `DerSolvedSetMonotone`, `DerInertLiterals` | none: items 798, 799 and 800 are proved on main, and it reads their lemmas | `Solve.lean`'s `solve_mono_sub` and `Theory.lean`'s `tests_lift` take any list that holds the smaller's literals, in any order; for literals the solutions already decide, `run_complete` over the valuations the smaller solution gives shows the larger gives them all, and `inert_tests` drops the decided literals from each test |
| 797 | `Compose.lean`, which it creates | `DerOutcomesHold`, `DerContradictoryStateSound`, `DerBasisSound`; every implication above composed; every L9 row `proved` | none: every statement above is proved on main | `derive` gives proved or refuted only where `allClosed` holds of the problem with the obligation's negation or the obligation, and `contradictoryState` where it holds of the problem with neither; a valuation that makes a well-formed problem and the use true extends (`elaborate_ext`) to one that makes the completed problem true, which `DerDecisionSound` with `DerTheorySound` says no closed problem has; the basis's reads, literals and bounds are among the completed problem's (`elaborate_grows`), so `DerTheorySound` gives `DerBasisSound` |

The three joints:

- `DerSolveExact`, the solving with reads made one value, in four parts: a
  valuation whose reads are their versions' contents and that makes the
  equalities and the positive unchanged atoms true is one the solution
  gives (`Sol.gives`); every parameter vector makes the equalities true and
  each link whose differences are zero at every solution one value, and the
  parameters are one to one; solving more finds no solution where solving
  fewer found none; and otherwise it gives only valuations the fewer give.
  The fixture `sameLits` in `Fixtures/DerivationStatementChecks.lean` shows
  why the first part asks for the positive unchanged atoms.
- `DerElaborationSound`: a valuation that makes a well-formed problem
  (`Model`) and its obligation's use (`Use.Holds`) true extends, on the atoms
  steps 1 and 2 introduce, to one that makes the completed problem true
  (`St.Holds`). The fixture `oneEach` is a completed problem with a
  valuation that makes it true and one that does not.
- `DerDecisionSound`: where the theory step is sound, no valuation makes a
  completed problem true whose every branch the decision closes.

Three more, of the theory step over sets of literals, are the premises of
item 840's proof and item 841's statements:

- `DerTheorySetMonotone`: where every literal of a list is one of another's,
  in any order and with repeats, the first contradictory under one choice of
  the theory step makes the second contradictory under any other.
- `DerSolvedSetMonotone`: as literals are added, equalities with no integer
  solution keep none, and an expression over the first list's atoms and the
  reads that its solutions fix at zero, or at a constant, the larger list's
  solutions fix the same way.
- `DerInertLiterals`: literals over a list's atoms and the reads that its
  solutions already decide (`Der.Inert`: an equality zero at every solution,
  a disequality not zero at every solution and held apart, a bound fixed at or
  below zero or written as a bound of the list is) leave a solution that fixes nothing
  more, and make the list contradictory only where it was.

`Fixtures/DerivationTesting.lean` checks each over the 455 sets of
`theorySets`, which name no read, and over 220 sets of a pool whose reads
`i == j`, `2i == 2j` or an unchanged atom makes one value.

`proof/Whitefoot/DerivationProof/Affine.lean` holds the lemmas the pieces
share: each operation's value (`eval_add`, `eval_bind`, `eval_substAtom`,
`eval_divExact`, `evalScaled_one`); that `addTerm`, `scale`, `tighten`, and
`divExact` by a divisor of every coefficient, keep an expression normal, that a
sum or difference is normal when its left operand is (`add_normal`,
`sub_normal`), and that `ofConst`, `var` and every substitution
(`bind_normal`, `substAtom_normal`, `Sol.apply_normal`,
`tighten_apply_normal`) give normal expressions; that a normal expression is determined by its values
(`eval_ext`), so `sol.apply e == 0` and `isConst` decide facts about every
parameter vector (`Sol.apply_beq_zero`, `Sol.apply_isConst`); and what a
negation, a combination's ways and a substitution mean (`Lit.holds_neg`,
`Lit.holds_iff_ways`, `Lit.holds_subst`).

### Fixes to the shared statements

The shared files are `Problem.lean`, `Theory.lean`, `Derivation.lean`,
`DerivationStatements.lean` and `Fixtures/DerivationStatementChecks.lean`.
A piece that finds one of their statements or definitions wrong commits the
counterexample to the fixture file, makes the smallest fix in its own work
as a commit of its own, adds the fix to this list, and reports it as an
observation; the other pieces take it when they merge main.

- `DerFMDecidesRational` spoke of every list of rows, while `fm` reads a
  row's coefficient of an atom as its first entry for that atom. The row
  `1 + x - x <= 0` has no rational solution and `fm` finds it satisfiable
  (`repeatedAtomRow`). The statement now takes normal rows, as every row the
  theory step hands `fm` is (`tighten_apply_normal`); the rule and the
  algorithm are unchanged.
- `Problem.WellFormed` admitted a range fact with two reads at one
  placeholder atom. Its meaning gives the atom the first read's value and its
  instance the last read, so the derivation proved an obligation false at a
  model of the problem (`dupProblem`, `dupI_model`, `dup_goal_fails`), which
  would make `DerOutcomesHold` false. A well-formed problem's range facts,
  the goal's clause included, now have distinct placeholders; no state writes
  one with a repeat.
- DER-1 step 4 made a join's choice near through the items still open in the
  branch, and the model followed it. A value near only through an open item
  stopped being near once a split or a probe closed the item, so `derive`
  gave two outcomes to each of `nearBounds`, `nearProbe` and `nearSubscript`
  (`Fixtures/DerivationStatementChecks.lean`) and `DerChoiceFree` was false.
  The step was amended, and `Ctx.nearAtoms` follows it: near through every
  definition of a written version and the pairs of reads open at the
  problem's root, so the near atoms only grow along a branch.
- The model compared a value with the near atoms by the theory step's
  solutions (`nearValue`). A parameter of the solving is numbered above the
  atoms of the literals and reads, and so can take the number of a value
  only a fact under a condition names; which parameters exist depends on the
  theory step's order, so `paramNear` had two outcomes. Near now compares
  atoms as they are, as the amended step says, and `nearValue` is gone.
- The model's `Ctx.probeOne` took a choice's names from the cases it had
  left, and kept a choice that lost a case with the cases left, so a choice
  of three cases or more stopped being near through a value only the dropped
  case named, and `nearDropped` had two outcomes. DER-1 step 4 makes a choice
  near through "a value that its inputs' facts name", and a join's inputs do
  not change as probing drops cases, so the rule stays: `openChoice` fixes a
  choice's names from all of its cases when it is opened, and `probeOne`
  reads them. Item 801's proof in `Elaborate.lean` reads `openValue` and
  `openRead`: its `choice_close` states the choice a joined read opens as
  `openChoice`, and `openValue_inv` unfolds it.
- A pair of reads was an item by its two atoms (`Item.pair a a'`), and its
  cases were taken from the first read of each atom (`Ctx.read?`), while the
  near atoms and the item universe took the reads that `readPairs` paired.
  `Problem.WellFormed` lets two reads have one atom, and then the cases could
  name a value that is near through no pair open at the root, so `dupRead`
  (`Fixtures/DerivationStatementChecks.lean`) was proved under the three of
  the seven strategies that split the pair first and open, naming join 7,
  under the four that split the combination first. DER-1 step 4's pair is
  two reads: `Item.pair` now carries them, `pairDiffs` reads them, and
  `Ctx.read?` is gone; `dupRead` is open, naming join 7, under every
  strategy. Item 840's walk needs it: a pair's cases name the subscripts of
  the reads paired, which are near through the pairs open at the root, and
  their disequalities are items. Item 802's `itemCases_cover` reads the
  item's reads.
