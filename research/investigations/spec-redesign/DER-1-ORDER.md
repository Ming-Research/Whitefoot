# DER-1 step 4: whether the order of splits and probes changes the outcome

Item 803 was to prove `DerChoiceFree`
(`proof/Whitefoot/DerivationStatements.lean`): for a well-formed problem,
`derive` gives one outcome under every strategy. [LEAN-L9.md](LEAN-L9.md)
left open whether it holds. This note records what the item's research
found: the statement is false of the model as it reads DER-1 step 4, shown
by three well-formed problems; the cause; the readings of "near" that were
compared; and what a proof needs under a reading that keeps the rule's
claim. It is a design record of a draft rule, not an implemented change, and
it is deleted with `spec/next/` at the switch (C13).

## The question, the comparison and what would reject it

DER-1 step 4 ends: "A set stays contradictory when literals are added to it,
and each split covers its item's cases, so the order of splits and probes
does not change the outcome." The model takes every such order as a
parameter (`Strategy`), so the claim is `DerChoiceFree`.

- **Question.** Does a well-formed problem (`Problem.WellFormed`) have two
  strategies with different outcomes?
- **Comparison.** `derive` under several strategies on problems derived by
  hand to differ, each prediction a `#guard` written before the run, and on a
  family of 138 problems.
- **What rejects the claim.** One well-formed problem with two outcomes.
- **What rejects a reading of near proposed in its place.** A problem of the
  three, of the fixtures or of the family whose outcome differs between two
  of the strategies under that reading.

## What was run

Commit `ec1e914b6` on the work's branch (not for merge) adds
`proof/Fixtures/ChoiceProbe.lean`. It runs the decision with the model's own
functions (`probeEach`, `probeOne`, `assertPass`, `isOpen`, `itemCases`,
`itemUniverse`, `elaborate`) and one function changed, which values make a
join's choice near:

| Mode | Near values |
| --- | --- |
| 0 | the model's: the literals of the branch, the instances, and the definitions and pairs of reads open in the branch |
| 1 | the literals of the branch, the instances, and every definition and every pair of reads of the completed problem, open or not; a pair names its two reads and their subscripts' values |
| 2 | every value: each choice is probed in each round |
| 3 | mode 1 with a pair naming its two reads only |

The strategies are the first of every choice, the last of every choice, the
last open item with the first choice probed, and the first open item with
the last choice probed; the three named problems also run under the middle
of every choice.

The check `proof` ran on that commit in the fast workflow
([run 47977596592](https://github.com/Ming-Research/Whitefoot/actions/runs/47977596592)).
Every `#guard` and both fixture comparisons held: the build's one error is
the family's report, which the file raises as an error so that the run
shows it. Two other stages failed for reasons of the scratch file's place:
the coverage stage wants every fixture named in `Fixtures.lean`, and the
commit is older than the stage `proof-syntax` that main's script runs.

## Three well-formed problems whose outcome the order changes

Each is `Problem.WellFormed` (a `#guard`). Outcomes in the model, mode 0:

| Problem | First of every choice | Last of every choice | Modes 1 and 2, every strategy |
| --- | --- | --- | --- |
| `nearBounds` | proved | open, naming join 7 | proved |
| `nearProbe` | proved | open, naming join 7 | proved |
| `nearSubscript` | open, naming join 7 | proved | proved |

`contradictoryState` differs the same way on `nearBounds`: true under the
first strategy and false under the last.

```lean
-- Atoms: 0 join 7's selector, 1 its value x, 2 w, 3 r, 4 i, 5 p, 6 g,
-- 7 and 8 the values the join's inputs pass.
def nearBounds : Problem :=
  { facts := [([], .ne (v 2)), ([], ofCmp .le (v 3) 1000)],
    bounds := [.le (v 1 + v 2), .le (v 1 - v 2)],
    ranges := [(7, 0, 10), (8, 0, 10)],
    reads := [⟨3, 2, [.sub (v 4)]⟩],
    vers := [(2, .write 0 [.sub (v 5)] (.atom 1))],
    joins := [{ id := 7, sel := 0, cases := [[], []], values := [(1, [some (v 7), some (v 8)])] }],
    goal := .rel (ofCmp .le (v 6) 0), next := 9 }

-- And 9 join 8's selector, 10 its value y, 11 o, 12 the value its inputs pass.
def nearProbe : Problem :=
  { facts := [([], ofCmp .le (v 3) 1000), ([], ofCmp .le (v 10) 1000)],
    bounds := [.le (v 1 + v 2), .le (v 1 - v 2)],
    ranges := [(7, 0, 10), (8, 0, 10)],
    reads := [⟨3, 2, [.sub (v 4)]⟩, ⟨11, 0, [.sub (v 4)]⟩],
    vers := [(2, .write 0 [.sub (v 5)] (.atom 1))],
    joins := [{ id := 7, sel := 0, cases := [[], []], values := [(1, [some (v 7), some (v 8)])] },
              { id := 8, sel := 9, cases := [[.ne (v 4 - v 5), .eq (v 3 - v 11), .le (v 2 + 1)], [Lit.bot]],
                values := [(10, [some (v 12), some (v 12)])] }],
    goal := .rel (ofCmp .le (v 6) 0), next := 13 }

-- Atoms: 0 the selector, 1 x, 4 i, 5 j, 6 g, 7 and 8 the inputs' values,
-- 10 a[i], 11 a[j], 12 m, 13 q.
def nearSubscript : Problem :=
  { facts := [([], .bor (.same 30 [] 31 [] true) Lit.bot), ([], .le (v 10 - v 11)),
              ([.le (v 13)], ofCmp .le (v 1) 1000)],
    bounds := [.le (v 1 + 1)],
    ranges := [(7, 0, 10), (8, 0, 10)],
    reads := [⟨10, 20, [.sub (v 4)]⟩, ⟨11, 20, [.sub (v 5)]⟩, ⟨4, 30, [.sub (v 12)]⟩, ⟨5, 31, [.sub (v 12)]⟩],
    joins := [{ id := 7, sel := 0, cases := [[], []], values := [(1, [some (v 7), some (v 8)])], names := [4] }],
    goal := .rel (ofCmp .le (v 6) 0), next := 14 }
```

- **`nearBounds`: the order of splits.** The join's bounds say `x <= -|w|`,
  a fact says `w != 0`, and both inputs pass a value in `0..=10`, so no case
  of join 7 holds and the state has no valuation: proved is the sound
  outcome. `x` is named only by the case `i == p, r == x` of the definition
  of the read `r`. Splitting `w != 0` first leaves the definition open, the
  choice near, and both cases dropped in each branch. Splitting the
  definition first, the branch `i != p, r == o` names `x` nowhere, the
  choice is not probed again, and its leaves stay open. Join bounds and type
  ranges take part in a contradiction and make nothing near, which is what
  lets a case be excluded where no literal names its values.
- **`nearProbe`: the order of probes alone, with no split.** Join 8's one
  consistent case holds the literals `i != p, r == o` of that definition's
  other case, and `w <= -1`. Probed first, join 8 adds them; join 7, found
  near at the round's start, is then tried against `w <= -1` and loses both
  cases. Probed second, join 7 is tried before `w <= -1` is a literal; in the
  next round the definition has a case among the literals, nothing names
  `x`, and join 7 is not tried again.
- **`nearSubscript`: why a pair must name its subscripts.** Join 7's inputs'
  facts name `i`, the subscript of `a[i]`, whose pair with `a[j]` is open at
  the root. Split first, the pair's cases `i == j` and `i != j` are literals
  that name `i`, and the choice is probed and refuted in both. Where the
  unchanged atom is taken first, `i` and `j` become one value through it,
  the pair is no longer open, and no literal names `i`. Mode 3 keeps this
  difference (a `#guard` each way); mode 1 does not.

## The cause

DER-1 step 4 calls a choice near when a value it names is named "by a literal
that is no join's bound and no type's range, by an instance, by an open
item, or by a case that probing has added". The model computes the open
items in each round of each branch (`Ctx.nearAtoms`, `Ctx.isOpen`). An item
stops being open as a branch gains literals: a definition once a case of it
is among them, a pair of reads once its subscripts agree or are held apart.
So a value can be near in a branch and not near in a branch split from it,
and the rule's argument, which needs only that contradiction is monotone,
does not cover which choices are tried.

Two further ways the order might matter were checked:

- **Within one round** (`probeEach`), a later probe reads the literals an
  earlier one added, while near is fixed at the round's start. `nearProbe`
  is this case. It has the same cause: with near values that only grow, a
  choice tried early is tried again in the next round, and the rounds reach
  one fixed point.
- **A literal one order adds and another does not.** An item open in one
  branch may be decided in another without a split: a pair whose subscripts
  the solutions already make equal, an exclusion or a disequality whose
  expression the solutions fix. Its case is then a literal the other
  branch's solutions already make redundant: an equality that is zero at
  every solution, a bound that is constant or equal to a bound present, a
  disequality that is a nonzero constant or agrees up to sign with one
  present. No problem was found whose outcome such a literal changes, and
  the family below has none; that they change nothing is an argument, which
  the proof must make (below).

## What the compiler's derivation and the measured rule do

Read from `compiler/src/semantic/kernel/derive/search.rs`, not run: a
branch keeps a set of reached values that only grows. It starts with the
values of the literals that are no bound and no range, of the instances, and
of every alternative of every choice that is no join's, which covers every
definition, open or not (`Problem::root`); saturation adds the two reads of
each open pair with their subscripts' values and never takes them out
(`Run::saturate`), and a branch split from it starts with the set (`split`).
A pair open in a branch is open at the root, so the pairs it counts are
those open at the root. By that reading all three problems are proved in
every order. The rule that item 450 measured says the same: the reached
values "grow by the literals of each choice that saturation decides"
([derivation-ceiling DESIGN.md](../derivation-ceiling/DESIGN.md), "What is
split and what is probed").

So the lapse is in DER-1 step 4's wording, "an open item", and in the model
that follows it; neither the measured rule nor the compiler has it. Mode 1
differs from the compiler's reading only in counting the pairs of reads that
are settled at the root as well.

## The fixtures and the family

- **Fixtures.** The hand-written problems of `Fixtures/Derivation.lean` that
  exceed no ceiling and the 25 join problems of
  `Fixtures/DerivationTesting.lean`: under modes 1 and 2, in every one of the
  four strategies, each has the outcome the model gives it.
- **Family.** 138 well-formed problems: a written version whose read opens
  to a joined value or the old read, a second old read, join 7 of that
  value, in every other problem a second join whose cases are conditioned on
  join 7's selector, three sets of join bounds, two goals, and each set of at
  most two of nine facts (disequalities, truth rows, an equality and a
  strict comparison of the subscripts, a comparison of the two old reads,
  two facts with a condition).

| | Mode 0 | Mode 1 | Mode 2 |
| --- | --- | --- | --- |
| problems whose outcome differs between two strategies | 4 (10, 34, 46, 82) | 0 | 0 |
| proved under the first strategy | 49 | 49 | 55 |

Under the first strategy modes 0 and 1 agree on every problem, and modes 1
and 2 differ on 9. The four problems of mode 0 all have the bounds
`x <= -|w|`, a goal that names `r`, and a fact over `w` that is split. What
mode 2 proves beyond mode 1 are states with no valuation whose join no
literal, instance, definition or pair names.

This is evidence for mode 1 and mode 2, not a proof: four strategies, one
family.

## The readings compared

| | Near values only grow (mode 1) | Every choice is probed (mode 2) | Near as drafted, one order fixed by the rule |
| --- | --- | --- | --- |
| Outcome free of the order | in every problem run; provable (below) | in every problem run; provable, with less to prove | by decree: the model's strategy has nothing left to choose |
| What is proved | what the first order of the draft proves, on the family | more: 55 of 138 against 49 | whatever the fixed order reaches |
| Probing work | the compiler's and item 450's, but for pairs of reads settled at the root | every undecided join of a problem in every round of every branch | as drafted |
| Rule text | one sentence of step 4 | the nearness sentence goes | an order of items and of joins is added to the rule |
| The compiler's derivation | counts pairs of reads settled at the root too | `near` goes; the chain tests' bound is at risk | must follow the rule's order; backjumping, which rests on order freedom, goes |

- **Probing work of mode 2, on recorded data.** On the 15,843 records item
  450 judged, the joins undecided after the root's saturation were 2 at p99,
  8 at p99.9 and 18 at most, and of them near 1, 3 and 8
  ([derivation-ceiling RESULTS.md](../derivation-ceiling/RESULTS.md), "Work
  of the chosen rule"); `tests/programs/wfgrep.wf:1518` has 18 open joins of
  which 5 are near. Mode 2 probes every one of them.
- **Probing work of mode 2 on the chains, inferred and not run.** On
  `q-chainsym` each problem probes about two joins today, and probes grow 2.0
  times per doubling (694 at 64); with every choice of a problem probed,
  each problem probes all the joins before it, so probes grow 4 times per
  doubling. On `q-flagchain`, where each round decides one more join, probes
  grow 4.0 times per doubling today
  ([one-derivation-on-values RESULTS.md](../one-derivation-on-values/RESULTS.md),
  "The counts on the head"); probing every join in every round adds a factor
  of the chain's length, 8 times per doubling, past the 5 times the chain
  tests allow. To confirm: make `Run::near` always true and run the three
  chain tests of `semantic::tests::kernel_derive::probes`, which the fast
  check refuses as over 10 s and a temporary workflow can run.
- **A fixed order** makes a verdict depend on the order the rule names: the
  three problems above then have one outcome each, and which one follows from
  the order of the items, not from the facts.

## What a proof of `DerChoiceFree` needs under mode 1

A sketch, each step an argument and none checked in Lean:

1. **Near grows.** The near values of a branch are those of its literals and
   a fixed set, so a branch split from it, or the same branch after a probe
   or an assertion, has at least them. Near by value (`nearValue`) grows too,
   given that an expression zero at every solution stays zero when literals
   are added.
2. **Settling has one result.** Probing and asserting only add literals,
   drop cases and assert instances, each step allowed again after any other
   by step 1 and monotone contradiction, so `settle` reaches the least fixed
   point whatever the order of probes. The joins `derive` names come from
   settling the root.
3. **Splits.** For an open leaf of one order, the other order's tree holds a
   branch whose settled literals are among the leaf's, up to literals the
   leaf's solutions make redundant ("The cause", second bullet): at each of
   its splits the item is split in the leaf's path, where the same case is
   taken, or is decided in the leaf, where the case the leaf's solutions
   select is taken. That branch ends in an open leaf.
4. **What the theory step must give.** Beyond `DerTheoryChoiceFree` and
   `DerContradictionMonotone` as stated:
   - the verdict depends on the set of literals, not on their order: the
     two orders build the same literals in different orders, and
     `DerContradictionMonotone` speaks only of literals appended;
   - the solutions' answers that the decision reads (`sol.apply e == 0`,
     `isConst`, the constant) are the same under every choice and are kept
     when literals are added, which needs `DerSolveExact`;
   - a literal the solutions make redundant changes neither the verdict nor
     those answers.

   These are consequences of what items 798 to 800 prove of the theory
   step's meaning; whether they are stated as joints or proved in the
   piece is for the item that proves `DerChoiceFree`.

## What this does not show

- No conformance case runs through the model's derivation yet
  ([LEAN-L9.md](LEAN-L9.md), "Which problems stand in for which cases"), so
  whether a state the checker forms can be one of the three problems is not
  known. `Problem.WellFormed` does not tie a join's bounds to the facts of
  its inputs, which STATE-4 computes them from; a bound that excludes every
  case, as in `nearBounds`, comes from a state with no valuation.
- The compiler's derivation was read, not run, on the three problems.
