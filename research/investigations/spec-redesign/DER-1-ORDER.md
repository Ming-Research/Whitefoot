# DER-1 step 4: whether the order of splits and probes changes the outcome

Item 803 was to prove `DerChoiceFree`
(`proof/Whitefoot/DerivationStatements.lean`): for a well-formed problem,
`derive` gives one outcome under every strategy. [LEAN-L9.md](LEAN-L9.md)
left open whether it holds. This note records what the item's research
found: the statement was false of the model, in three ways, shown by five
well-formed problems; the three causes; the readings of "near" that were
compared; and what a proof needs under the reading that keeps the rule's
claim. The owner chose near values that only grow (mode 6 below). Item 803
amended DER-1 step 4 to it, made the model follow, fixed a choice's names
when it is opened (the third cause), and checks the five problems in
`proof/Fixtures/DerivationStatementChecks.lean`, each with one outcome under
seven strategies. The proof of `DerChoiceFree` is item 840's, and the three
statements of the theory step it takes as premises (step 4 of the sketch
below) are item 841's. It is a design record of a draft rule, and it is
deleted with `spec/next/` at the switch (C13).

Item 1749 replaced the step's splits by trials of a fixed depth. The near
values, the pairs of reads fixed at the root and the five problems stay as
this note gives them, and the five problems still have one outcome under
every strategy tried. The splits of a branch, its leaves and the sketch of a
proof that walks them ("What a proof of `DerChoiceFree` needs") are
superseded: [LEAN-L9.md](LEAN-L9.md) gives the proof of the present rule,
under which `DerInertLiterals` is no longer needed.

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
  five, of the fixtures or of the families whose outcome differs between two
  of the strategies under that reading.

## What was run

Three scratch files on the work's branch, none for merge, each removed by a
later commit. Each ran the decision with the model's own functions
(`probeEach`, `probeOne`, `assertPass`, `isOpen`, `itemCases`,
`itemUniverse`, `elaborate`) and one function changed, which values make a
join's choice near:

| Mode | Near values | Compared |
| --- | --- | --- |
| 0 | the model's: the literals of the branch, the instances, and the definitions and pairs of reads open in the branch | by the solutions |
| 1 | the literals of the branch, the instances, and every definition and every pair of reads of the completed problem, open or not; a pair names its two reads and their subscripts' values | by the solutions |
| 2 | every value: each choice is probed in each round | |
| 3 | mode 1 with a pair naming its two reads only | by the solutions |
| 4 | mode 1's | by the solutions, only where both values are named by the literals or the reads |
| 5 | mode 1's | as atoms |
| 6 | mode 1's with the pairs of reads open at the problem's root in place of every pair | as atoms |
| 7 | mode 6's | as mode 4 |

"By the solutions" is the model's `nearValue`: a value is near when it is
one value, at every solution, with a near one.

| Probe | Commits | Runs of the check `proof` | Modes | Strategies |
| --- | --- | --- | --- | --- |
| first | `ec1e914b6` | [47977596592](https://github.com/Ming-Research/Whitefoot/actions/runs/47977596592) | 0 to 3 | four: the first of every choice, the last of every choice, the last open item, the last choice probed; the named problems also the middle of every choice |
| second | `a4071a173`, `3aa6e3265`, `9f2297429` | [47988890881](https://github.com/Ming-Research/Whitefoot/actions/runs/47988890881), [47989982926](https://github.com/Ming-Research/Whitefoot/actions/runs/47989982926), [47990542476](https://github.com/Ming-Research/Whitefoot/actions/runs/47990542476) | 0, 1, 4 to 7 | seven: those, the middle, and two that differ from the first only in the theory step: its last equality solved first, and the last of each of its orders |
| third | `8f2857d35` | [47995693212](https://github.com/Ming-Research/Whitefoot/actions/runs/47995693212) | 0, 6, and 6 with a choice's names fixed when it is opened | the second probe's seven |

In the first two probes each `#guard` held: the build's only errors were the
counts, which the file raises as errors so that the run shows them, and the
check's summary lists each distinct Lean error (`.github/proof-summary.pl`).
The third probe has no `#guard`: its predictions for `nearDropped` were
written by the review of the plan before the run, and the run's counts are
what it shows.

## Five well-formed problems whose outcome the order changes

Each is `Problem.WellFormed` (a `#guard`, for `nearDropped` a count of the
run). Outcomes in the model, mode 0:

| Problem | First of every choice | Another order | Modes 6 and 7, every order |
| --- | --- | --- | --- |
| `nearBounds` | proved | the last of every choice: open, naming join 7 | proved |
| `nearProbe` | proved | the last of every choice: open, naming join 7 | proved |
| `nearSubscript` | open, naming join 7 | the last of every choice: proved | proved |
| `paramNear` | proved | the theory step's last equality solved first: open, naming join 7 | open, naming join 7 |
| `nearDropped` | open, naming join 7 | the last of every choice: proved | mode 6 as mode 0; proved once a choice's names are fixed when it is opened |

`contradictoryState` differs the same way on `nearBounds`, on `paramNear`
and on `nearDropped`: true under the strategy that proves and false under
the other. Under the seven strategies `nearDropped` is proved under the last
of every choice, the last choice probed and the middle, and open under the
other four, in mode 0 and in mode 6 alike.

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

-- Atoms: 0 n, 1 m, 2 g, 3 and 4 the inputs' values, 5 x, 6 the selector.
def paramNear : Problem :=
  { facts := [([], .eq (sc 2 (v 0) - sc 3 (v 1))), ([], .eq (v 1)), ([.eq (v 6)], .le (v 5 - 100))],
    ranges := [(3, 0, 10), (4, 0, 10)],
    joins := [{ id := 7, sel := 6, cases := [[.le (20 - v 3)], [.le (20 - v 4)]],
                values := [(5, [some (v 3), some (v 4)])] }],
    goal := .rel (ofCmp .le (v 2) 0), next := 7 }

-- Atoms: 0 z, 1 w, 2 u, 3 g, 4 to 6 the values join 7's inputs pass, 7 its value x,
-- 8 its selector, 9 join 8's selector, 10 its value y, 11 the value its inputs pass.
def nearDropped : Problem :=
  { facts := [([], .le (1 - v 0)), ([], ofCmp .le (v 10) 1000), ([.eq (v 8)], .le (v 7 - 100))],
    bounds := [.le (v 1 - v 2)],
    joins := [{ id := 7, sel := 8, cases := [[.le (v 0)], [.le (v 2)], [.le (v 2)]],
                values := [(7, [some (v 4), some (v 5), some (v 6)])] },
              { id := 8, sel := 9, cases := [[.le (1 - v 1)], [Lit.bot]],
                values := [(10, [some (v 11), some (v 11)])] }],
    goal := .rel (ofCmp .le (v 3) 0), next := 12 }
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
  difference (a `#guard` each way); modes 1 and 4 to 7 do not.
- **`paramNear`: the theory step's order alone.** `2n == 3m` and `m == 0`
  make `n` and `m` zero. Solved first, `2n == 3m` needs a parameter, which
  `solve` numbers above the atoms of the literals and reads it is given:
  here 5, the number of join 7's value `x`, which only a fact under a
  condition names. `m == 0` then solves the parameter to 0, so the solution
  writes atom 5 as 0, and `nearValue` finds `x` one value with `n`, which a
  literal names: the choice is probed, and both its cases are contradictory.
  Solved last, `2n == 3m` needs no parameter, `x` is not near, and the choice
  stays undecided. Mode 1 keeps the difference; a value compared by the
  solutions only with values the literals and reads name (modes 4 and 7), or
  compared as an atom (modes 5 and 6), is not near in any order.
- **`nearDropped`: a join of three cases, the order of probes alone.** Join
  7's value `x` is named only by a fact under a condition, so its choice is
  near only through `z`, which its first input's condition `z <= 0` names
  and the fact `z >= 1` names. Its other two inputs hold `u <= 0`, the
  join's bound says `w <= u`, and join 8's one consistent case holds
  `w >= 1`. Probed first, join 7 loses its first case and keeps two; join 8
  then adds `w >= 1`; in the next round the model takes the choice's names
  from the two cases it has left, which name `u` and not `z`, nothing names
  `u` (a join's bound makes nothing near), and the choice is not tried
  again. Probed second, join 7 is tried against `w >= 1` while it still
  names `z`, loses all three cases, and the branch is contradictory. The
  state has no valuation, so proved is the sound outcome. Near values that
  only grow do not help: what shrinks is the set of values the choice
  names. With two cases this cannot happen, since a choice that loses one of
  two is decided.

## The causes

1. **A value near through an open item stops being near.** DER-1 step 4
   calls a choice near when a value it names is named "by a literal that is
   no join's bound and no type's range, by an instance, by an open item, or
   by a case that probing has added". The model computes the open items in
   each round of each branch (`Ctx.nearAtoms`, `Ctx.isOpen`). An item stops
   being open as a branch gains literals: a definition once a case of it is
   among them, a pair of reads once its subscripts agree or are held apart.
   So a value can be near in a branch and not near in a branch split from
   it, and the rule's argument, which needs only that contradiction is
   monotone, does not cover which choices are tried. This is the rule's.
2. **A parameter's number can be a value's.** `solve` starts its parameters
   at `freshAbove (litAtoms ls ++ readAtoms reads)`, and `nearValue` applies
   the solution to a join's names and to the near atoms, which may lie
   outside those lists: a value named only by a fact under a condition, by
   an instance, or by a case of a definition or of a choice. Such an atom is
   in no equality, so it is one value only with itself; where its number is
   a parameter's, the solution says otherwise, and which parameters exist
   depends on the theory step's order. This is the model's: the rule's
   parameters are no values. Every other question the decision asks of a
   solution is over atoms of the literals and reads (`isOpen`, `pairDiffs`,
   `heldApart`, read from `Derivation.lean`).
3. **A choice stops naming the values of a case probing dropped.** The rule
   calls a choice near through "the value it defines, or a value that its
   inputs' facts name", an input's condition counting as a fact of that
   input. A join's inputs are the state's and do not change when probing
   drops a case. The model's `probeOne` takes those values from the cases
   the choice has left (`casesAtoms ch.cases`) and stores the choice with
   the cases left, so a choice of three or more cases that loses one stops
   being near through a value only that case named. This is the model's.
   The remedy is to fix a choice's names when it is opened, from all of its
   cases.

Two further ways the order might matter were checked:

- **Within one round** (`probeEach`), a later probe reads the literals an
  earlier one added, while near is fixed at the round's start. `nearProbe`
  is this case. It has the first cause: with near values that only grow, a
  choice tried early is tried again in the next round, and the rounds reach
  one fixed point.
- **A literal one order adds and another does not.** An item open in one
  branch may be decided in another without a split: a pair whose subscripts
  the solutions already make equal, an exclusion or a disequality whose
  expression the solutions fix. Its case is then a literal the other
  branch's solutions already decide: an equality that is zero at every
  solution, a bound that is constant or equal to a bound present, a
  disequality that is a nonzero constant or agrees up to sign with one
  present. No problem was found whose outcome such a literal changes, the
  family below has none, and adding such a literal to the testing's sets
  changed no verdict of the theory step ("The theory step over sets"); that
  they change nothing is an argument, which the proof must make (below).

## What the compiler's derivation and the measured rule do

Read from `compiler/src/semantic/kernel/derive/search.rs` as of main's commit
`054ac2b69`, not run: a branch keeps a set of reached values that only
grows. It starts with the values of the literals that are no bound and no
range, of the instances, and of every alternative of every choice that is no
join's, which covers every definition, open or not (`Problem::root`);
saturation adds the two reads of each open pair with their subscripts'
values and never takes them out (`Run::saturate`), and a branch split from
it starts with the set and the values its case names (`Run::split`). A pair
open in a branch is open at the root, so the pairs it counts are among those
open at the root. Of the reads of one version at equal solved subscripts it
pairs only the first (`Run::open_pairs`), so it counts one read and its
subscripts where mode 6 counts each. A join's choice is near when one of the
values it names is in the set (`Run::near`): values are compared as atoms,
and no solution is asked. Its reached values are therefore among mode 6's,
and fixed at the root like them. The values a join's choice names are fixed
when the problem is built (`JoinChoice.names`, `problem.rs`), and saturation
tries every alternative of an undecided join each time and takes none out
of the choice (`Run::saturate`). So none of the three causes exists there,
and by that reading the five problems, none of which has two reads at equal
solved subscripts at its root, have one outcome in every order. The rule
that item 450 measured says the same of the first cause: the reached values
"grow by the literals of each choice that saturation decides"
([derivation-ceiling DESIGN.md](../derivation-ceiling/DESIGN.md), "What is
split and what is probed").

So the first lapse is in DER-1 step 4's wording, "an open item", and in the
model that follows it, the second in the model's reading of "named", which
LEAN-L9.md's bullet "Near", under "Three sentences of DER-1", records as it
now stands, and the third in the model's `probeOne`; neither the measured rule nor the compiler has them.

Two differences between the model's choices and the compiler's were read on
the way and are no cause of an order dependence; neither was run:

- The compiler's names of a join are the values the join defines and the
  values that the facts under its condition name (`problem.rs`, where a
  guarded fact and a joined value are added to `join_names`). The model's
  choice also names the values its inputs pass, which the equality of each
  case holds. A join near in the model only through a literal over a value
  an input passes is not near in the compiler.
- The compiler builds one choice for a join, whose alternatives hold the
  equality of every value the join defines. The model opens one choice for
  each joined value or read, each with the join's selector, which makes a
  choice near through no literal. Where one of a join's choices is decided
  and another names no near value, the model leaves the other undecided and
  names the join; the compiler's one choice is decided whole.

The compiler's shortcut (`derive/shortcut.rs`) gives the same sentence of
DER-1 as its ground: the decision on a part of a problem's literals refutes
only what it refutes of the whole. Its part holds no join's choice, so
nearness does not enter it. What it needs is that the decision is monotone
in the literals, choices and reads it is given, which the walk of "What a
proof needs" also argues, and which no statement of the model says yet.

## The fixtures and the family

- **Fixtures.** The hand-written problems of `Fixtures/Derivation.lean` that
  exceed no ceiling and the 25 join problems of
  `Fixtures/DerivationTesting.lean`: under modes 1, 2 and 4 to 7, in every
  strategy run, each has the outcome the model gives it in its first order.
- **Family.** 138 well-formed problems: a written version whose read opens
  to a joined value or the old read, a second old read, join 7 of that
  value, in every other problem a second join whose cases are conditioned on
  join 7's selector, three sets of join bounds, two goals, and each set of at
  most two of nine facts (disequalities, truth rows, an equality and a
  strict comparison of the subscripts, a comparison of the two old reads,
  two facts with a condition).

| | Mode 0 | Mode 1 | Mode 2 | Modes 4, 5, 6, 7 |
| --- | --- | --- | --- | --- |
| problems whose outcome differs between two strategies | 4 (10, 34, 46, 82) | 0 | 0 | 0 each |
| proved under the first strategy | 49 | 49 | 55 | 49 each |

Under the first strategy modes 0 and 1 agree on every problem, and so do
modes 1 and 4, 4 and 5, 5 and 6, 4 and 7, and 6 and 7; modes 1 and 2 differ
on 9. The four problems of mode 0 all have the bounds `x <= -|w|`, a goal
that names `r`, and a fact over `w` that is split. What mode 2 proves beyond
mode 1 are states with no valuation whose join no literal, instance,
definition or pair names. Mode 2 was run under the first probe's four
strategies, the others under seven.

This is evidence for modes 1, 2 and 4 to 7, not a proof: seven strategies,
one family. The family has no problem like `paramNear`, which is why mode 1
shows no difference on it.

Every join of the first four problems, of these fixtures and of this family has
two cases, so none of these runs could show the third cause: a choice of
two cases that loses one is decided, and its names are not read again. The
third probe ran joins of three cases.

- **A family of 348 problems with joins of three cases**, all well formed:
  join 7 of three cases with one of three sets of conditions over `z`, `t`,
  `u` and `w`, join 8 with one of two consistent cases, in every other
  problem a second join of three cases, the bounds `w <= u` and `w <= t`,
  and each set of at most two of seven facts (bounds, a disequality, a
  truth row, two facts under join 8's condition). It has no read and no
  written version.
- **The fixtures again.** The 49 problems above (the hand-written ones under
  no ceiling and the 25 join problems): none has a join of three cases or
  more, and under mode 6 fixing the names changes the outcome of none, in
  any of the seven strategies.

| The family of 348 | Mode 0 | Mode 6 | Mode 6, a choice's names fixed when it is opened |
| --- | --- | --- | --- |
| problems whose outcome differs between two strategies | 12 | 12 | 0 |
| proved under the first strategy | 136 | 136 | 144 |

Modes 0 and 6 agree on every problem under the first strategy. With the
names fixed the first strategy's outcome differs from mode 6's on 12
problems, whose first five by index (12, 16, 28, 29, 96) are the first five
of the 12 that the order changes; the run printed no more of either list.
The first strategy proves 8 more, net, and they are among those 12, since
no other problem's first outcome differs.

## The theory step over sets

The proof below takes three things from the theory step that
`DerTheoryChoiceFree` and `DerContradictionMonotone` do not say. The second
probe tried two of them on the 455 sets of literals of
`Fixtures/DerivationTesting.lean` (`theorySets`), under its five orders of
the theory step:

| Asked | Tried | Verdicts changed |
| --- | --- | --- |
| a set's literals reversed, written twice, or rotated by one | 455 sets | 0 |
| a set that is not contradictory, with one literal added first or last that its solutions already decide: an equality over an expression zero at every solution, a bound over one the solutions fix at or below zero, a disequality over one they fix away from zero, the expression one of ten | 397 pairs of a set and an expression | 0 |

`DerivationTesting.lean` already tries a literal added first or last to a
contradictory set (`theoryNotMonotone`).

## The readings compared

The first column is mode 6 with a choice's names fixed when it is opened,
which the third cause needs and which is no choice of the rule's: the
rule's words already name a join's inputs, not the cases left. Mode 2 does
not read a choice's names.

| | Near values only grow (mode 6) | Every choice is probed (mode 2) | Near as drafted, one order fixed by the rule |
| --- | --- | --- | --- |
| Outcome free of the order | in every problem run, the joins of three cases with the names fixed; provable (below) | in every problem run, none with a join of three cases; provable, with less to prove | by decree: the model's strategy has nothing left to choose |
| What is proved | what the first order of the draft proves, on the family | more: 55 of 138 against 49 | whatever the fixed order reaches |
| Probing work | the compiler's and item 450's | every undecided join of a problem in every round of every branch | as drafted |
| Rule text | two sentences of step 4 | the nearness sentence goes | an order of items and of joins is added to the rule |
| The compiler's derivation | unchanged | `near` goes; the chain tests' bound is at risk | must follow the rule's order; backjumping and the shortcut, which rest on order freedom, go |

Within the first column, two smaller choices:

- **The pairs of reads open at the root (mode 6), not every pair (mode 5).**
  Only a pair that some branch can split adds literals that name its
  subscripts, and such a pair is open at the root, so counting those is
  what order freedom needs. Counting every pair would make near every join
  whose inputs' facts name two reads of one version at subscripts held
  apart, such as `a[i]` and `a[i + 1]`, whatever the obligation is about;
  no measurement has run that rule. The two agree on the family and the
  fixtures.
- **Values compared as atoms (mode 6), not by the solutions (mode 7).** The
  model's comparison by the solutions was the remedy for `nearOrder` under
  near by open items (LEAN-L9.md, "Three sentences of DER-1", the bullet
  "Near"); with every definition counted, `nearOrder` is proved in every
  order under mode 6, and the two agree on the family and the fixtures. Compared as atoms, nearness asks no
  solution, which removes the second cause instead of guarding against it,
  and it is what the compiler does. What it gives up: a join whose inputs'
  facts name only a read that the theory step makes one value with a read a
  literal names is not near through that read.

Of the other two columns:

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
  five problems above then have one outcome each, and which one follows from
  the order of the items, not from the facts.

## What a proof of `DerChoiceFree` needs under mode 6

Item 840 proved it in Lean: `derChoiceFree_of` in
`proof/Whitefoot/DerivationProof/Choice.lean` derives `DerChoiceFree` from the
three statements of step 4 below, which item 841 proved on main, and does not
use `Problem.WellFormed`. Item 797 composed it with the three statements
(`derChoiceFree` in `DerivationProof/Compose.lean`), and it is proved. The steps below are the route the
proof took; where it differs from the sketch first written here, the step
says so. Write `L*` for the literals of a set `L` with literals added that
`L`'s solutions already decide (below).

1. **Near is the same in every order and grows.** The near values of a
   branch are those of its literals and a set fixed for the problem: the
   instances', the definitions', and the reads and subscripts of the pairs
   open at the root. Which pairs are open at the root does not depend on the
   theory step's order (step 4). So a branch whose literals are among
   another's has its near values among the other's. The values a choice
   names are fixed when it is opened, so a choice near in a branch is near
   in every branch whose literals hold that branch's, whichever of its cases
   probing has dropped.
2. **Settling has one result.** Probing and asserting only add literals,
   drop cases and assert instances, each step allowed again after any other
   by step 1 and monotone contradiction, so `settle` reaches one fixed point
   whatever the order of probes: a round that changes nothing has tried
   every near choice against the final literals. This needs the second half
   of step 1: in the model before the fix a choice once near could stop
   being near when it lost a case (`nearDropped`), and the rounds of two
   orders then ended at different points. The joins `derive` names come from
   settling the root, in either order the same set, and `insertSorted`
   writes a set one way. The proof does not show one fixed point of the
   rounds; it shows, by step 3's argument for settling, that each order's
   settled root holds the other's literals, and that a root choice is left
   with two cases or more at one exactly where it is at the other
   (`undecided_same`).
3. **Splits: one order's open leaf gives the other's.** Let `L` be an open
   leaf of one order: settled, not contradictory, with no open item left.
   Walk the other order's tree from its root, keeping the branch's literals
   among `L*`. Settling keeps them there: a case it drops is contradictory
   with `L*`, so with `L`, and `L` is settled, so `L` dropped it too; a
   choice it decides, `L` decided the same way; an instance it asserts, `L`
   asserted. So the branch is never contradictory. At a split, take the case
   `L` took where `L`'s path split the item; otherwise the item is not open
   at `L`, and the case `L`'s solutions select is taken:
   - a definition: the case whose literals are all among `L`'s;
   - an exclusion or a disequality: its expression is constant at `L`, and
     the gap or the side that holds the constant is a bound the solutions
     fix at or below zero; or, for a disequality the solutions of `L` decide
     without a constant, it agrees up to sign with a disequality of `L`,
     which `L`'s path split, or with a strict comparison of `L`, and the side
     the solutions write as that bound is taken;
   - a pair of reads whose subscripts agree at `L`: the equalities, each zero
     at every solution of `L`;
   - a pair held apart at `L`: the disequality of that position, which is a
     nonzero constant at `L` or agrees up to sign with a disequality or a
     strict comparison of `L`; where the other order then splits that
     disequality, the side that is the constant's, or that `L`'s literal
     took;
   - a combination: `L`'s path split it, since it is a literal of `L`.

   Every literal added this way names only values near at `L` already (a
   pair open at a branch that is not contradictory is open at the root), so
   no choice is near in the walked branch that is not near at `L`. That
   needs a pair's cases to name the subscripts of the reads paired, which
   the model did not do where two reads have one atom (`dupRead`, LEAN-L9.md,
   "Fixes to the shared statements"), and a disequality of `L` that the
   walk meets to be an item, which holds because every literal a branch
   gains is drawn from the problem's literals, their ways and the pairs'
   subscripts. The tree is finite, so the walk ends in a leaf that is not
   contradictory and has no open item: an open leaf of the other order. This
   does not use `Problem.WellFormed`.
4. **What the theory step must give.** Three statements, each a consequence
   of what items 798 to 800 prove of the theory step's meaning, stated by
   item 803 as `DerTheorySetMonotone`, `DerSolvedSetMonotone` and
   `DerInertLiterals` and proved by item 841; the proof of `DerChoiceFree`
   takes these three and neither `DerContradictionMonotone` nor
   `DerTheoryChoiceFree`:
   - *The verdict depends on the set of literals and grows with it.* For
     `ls` among `ls'`, under any two orders, `theory ch reads ls` implies
     `theory ch' reads ls'`. `DerContradictionMonotone` speaks only of
     literals appended and `DerTheoryChoiceFree` only of one list, while two
     orders build the same literals in different orders.
   - *What the solutions fix depends on the set and is kept.* For `ls` among
     `ls'`: no solution of `ls` gives none of `ls'`, and an expression over
     the atoms of `ls` and the reads that is zero, or constant, at every
     solution of `ls` is so, with the same constant, at every solution of
     `ls'`. This is what `isOpen`, `pairDiffs` and `heldApart` read.
   - *A literal the solutions already decide changes nothing.* Where `ls`
     has solutions, adding equalities zero at every solution, disequalities
     not zero at every solution and held apart by `ls`, and bounds the
     solutions fix at or below zero or write as they write a bound of `ls`,
     all over atoms of `ls` and the reads, leaves solutions, fixes no more, and makes the set
     contradictory only if `ls` was. It rests on the solving reaching the
     greatest set of solutions closed under its links (item 798's comparison
     of two runs) and on the tightened rows of two parameterizations of one
     set of solutions having the same rational solutions (item 800's row
     transfer). A disequality that is not held apart may change the verdict,
     since it makes a bound strict where the bound ends at the value it
     excludes: `x <= 1` and `x >= 1` with `x != 1`. The walk adds only
     disequalities held apart. One held apart by a disequality of `ls` is that
     disequality up to sign, and one held apart by a bound `e <= 0` excludes
     the value `e == 1`, which that bound's own row is already below, so
     neither makes a row fail that `ls` does not (`inert_row`).

## What this does not show

- No conformance case runs through the model's derivation yet
  ([LEAN-L9.md](LEAN-L9.md), "Which problems stand in for which cases"), so
  whether a state the checker forms can be one of the five problems is not
  known. `Problem.WellFormed` does not tie a join's bounds to the facts of
  its inputs, which STATE-4 computes them from; a bound that excludes every
  case, as in `nearBounds`, comes from a state with no valuation.
- The compiler's derivation was read, not run, on the five problems.
- The research's family with joins of three cases has no read and no
  written version, and the family with them has no join of three cases.
  The amendment's fixture `proof/Fixtures/DerivationOrderTesting.lean` has
  both: 336 well-formed problems with a version joined by a join of three
  cases and read, a written version, a second join of three cases in half of
  them, and facts drawn singly and in pairs from a pool of ten. On main's
  model at `c6053e0fd` some of them have outcomes the order changes (its
  check failed there, run
  [48019492191](https://github.com/Ming-Research/Whitefoot/actions/runs/48019492191));
  with the amendment and the fix every one has one outcome and one verdict on
  its state under the seven strategies, and the first proves some and not all
  (run [48019498489](https://github.com/Ming-Research/Whitefoot/actions/runs/48019498489)).
  `contradictoryState` of `nearDropped` with the names fixed is true under
  the seven strategies (the fixture's guard).
- Where two reads of one version have equal solved subscripts at the root
  and a third read makes an open pair with them, the compiler counts the
  first of the two and the rule each, so it may leave unprobed a join the
  rule probes. No problem run here has such reads, so no run shows the
  difference.
- Mode 6 was run on two families under seven strategies, and that every
  well-formed problem has one outcome under it is proved of the Lean model
  (`derChoiceFree_of`) from three statements item 841 proved, composed as
  `derChoiceFree` by item 797. The proof is of the model, not of the compiler's
  derivation, which was not compared with the model on problems with two
  reads of one atom.
