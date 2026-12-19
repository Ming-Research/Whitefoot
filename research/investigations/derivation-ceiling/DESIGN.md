# One derivation for every obligation: its ceiling, its joins and its build time

Status: design and criteria, written before any measurement. Results go to
`RESULTS.md` in later commits; nothing below changes once a number
is measured, except to correct a fact about the instrument, which RESULTS.md
then states.

Compiler baseline: main at `0b8b4ad348b9e75aafdf3f3dbaa034c7aba78635`
(specification as of that commit). The experiment compiler is a branch of that
revision that is never merged; RESULTS.md names its commit and the retention
tag that keeps it.

## Question

The redesign of the specification (item #352, its conclusion's section 4 and
the experiment E1 of its section 9) proposes that one derivation proves every
obligation: today's [RANGE-3] four steps (instances, definitions, theory,
decision), renamed, with a structural ceiling N per obligation whose excess is
a hard error. The difference-bound closure (ENT-4), the AUTO families and the
MSR-4 steps become shortcuts that never change a verdict. The owner chose this
direction on 2026-11-26 and asked for this experiment to settle four things
the proposal leaves open:

1. Which of today's provable obligations the derivation, as today's text
   states it, cannot prove, and whether each falls into the eight items the
   conclusion lists (its section 4 table).
2. Which structural quantity N counts and how large it must be.
3. Whether a join keeps only "the value of the arm taken" (a selector the
   derivation splits on) or also records the weakest bound every arm proves.
4. Whether a whole build stays within ten times a C build of similar scale
   and function.

A fifth part runs probe programs, such as `x != 2` proving `2 * x != 4`.

## What is measured

### The shadow derivation

The experiment compiler walks every function with the range walk, whether or
not it takes part today [RANGE-2], and poses every obligation record at its
site to the RANGE-3 derivation. Ordinary entailment still decides every
verdict. The shadow's answers, and all its counters, go only to a
tab-separated file. A conformance run of the experiment compiler that
reaches every declared verdict therefore shows that the shadow changed none.

From one run, two verdicts per program follow:

| Verdict | How it is read from the file |
| --- | --- |
| Handoff | Every record is proved by ordinary entailment, or else by the shadow. |
| Derivation alone | Every record is proved by the shadow. |

Obligations posed:

- Every record the walk already knows how to pose, in every conjunct, whether
  ordinary entailment discharged it or not:
  - [OP-4] bounds;
  - [OP-2] integer domains;
  - [OP-6] conversion domains;
  - [INV-1] loop invariants;
  - local invariants and certificates [INV-1, PRF-1];
  - call requirements [FN-8, OP-14].
- [OP-5] conditions, asked both ways: the condition true, and the condition
  false.
- Every range-clause obligation the walk owes today [RANGE-3].

Every other record (postconditions [FN-9], range formations [REF-4], the
separation families [EFF-5, OP-11, SHARE-2, REF-2] and [TYPE-11] requirements)
is either posed, if the experiment compiler learns to pose it, or written as
`not-posed:<kind>`. It is never dropped. Parallel permission's separation
queries [PAR-1, PAR-2] are not obligation records; their count is reported
and they are not posed.

### Three configurations, judged in the same compilation

| Configuration | Operand intervals of an operation row | Result range of a nonlinear row | Join |
| --- | --- | --- | --- |
| baseline | as ordinary S7 recorded them (spec RANGE-2, the operation sentence) | none (today's text) | selector only |
| remedy | the value interval defined by the derivation (below) | the row's result range, computed by the same fixed operation table from those operand intervals, added as literals on the result | selector only |
| remedy+join | as remedy | as remedy | selector, plus the weakest common bound (below) as an unconditional literal |

- **Value interval by derivation.** It is the tightest constant lower and
  upper bound that the theory step gives for a value over the walk's
  unconditional literals at that point, with no split: equalities solved over
  the integers, inequalities tightened, and Fourier-Motzkin projection onto
  the value. This is the definition the conclusion's section 4 proposes for
  the table's first row. The remedy configuration is the remedy under test for
  rows 1 and 2.
- **Weakest common bound at a join.** For a joined scalar value v and each w
  in {0} and the atoms paired with v's arm value in some arm's difference
  literal, take each non-contradictory arm's bound on `v_arm - w` by the same
  projection, and keep the weakest. This is the conclusion's first way out
  (ENT-5's weakest-bound join, moved onto values). It carries difference
  bounds only.

### Counters, per posed obligation

Each obligation gets one row per configuration:

- record identity: function, rule, kind, conjunct;
- ordinary answer (proved, refuted, unproved) and the ordinary route (below);
- shadow answer (proved, unproved, ceiling, unsupported, unreached,
  not-posed);
- atoms after step 2;
- instances;
- the three candidate N quantities;
- the largest case count of an open item;
- the product of the open items' case counts;
- branches of the full case analysis (no backjumping, which is the
  specification's analysis), and branches with the compiler's backjumping;
- maximum depth;
- time, split into forming the problem (steps 1 and 2) and judging it
  (steps 3 and 4).

An obligation posed on several incoming edges sums its times and branches and
keeps the maxima of the other counts.

The **ordinary route** is the step of ordinary entailment that proved the
record. Its values are:

- closure only;
- a fact resting on an S7 result range (`s7-result-bound`);
- contradiction;
- an AUTO family;
- MSR-4 step 6;
- MSR-4 step 7 (quotient);
- the power atom;
- the interval product;
- the origin view;
- a certificate fold;
- float decoding.

### Candidates for N

All three are counted on the problem's root, after steps 1 and 2 have added
every instance and definition and after the theory step has saturated the
root (forced choices decided, entailed rules fired). A root the theory
refutes counts **0**, in both join variants, and the ceiling is not consulted
for it.

| Candidate | What it counts |
| --- | --- |
| **N1** | The open items of the root: undecided definitions and choices, exclusions whose expression the solutions do not fix, disequalities whose difference the solutions do not fix, and pairs of reads of one version and projection that are neither identified nor held apart. |
| **N2** | The same item kinds counted syntactically, before the theory step: every choice, every exclusion and inclusion, every disequality, and every pair of reads of one version and projection with differently written index tuples. |
| **N3** | The open items of N1 that are connected to the goal's atoms. An item and an atom are connected when they share an atom; a read is connected to the atoms of its index tuple. |

Each depends only on the root's literal set, so no split order changes it.
Because the decision step only adds literals, an item fixed at the root is
never open below it, so N1 bounds every branch's depth. The full case
analysis is at most the product of the open items' case counts, so the
largest case count is recorded too: an exclusion with many members splits
into many gaps even when N is small.

## Workloads

- Every case of `tests/conformance/manifest.jsonl`, through the conformance
  adapter's ordinary compiler path.
- The programs of `tests/programs`.
- `apps/firn`, checked as `--graph apps/firn/modules.wfg --entry firn`.

Firn-wf, Halo-wf and Snowghost-wf are not measured in this record. The owner
chose (question `downstream-numbers`) to merge this record first and to
measure them in a later item that depends on #453, #454 and #455.

## Criteria, fixed before measuring

Throughout, "today-proved" means a record that ordinary entailment discharges,
or a range-clause obligation the walk proves at baseline.

### (1) The eight items are the whole difference

Every record that ordinary entailment proves and the baseline shadow does not
prove is classified, in this order:

1. **Item 1 or 2, recovered by the remedy:** proved under remedy.
2. **Item 7, recovered by the join:** unproved under remedy, proved under
   remedy+join.
3. **Item 1 or 2, not recovered by the remedy:** route `s7-result-bound` or
   interval product.
4. **Items 3, 4, 5, 6 and 8 by route:**

   | Route | Item |
   | --- | --- |
   | power atom | 3 |
   | MSR-4 step 7 | 4 |
   | origin view, or an identity of written expressions | 5 |
   | float decoding | 6 |
   | certificate fold | 8 |

5. **Walk implementation gap:** the shadow answered unsupported, or the walk
   forgot past its depth ceilings.
6. **Not posed,** by kind.
7. **Ninth kind:** anything else, each examined individually.

Records proved at baseline and unproved under remedy are listed apart as
"lost under the remedy".

**Rejects the claim that the eight items are the whole difference:** one or
more records in the ninth kind that individual examination does not move into
classes 1 to 6.

### (2) A structural count can serve as N

For each candidate q, its covering value is the largest q over today-proved
records. RESULTS.md gives:

- q's distribution;
- the records above a set of smaller values;
- at the covering value, the worst record's derivation time and full-analysis
  branch count.

**Rejects a candidate:** at its covering value, a today-proved record's full
case analysis reaches the instrument's cap of 2^20 branches, or its
derivation takes more than 1 s on the runner. Such a count does not keep the
work of every accepted obligation within a practical constant.

If every candidate is rejected, the result is "no usable quantity" for the
three candidates tested here, and it goes to the owner with the data.

### (3) The selector join alone suffices

Measured at the recommended candidate and value, for remedy and for
remedy+join:

- the records with q > 0;
- the records above the value;
- the total derivation time.

**Rejects "selector alone suffices":** the selector variant has today-proved
records above the value that the weakest-bound variant does not, or its total
derivation time over all workloads is more than twice the weakest-bound
variant's.

### (4) A whole build stays within ten times a C build

All on the 14900K runner, on one fixed core (`taskset -c 2`, as
`firn-check-time.yml` uses), with the compiler's processor budget set to one.

- **Whitefoot side:** a cold build of `apps/firn`: check, lowering, LLVM and
  link, with no `--cache`, to an executable.
  - It is timed with the experiment compiler in its timing mode: no counter
    file, one solve per obligation, no full-analysis re-solve, derivation
    intervals, and each join variant in turn.
  - The compiler's own timers give the ordinary-entailment time of the same
    run.
- **C side:** Redis 7.0.15 from the archive and SHA-256 that
  `research/experiments/redis-compat/run.sh` pins, built with
  `make distclean && make -j1` at its default `-O2`, dependencies included,
  on the same core.
- **Rounds:** one warmup and five rounds each. Medians and ranges are
  reported.
- **Verdict quantity:**
  `(Firn wall time - Firn ordinary-entailment time) / Firn KLOC`, divided by
  `Redis wall time / Redis KLOC`. It is judged per join variant.
- **KLOC:** non-blank lines of every source each build compiles:
  - Firn: the `.wf` sources of `apps/firn`, the `std::` module sources the
    graph compiles, and the runtime C units the build compiles.
  - Redis: the `.c` files on `make`'s compile lines, and the `.h` files under
    `src/` and `deps/`.
- **Reference only:**
  - main's compiler;
  - the experiment compiler's whole time;
  - the ratio without the per-KLOC division;
  - a multi-core pair (`make -j<n>` against the compiler's default budget).
- **Profile.** Each time is split into algorithmic work (branches,
  eliminations) and implementation overhead, with `perf` where the runner
  allows it and the compiler's phase timers otherwise. Where overhead
  dominates, RESULTS.md also estimates the time with it removed, marked as an
  estimate.

**Rejects "within ten times" for a join variant:** its verdict quantity is
above 10. The owner is then asked, with the data. If the 14900K cannot fetch
the Redis archive, both sides run on one hosted `ubuntu-24.04` runner
instead, and RESULTS.md says so.

### (5) Probes

Each probe in `probes/` is checked under every configuration, and RESULTS.md
gives the ordinary verdict and each shadow verdict.

- **Rejects the claim that the theory step needs no extra rule for greatest
  common divisors:** the probe `x != 2` proving `2 * x != 4` is unproved at
  baseline.
- **Rejects the conclusion's claim for one eight-item row:** that row's probe
  is proved at baseline.

## Who chooses

N (which quantity, and its value) and the join approach are the owner's
choices. RESULTS.md gives the data and a recommendation, and this work asks
the owner before it merges. No design-tree decision is written here, since no
code on main implements N or the join rule. The work that implements them
writes it from the owner's answers.

## Limitations

- The derivation measured runs on today's range walk: its storage versions and
  joins, not the single "value form" the redesign proposes. Its implementation
  gaps are counted apart (class 5) and are not language results.
- The weakest-bound join carries difference bounds only, as ENT-5's join does.
  It is an approximation of what a specified rule would record.
- The value interval projects the unconditional literals only. Instances of
  range facts and the definitions of joined values are not projected, since
  using them would need a split.
- The derivation-alone build time is the experiment compiler's time minus its
  measured ordinary-entailment time on one core, an estimate. The shadow keeps
  ordinary entailment, which the walk still reads at baseline.
- Per-obligation times come from CI runners that other jobs share. They rank
  obligations; they are not a timing benchmark. Criterion (4) uses the
  isolated timing run instead.
- Conformance cases and this repository's programs were written to exercise
  the compiler. Their distribution of N is not evidence of what real programs
  need (decision `language-choices-are-made-on-merits`). `apps/firn` is the one
  real program here; the downstream programs come later.

## Version 2: the owner's join rule

Status: criteria of the second experiment, committed before any of its
numbers. Everything above is version 1 as it was measured; its results move
to `RESULTS-v1.md`, and version 2's go to `RESULTS.md`. Nothing in this
section changes once a version-2 number is measured, except to correct a
fact about the instrument, which `RESULTS.md` then states.

### What the owner chose

The join rule comes from the join-derivation study, version 3 (commit
`d4b01a3c7` on the branch `join-derivation-study`: its `DESIGN.md`, section
"Version 3", and its `RESULTS.md`). Version 4 of that branch is not used.
The owner answered the study's seven choices and two questions of this work
on 2026-12-06, each with the recommended option:

| Question | The rule measured |
| --- | --- |
| `join-split` | No combined case split of `if` and `match` arms: a join records the bounds every arm keeps, and each near join is probed on its own |
| `limit-outcome` | What is out of reach is unproved, naming the join; no ceiling on joins; only an obligation's own problem keeps [RANGE-3]'s 4,096 atoms and 256 instances of one fact |
| `invariant-meaning` | A local invariant adds a fact and cuts nothing |
| `join-reach` | A join bound is computed over nearby literals only; an obligation reads everything |
| `forced-cases` | Obligations: probes repeated until nothing changes. [OP-5] questions: the bounds alone |
| `redundancy-basis` | The redundancy rule asks with the bounds alone, fixed apart from the derivation |
| `join-remedies` | Remedies (a) to (f) of the study, no free first split; a wide `match` records a transition bound only for an arm value that names the place's entry value |
| `fold-into-470` | This work measures the rule on today's range walk; #470 builds on the data |
| `downstream-numbers` | Firn is measured here from `apps/firn`; Halo and the downstream repositories in a later item |

There is no N: no structural count selects a verdict. Version 1's
criterion (2) is retired; its quantities N1 and N3 are still recorded, as
work data.

The study ran each option alone. It ran no candidate that combines no split
(`v3-ps-d`), the strict transition rule (`v3-ps-strict`) and questions asked
with the bounds alone (`v3-ps-q0`), so its numbers predict this rule only
where the other options do not bear on a program (criterion (3) below).

### Configurations, judged in one compilation

| Configuration | Operand intervals and nonlinear results | Joins | Splits |
| --- | --- | --- | --- |
| baseline | version 1's baseline: as ordinary S7 recorded them | today's selector definitions | every open item, as today |
| chosen | version 1's remedy: the derivation's projection, and each nonlinear row's result range on its result | the join rule below | the policy below |
| reference | as chosen, on the chosen walk's own state | today's selector definitions, every live join | every open item, as today |

- The reference is judged inside the chosen walk, at every record, on the
  same query: the chosen walk forms the problem once, and the reference
  judges it with every join kept and every item split, by today's search
  with backjumping, whose verdict is the full case analysis's (decision
  `range-solver-backjumps`). The chosen rule's join bounds are consequences
  of the joins' selector definitions, so they change no reference verdict.
- The timing mode runs the chosen configuration alone, with no reference
  and no counters.

### The join rule in the walk

At each join of the walk (an `if` or `match`, a value `match`, the join of
a loop's exits, an atomic block), the places whose arms hold different
values are the scalar bindings (integer values and Boolean tags) and each
measure of a container whose descriptor generation the arms change, for a
measure some arm has already named. For each such place, with `x0` its value
at the fork, `v` its joined value and `E_i` its value at the end of arm `i`,
the join forms candidate forms `F`:

- **State forms.** Each literal of the state at the fork that names the
  fork value of a place the arms disagree on, other than a join bound that
  is not offered, with the fork value of every such place replaced by the
  place's joined value. A fork value is replaced only where it is one value
  with coefficient 1 or -1; a literal naming any other fork value of a
  disagreeing place gives no candidate.
- **Transition forms.** `v - x0` and `x0 - v`; and `v - E_i` and `E_i - v`
  for each arm value `E_i` that names `x0` and is formed only of values that
  exist at the fork. An arm value that does not name `x0` gives no
  transition form (the wide-`match` rule of `join-remedies`).
- **Interval** (remedy d). `v` and `-v`.
- **Arm facts** (remedy a). Each inequality an arm's literals state over
  values that all exist at the fork. A nested join's bounds are literals of
  the outer arm, so they are arm facts of the outer join (nested arm facts).

For each form, each arm's supremum is the tightest constant upper bound the
theory step gives the form, with that arm's values in place of the joined
values, over the arm's literals connected to the form's values, with no
split and no definition of a joined value opened (`join-reach`). This is
version 1's projection. An arm whose literals are contradictory is left out.
When every other arm's supremum is finite, the join records `F <= c`, `c`
the largest supremum, as an unconditional literal.

- **A form that is both** a state form and a transition form is a state form
  (remedy f).
- **Weakened state bounds** (remedy c). A state bound whose `c` exceeds the
  constant of the literal it came from is recorded but not offered to a
  later join. Transition, interval and arm-fact bounds are never offered.
- **Live arms** (remedy e) count arms a split multiplies; with no join split
  there is nothing to count, and it is not implemented.
- No first split is free.

### What is split and what is probed

| Open item | Chosen | Why |
| --- | --- | --- |
| a join's arms (the state's live joins), the definition of a joined value or of a read through a joined version, the bare selector split, and the not-reached alternatives inside them | probed, never split | the if and match combinations `join-split` is about |
| the goal's counterexamples, conditional instances of range facts, call-footprint alternatives, access choices, read pairs, exclusions and inclusions, disequalities | split, as today | [RANGE-3]'s own case analysis over range facts and paths (decisions `split-on-any-open-item`, `match-exclusion-gaps`); no owner choice addressed it, and the study's model had none of it |

- A choice is of the first kind when each of its alternatives begins with
  `selector == arm` for a join's selector; the instrument recognizes it so.
- **Probing.** Today's saturation runs at every node: each undecided choice
  is tried one alternative at a time against the node's literals; an
  alternative the theory step refutes is dropped, and the only one left is
  added. It repeats until nothing changes (`forced-cases`). Below a split of
  the second kind the same saturation runs again. The study's model probes at
  the root only; this is a difference of the port.
- **Nearness** (remedy b). A choice of the first kind takes part only while
  it is near: the value it defines, or for a join's arms a value its arms'
  literals name, has been reached. The reached values are those of the
  node's literals other than join bounds and type ranges, of the range-fact
  rules, and of the choices of the second kind; they grow by the literals of
  each choice that saturation decides. An arm's condition counts as a stated
  fact here, which the model does not do.
- **Out of reach.** A record the chosen rule leaves open is unproved
  (`limit-outcome`). Its row records how many choices of the first kind were
  still undecided after the root's saturation: the joins it did not see.
- **Ceilings.** An obligation's own problem keeps 4,096 atoms and 256
  instances of one fact [RANGE-3], answered `ceiling`. A join bound's
  projection is not subject to them; the instrument counts projections over
  4,096 atoms.

### [OP-5] conditions

Each condition is asked both ways, as in version 1. The chosen
configuration asks with the bounds alone: the state's literals (path
conditions, definitions and join bounds) and type ranges, by the theory
step, with no definition opened, no probe and no split (`forced-cases`,
`redundancy-basis`). The reference judges the full problem, as version 1's
baseline did. Both answers are recorded beside ordinary entailment's.

### Local invariants

The walk adds a local invariant's literals to the state after proving it
(`CheckedStatement::Proof` in `range_judgment/walk.rs`); this is the fact
reading `invariant-meaning` chose, and it is not changed.

### Literal kinds the study's model lacks

| Kind | In the chosen rule |
| --- | --- |
| element reads | atoms, as today. A read through a joined version is defined by a choice of the first kind (probed, near by the read). Read pairs split as today. No bound is recorded for a storage place other than a scalar binding or a measure: such places keep their probed definitions alone |
| exclusions of an integer `match` | path literals, split into the gaps as today (decision `match-exclusion-gaps`); no candidate form comes from one |
| disequalities | split as today; no candidate form comes from one |
| nonlinear operation rows | version 1's remedy: the operands' intervals by projection and the row's result range on the result; the row's relations as today |

These follow the study's principle that a join keeps the bounds every arm
proves and splits nothing it did not choose to split; the second kind of
item is [RANGE-3]'s own derivation, which the study did not model.

### Counters

Per record and configuration, beside version 1's columns:

- the chosen verdict, the reference verdict, and whether the root's
  saturation alone refutes the problem (split nothing);
- probes at the root and below it, choices decided by probes, and splits by
  kind: choice, read pair, exclusion or inclusion, disequality;
- theory-step calls, and the literals and terms handed to them;
- choices of the first kind undecided after the root's saturation, and those
  near there;
- the reference's nodes and time.

Per join of the chosen walk: arms, disagreeing places, candidate forms,
projections, bounds recorded, the largest projection's literals and atoms,
projections over 4,096 atoms, and time.

### Criteria, fixed before measuring

#### (1) What the chosen rule loses, and why

Every record that ordinary entailment proves and the chosen rule does not is
classified, in this order:

1. **Out of reach:** the reference proves it. These are what the owner's
   choices lose on these programs; the population is the records of
   functions the walk takes part in.
2. **Lost under the remedy:** the baseline proves it.
3. **Item 1 or 2, not recovered by the remedy:** route `s7-result-bound` or
   interval product.
4. **Items 3, 4, 5, 6 and 8 by route,** as version 1's table.
5. **Walk implementation gap,** as version 1.
6. **Not posed,** by kind.
7. **Ninth kind:** anything else, grouped by version 1's routes
   (callee postconditions, linear routes, other).

`RESULTS.md` also gives the chosen and reference verdicts compared both
ways, and the records the chosen rule proves and ordinary entailment does
not.

**Rejects the claim that the owner's choices lose nothing on these
programs:** class 1 holds a record. **Rejects the instrument:** the classes
do not sum to the population.

#### (3) The chosen rule proves what the study predicts, at a cost no worse than quadratic

The probes of the questions, in `probes/`, with the predicted verdict and
its source. A source is a candidate the study measured whose options agree
with the chosen rule's on everything that bears on that program, or
"inferred", with the argument.

| Probe | Question | Sizes | Predicted | Source |
| --- | --- | --- | --- | --- |
| `q-swaps` | `join-split` | 1, 2, 4 | proved at 1, unproved from 2 | `v3-ps-d` (SWAPS) |
| `q-swaps-inv`, an invariant after each join | `join-split` | 4 | proved | `v3-ps-d` (SWAPSINV) |
| `q-samecond` | `join-split` | 1, 2 | proved at 1, unproved at 2 | `v3-ps-d` (SAMECOND) |
| `q-flagscut` | `invariant-meaning` | 2 | proved | `v3-ps-d` (FLAGSCUT) |
| `q-chainsym` | `join-reach` | 8 | proved | `v3-ps-d` (CHAINSYM) |
| `q-flagchain` | `forced-cases` | 8 | proved | `v3-ps-d` (FLAGCHAIN) |
| `q-order-xy`, `q-order-yx` | `forced-cases` | 4 | proved in both orders | `v3-ps-d` (ORDERXY, ORDERYX) |
| `q-guarded` | `redundancy-basis` | 8 | each condition undecided by the bounds; the final bound proved | `v3-ps-q0` (OP5) |
| `q-armfact` | `join-remedies` (a) | 2 | proved | `v3-ps-d` (ARMFACT) |
| `q-armcorr` | `join-remedies` (b) | 1, 2 | proved at 1, unproved at 2 | `v3-ps-d` (ARMCORR) |
| `q-tie` | `join-remedies` (f) | 4 | proved | `v3-ps-d` (TIE) |
| `q-matchshapes` | `join-remedies`, wide `match` | 16 | proved | `v3-ps-strict` and `v3-ps-d` (MATCHSHAPES) |
| `q-minsel` | `join-remedies`, wide `match` | 1, 2, 8 | proved at 1, unproved at 2 and 8; with `invariant m <= a_j` after join j, proved | inferred, below |

- **`q-minsel`, inferred.** Under the strict transition rule a join of
  `m = if a < m { a } else { m }` records `m_new <= m_old` and no bound
  against `a`. The obligation `m_k <= a_j` names `m_k` and `a_j`, and reaches
  `m_j` only through join bounds, so with no split the join that set `m_j`
  is not near and stays unprobed. At k = 1 the join is near and the probe
  decides it. `v3-ps-strict`, which splits within 16 cases, was measured
  unproved from 8 (MINSEL); without the split the loss starts at 2. The
  invariant puts `m_j <= a_j` among the literals as a fact.
- `q-matchshapes` is proved by the interval bound alone at any number of
  arms; `q-chainsym`, `q-flagchain` and `q-guarded` are also run at k = 64,
  128, 256 and 512, generated by the experiment's test.

**Rejects "proves what the study predicts":** a probe predicted proved by a
measured source is unproved after the port's faults are fixed. A difference
from an inferred prediction is reported, not a rejection; a difference is
explained as a fault of the port (fixed), a literal kind the model lacks, or
a combination the study did not run.

**Rejects "no worse than quadratic":** on the chains `q-chainsym`,
`q-flagchain` and `q-guarded`, the probes, or the literals and terms handed
to the theory step, summed over the function's records, at 2k exceed 5 times
those at k, for some k from 64 to 256. Times are reported beside the counts;
a time growing faster while the counts stay within the line is reported as
the theory step's cost, not as a rejection of the rule.

#### (4) A whole build stays within ten times a C build

Version 1's criterion (4), with its runner, rounds, KLOC rule and verdict
quantity `(Firn wall time - Firn ordinary-entailment time) / Firn KLOC`
divided by `Redis wall time / Redis KLOC`, measured with the experiment
compiler in its timing mode: the chosen configuration alone, no counter
file, no reference. The derivation measured sees only [RANGE-2]'s fact
sources, so alone it does not prove `apps/firn` (version 1, class "ninth
kind"); the time is of that derivation, and `RESULTS.md` says so beside the
verdict. The build holds the 14900K runner and starts only after the owner
allows it.

**Rejects "within ten times":** the verdict quantity is above 10; the owner
is then asked, with the data.

#### (5) Probes

Version 1's probes run again under the baseline and chosen configurations,
with ordinary entailment's verdict beside them.

### Limitations

- The rule runs on today's range walk, not on the redesign's value form.
- Bounds are recorded for scalar bindings and measures only; other storage
  places keep their probed definitions alone.
- Arm conditions count as stated facts for nearness, and probes run at every
  node, both more than the study's model does.
- The reference shares the chosen walk's state. Where the chosen walk's own
  judgments change that state (a loop exit literal the walk adds only when
  it proves the range non-empty), the reference sees the chosen state.
