# Shortcuts of the one derivation: results

Status: exploratory measurements of 2026-12-07, by the instrument and the
runs [README.md](README.md) names. The workloads are this repository's
conformance cases and `tests/programs`, which were written to exercise the
compiler, walked with stand-in facts; no real program gave the derivation an
obligation (section "`apps/firn`").

## What each fast step is on values, and whether [DER-1] proves what it proves

Once facts are about values and never removed, none of the three fast steps
keeps a state of its own: each is a procedure over the literals of one
obligation's problem, weaker than [DER-1] on that problem.

| Fast step of the active specification | Over a problem's literals | [DER-1] proves what it proves | The basis [DER-3] decides it |
| --- | --- | --- | --- |
| [ENT-4] rules 1 and 3: bounds added along a chain, the smaller kept | a sum of bound literals | yes, by the theory step on those literals | yes |
| [ENT-4] rule 2: a bound tightened at a disequality's constant, an exclusion's member at a bound's endpoint included | the disequality taken as `<` | yes, by the decision, which splits the disequality into `<` and `>` (an exclusion over its gaps); not by the theory step alone | no: the basis splits nothing |
| [ENT-6] `DIRECT`: the closed bound with the target's coefficients, or interval substitution | a sum of bound literals, each atom's own bounds among them | yes, by the theory step | yes where the bounds it reads need no rule 2 |
| [ENT-6] `AUTO`: one premise, two premises or one closed image subtracted, each sum also divided by a common factor of its coefficients with its bound rounded down | a sum of at most two literals and the bounds `DIRECT` reads | yes, by the theory step (below) | as `DIRECT` |
| [MSR-4] steps 1 to 6: the order in which those are tried, and the bridge | an order of the procedures above | yes | as above |
| [MSR-4] step 7 (the quotient bound), the interval product, the power atom, a domain over constants | row facts of the operation table in the draft (`spec/next/rules/08.tsv`, the rows that merge into [OP-17]) | they are fact sources of #471, no shortcut | |

**Why the theory step proves what `AUTO`'s rounded sums prove.** [DER-1]'s
theory step tightens each literal as it is written and nothing it derives,
and `AUTO` rounds the sum of two premises, which neither premise shows alone.
Let the premises give `S <= b`, k a common factor of S's coefficients, and
the target be `T <= c` with `T = S/k + R`. `AUTO` proves it where `R <= r` by
`DIRECT` and `floor(b/k) + r <= c`. Over the rationals the premises give
`T <= b/k + r`, and `b/k < floor(b/k) + 1`, so `T < c + 1`. The goal's
negation is `T >= c + 1`, so it has no rational solution with the premises:
the rounding moves the bound by less than one, and the negated goal of an
integer target already stands one away. A proof by `AUTO` uses one rounded sum
with the multiplier one, so this covers it.

The tests of question 1, on the instrument's commit:

- `x761_a_tightened_sum_of_two_premises_is_refuted_by_the_theory`: over four
  atoms each in a box, two generated premises, a factor of their sum's
  coefficients and a generated rest bounded by interval substitution, the
  theory step refutes the negated target in every generated case. Run
  47928850428: 5,997 cases, 138 of them with a bound that the division rounds
  down, 2,996 with premises that are consistent with the box; the test's own
  floor on the rounded cases (200) failed, and no case did. Run 47930184593,
  with 30,000 cases generated and floors the first run's rates meet: passed.
- `x761_a_bound_tightened_at_a_disequality_needs_a_split`: `x - y <= 3`,
  `x - y != 3` and `x - y >= 3` are not contradictory to the theory step
  alone and are to the decision. Passed in run 47928850428.

So a procedure that answers proved from rules 1 to 3, `DIRECT` or `AUTO`
over literals of the problem answers it only where [DER-1] proves the
obligation, and a procedure that uses rule 2 may not answer a question of the
basis.

## What the procedures prove

Run 47930184593. "Proved" is the derivation's own outcome; a procedure is
counted where it proves the same obligation.

| | Corpus (3,218 cases, 8,956 functions) | `tests/programs` (153 programs, 2,230 functions) |
| --- | --- | --- |
| posed (domains, invariants, postconditions) | 1,867 (827, 259, 781) | 2,102 (639, 185, 1,278) |
| proved, refuted, open, over a ceiling | 930, 14, 923, 0 | 1,301, 0, 801, 0 |
| of the proved: interval alone | 569 | 777 |
| closure alone | 784 | 1,230 |
| slice alone | 872 | 1,146 |
| first alone | 873 | 1,148 |
| interval or closure | 808 (87%) | 1,231 (95%) |
| those, or slice | 918 (99%) | 1,295 (99.5%) |
| proved by the search and by no procedure | 11 | 4 |
| proved by a procedure and not by the derivation | 0 | 0 |

- The first theory step of the search proves 873 of 930 and 1,148 of 1,301.
  Of the 57 and 153 it does not, the closure or the intervals prove 46 and
  149: these need rule 2, which the derivation reaches by a split.
- No procedure proved an obligation the derivation does not, over 3,969
  obligations.

## Where the time goes

Run 47930184593, milliseconds summed over the obligations of each kind.
"Search" is the derivation's decision after the ceilings, with the second
search and the undecided joins of an obligation not proved.

| Kind of obligation | Count | Facts and joins | Forming and ceilings | Search | first | Index and slice | closure | interval |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| corpus: proved by the first theory step | 873 | 22.2 | 15.2 | 24.7 | 12.0 | 8.5 | 2.0 | 1.8 |
| corpus: proved, not by it, by closure or interval | 46 | 0.1 | 0.6 | 3.0 | 0.7 | 0.3 | 0.1 | 0.1 |
| corpus: proved by the search alone | 11 | 1.6 | 0.3 | 0.9 | 0.2 | 0.1 | 0.0 | 0.0 |
| corpus: not proved | 937 | 20.6 | 16.0 | 245.6 | 22.8 | 9.6 | 1.7 | 2.3 |
| programs: proved by the first theory step | 1,148 | 53.8 | 13.6 | 44.3 | 27.7 | 13.5 | 1.7 | 1.5 |
| programs: proved, not by it, by closure or interval | 149 | 0.1 | 2.1 | 20.2 | 3.7 | 1.2 | 0.3 | 0.5 |
| programs: proved by the search alone | 4 | 0.0 | 0.1 | 0.4 | 0.1 | 0.0 | 0.0 | 0.0 |
| programs: not proved | 801 | 147.6 | 16.8 | 403.3 | 24.3 | 7.5 | 1.6 | 1.6 |

Over `tests/programs`, by the number of literals the problem gives with no
case:

| Literals | Count | Search | first | Index and slice | closure |
| --- | --- | --- | --- | --- | --- |
| up to 8 | 452 | 12.0 | 1.9 | 2.4 | 0.6 |
| up to 16 | 638 | 37.9 | 6.3 | 5.6 | 1.0 |
| up to 32 | 901 | 165.7 | 28.0 | 12.3 | 1.6 |
| up to 64 | 101 | 237.9 | 17.4 | 1.7 | 0.3 |
| up to 128 | 9 | 6.5 | 1.1 | 0.1 | 0.0 |
| more (158) | 1 | 8.2 | 1.0 | 0.0 | 0.0 |

The other totals of the same run, corpus and programs: forming the state
94.8 and 26.1; the joins' bounds 37.7 and 194.1; the intervals of the
operands of each exact `+` and `-` row [OP-18], 1,654 in 65.3 and 1,278 in
238.6. The largest problem held 49 and 59 atoms, 117 and 158 literals given
with no case; the largest slice 60 and 36 literals.

What this shows:

- **For an obligation the derivation proves, its time is in three parts of
  like size.** Over `tests/programs` the 1,301 proved obligations take 53.9
  in facts and joins, 15.8 in forming and the ceilings, and 64.9 in the
  search; over the corpus 23.9, 16.1 and 28.6.
- **One theory step costs more as the problem grows, and the closure does
  not.** Per obligation the first theory step takes 4 us at up to 8 literals,
  31 us at up to 32, 172 us at up to 64 and 1 ms at 158; the closure over the
  connected literals takes 1 to 3 us throughout, and the slice with its index
  5 to 17 us. An obligation reads every literal of its state [DER-1], so
  this cost follows the function's size, and the largest function here is
  small.
- **A split costs several theory steps.** The 149 obligations of
  `tests/programs` that the first theory step does not prove and the closure
  does take 136 us of search each, against 39 us for those the first step
  proves.
- **A shortcut placed after forming saves the search, not the rest.** Taking
  the closure and the intervals first, then the theory step on the slice, the
  search of the proved obligations would fall from 64.9 to about 9 over
  `tests/programs` (closure and intervals 4.0, the index about 3.6, the slice
  for the 70 they leave about 0.7, the search of the 6 left about 0.5) and
  from 28.6 to about 8 over the corpus: an estimate from the columns above,
  not a measurement of an implementation. That is about 40% and 30% of all
  the time the derivation spends on proved obligations.
- **The obligations not proved cost the most here, and say little.** Most
  are open because the walk has no fact for them; an accepted program has
  none.
- **[OP-18]'s intervals and the joins cost as much as the judgments.** Over
  `tests/programs` 1,278 intervals take 238.6, more than the 1,301 proved
  judgments, and the joins 194.1. No shortcut of this record touches either;
  the joins are item #787's.

## `apps/firn`

Run 47928850428: the walk formed the state of 486 functions of `apps/firn`
and posed nothing. Its arithmetic is written with wrapping rows (`+wrap`,
`-wrap`), which owe no domain, its sources hold two lines with `invariant`
and eleven with `requires` or `ensures`, and its subscripts go through calls
whose requirements the derivation does not pose before #471. The active check of the program took
5.6 s in that test, alone on one thread.

So no real program measures the shortcuts before the fact sources merge, and
the new checker does not run on the three downstream programs at all: it has
no consumer outside the compiler's tests.

## Against the study's build time

The derivation study measured its prototype, with no shortcut, on `apps/firn`
([derivation-ceiling RESULTS.md](../derivation-ceiling/RESULTS.md), "Criterion
(4)"): the walk and judgments took 1.14 s of a 15.13 s one-core build, and the
build's ratio per thousand lines against a Redis build was 1.04. If the
shortcuts took 40% from that 1.14 s, the build would be about 3% shorter. The
owner's condition, a build of the same order as a like Rust or C++ program's,
was met there without them.

## Limitations

- Stand-in facts on programs written to exercise the compiler: the shares
  above are of these workloads, not of real use.
- Only exact `+` and `-` domains, local invariants and some postconditions
  are posed; subscript bounds and call requirements, most of a real
  program's obligations, are not.
- The closure and the intervals are prototypes in the instrument: a dense
  matrix closed again after each tightening, abstaining over 160 nodes.
- The time of an obligation's facts includes the test-only `State::add`,
  which forms the facts of later blocks again after each added fact.
- One run on a shared runner; the second run's corpus took 22.5 s of wall
  time against 11.1 s in the first, and the corpus's phase times were about a
  third higher.

## For the implementation

- Take a shortcut after the problem is formed and found within its ceilings
  [DER-2], so that a problem over a ceiling has that outcome in both settings
  with no size estimate.
- Answer only proved. Refuted needs the search of the negated problem first,
  and open is the search's own answer.
- The closure answers no question of the basis or of [OP-18]'s interval.
- A port of [ENT-6]'s candidate families would prove a part of what the
  theory step on the connected literals proves, for a like cost.
- What a shortcut cannot save is forming, the facts, the joins and
  [OP-18]'s intervals; a later measurement on the downstream programs, once
  the fact sources and the downstream comparison exist, says which of those
  matters.
