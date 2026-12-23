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
  the time the derivation spends on proved obligations. Run 47935780609
  measured the settings and found less, because these columns compare
  procedures run later with the search's first run (section "The decision on
  the connected literals").
- **The obligations not proved cost the most here, and say little.** Most
  are open because the walk has no fact for them; an accepted program has
  none.
- **[OP-18]'s intervals and the joins cost as much as the judgments.** Over
  `tests/programs` 1,278 intervals take 238.6, more than the 1,301 proved
  judgments, and the joins 194.1. No shortcut of this record touches either;
  the joins are item #787's.

## The decision on the connected literals

Run 47935780609, after the plan's first version, asked whether one shortcut
could stand for the two: [DER-1]'s own decision on the slice alone
(*part*). Its ground would be [DER-1]'s sentence that a set stays
contradictory when literals are added to it and each split covers its item's
cases, so whatever part of a problem's literals the decision refutes, it
refutes the problem.

| | Corpus | `tests/programs` |
| --- | --- | --- |
| proved by the derivation | 930 | 1,301 |
| of those, proved by the closure, the intervals or the slice's theory step | 918 | 1,295 |
| proved by *part* | 919 | 1,295 |
| proved by one of those three and not by *part* | 0 | 0 |
| proved by a procedure and not by the derivation | 0 | 0 |

Milliseconds over the proved obligations. The two settings include the index
and the connected literals, and the search run again for an obligation they
do not prove.

| | Corpus | `tests/programs` |
| --- | --- | --- |
| the search, first run | 25.9 | 95.2 |
| the search, run again | 17.5 | 43.2 |
| closure and intervals, then the slice's theory step | 9.4 | 14.6 |
| *part* | 16.4 | 16.8 |

The same four over `tests/programs`, by the number of literals given with no
case: up to 8, 3.5, 2.2, 1.2 and 1.9; up to 16, 18.5, 12.1, 2.4 and 4.7; up
to 32, 29.4, 22.3, 6.8 and 8.3; up to 64, 40.7, 5.0, 4.0 and 1.7; up to 128,
3.1, 1.6, 0.1 and 0.1. Over the corpus: up to 8, 6.2, 2.9, 2.6 and 3.8; up to
16, 7.0, 5.2, 2.7 and 3.7; up to 32, 8.2, 7.0, 3.2 and 7.5; up to 64, 4.1,
2.0, 0.4 and 1.0; up to 128, 0.4, 0.4, 0.5 and 0.5.

For the obligations not proved, the two shortcuts add 11.0 to the 223.1 of
the search over the corpus and 10.9 to 430.7 over `tests/programs`; *part*
adds 11.0 and 22.4. *part* took 2,369 theory calls and 79 splits over the
corpus's 1,867 obligations and 2,676 and 208 over the 2,102 of
`tests/programs`.

What this shows:

- **The search's first run is no fair base.** Run again on the same problem
  it takes 0.68 of its first run over the corpus and 0.45 over
  `tests/programs`, and every procedure runs after it. The cause was not
  separated by a measurement (guess: the first run is the first to touch the
  problem's memory). Against the search run again, the two shortcuts leave
  54% over the corpus and 34% over `tests/programs`, not the 30% and 15% the
  earlier section estimated.
- ***part* proves what the two shortcuts prove.** It proved every obligation
  that the closure, the intervals or the slice's theory step proved, one more
  over the corpus, and none the derivation does not.
- **Over `tests/programs` it costs nearly what they cost; over the corpus's
  small problems it saves almost nothing.** It leaves 39% of the search run
  again over `tests/programs` against their 34%, and 94% over the corpus
  against their 54%: over the corpus, where a problem gives up to 8 literals
  or between 17 and 32, the decision on the slice with its index costs more
  than the search run again (3.8 against 2.9, and 7.5 against 7.0). *part* as
  measured copies the problem's atoms and builds a problem for each
  alternative, which an implementation need not.
- **Of all the time of the proved obligations, the shortcuts take a quarter
  at most.** With the facts and joins (55.4), forming and the ceilings (19.2)
  and the search run again (43.2), the proved obligations of `tests/programs`
  take 117.8; the two shortcuts save 28.6 of it (24%) and *part* 26.4 (22%).
  Over the corpus, of 61.4 they save 8.1 (13%) and 1.1 (2%).

One run on a shared runner, and totals of tens of milliseconds: over
`tests/programs` the two settings differ by 15%, less than the third by which
the corpus's phase times differed between the two earlier runs
("Limitations").

## The implementation's measurement

Run 47943186418, by the criterion README.md wrote before the implementation:
the implemented shortcut (`compiler/src/semantic/kernel/derive/shortcut.rs`,
the decision on the given literals connected to the goal, tried after the
ceilings) over the same walks as the runs above. Each obligation's search
ran twice, then the shortcut, followed by the search where it does not
prove, ran twice; the second runs are compared. Milliseconds over the proved
obligations:

| | Corpus | `tests/programs` |
| --- | --- | --- |
| proved by the derivation | 930 | 1,301 |
| proved by the shortcut | 656 | 1,219 |
| no part tried, the part being the whole problem | 260 | 76 |
| a part tried and not refuted | 14 | 6 |
| proved by the shortcut and not by the search, of every obligation | 0 | 0 |
| the search, second run (shortcut off) | 19.2 | 57.8 |
| the shortcut then the search where needed, second run (on) | 15.0 | 14.0 |
| on as a share of off | 78% | 24% |

By the number of literals given with no case, off then on, over
`tests/programs`: up to 8, 2.3 and 1.7; up to 16, 16.2 and 4.3; up to 32,
29.6 and 6.5; up to 64, 8.1 and 1.4; up to 128, 1.5 and 0.1. Over the
corpus: up to 8, 2.8 and 2.2; up to 16, 4.9 and 3.6; up to 32, 6.8 and 7.2;
up to 64, 4.3 and 1.2; up to 128, 0.4 and 0.8.

Over the obligations not proved, which the search judges in either setting,
the shortcut adds 10.8 over the corpus (to 172.4 of the search and the rest)
and 23.3 over `tests/programs` (to 475.1).

What this shows:

- **The criterion holds.** Over `tests/programs` the shortcut leaves 24% of
  the proved obligations' search time, under the 60% that would have
  rejected it, and no outcome differs.
- **It costs about what the instrument's *part* cost in the same run.** In
  run 47943186418, *part* followed by the search where it does not prove read
  13.8 over `tests/programs` and 12.1 over the corpus, beside the
  implementation's 14.0 and 15.0; run 47935780609 had read *part* at 39% and
  94% of the search's second run, against 24% and 63% here. The shares move
  between runs of the shared runner by more than the two procedures differ.
  The implementation builds one part with the negation's alternatives as one
  choice, where *part* built one for each alternative, and tries no part where
  it would be the whole problem.
- **Small problems still gain little, and some bins lose.** Over the corpus,
  where 260 of the 930 proved problems are wholly connected to their goal and
  so try no part, the shortcut leaves 78%, and the bins of 17 to 32 and 65 to
  128 literals read slower with it on (7.2 against 6.8, 0.8 against 0.4).
  These are tenths of milliseconds on a shared runner.
- **Where it does not prove, it costs about half what it saves over
  `tests/programs`, and more than it saves over the corpus.** It adds 23.3 to
  the obligations not proved over `tests/programs` and saves 43.8 on the
  proved ones; over the corpus it adds 10.8 and saves 4.2. Most obligations of
  both workloads are open for want of the fact sources, which an accepted
  program's obligations are not, so item #790's measurement on the downstream
  programs is what weighs the two.

One run on a shared runner, and totals of tens of milliseconds.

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

The fact sources have merged since; [DOWNSTREAM.md](DOWNSTREAM.md) measures the
shortcut on the three downstream programs.

## Against the study's build time

The derivation study measured its prototype, with no shortcut, on `apps/firn`
([derivation-ceiling RESULTS.md](../derivation-ceiling/RESULTS.md), "Criterion
(4)"): the walk and judgments took 1.14 s of a 15.13 s one-core build, and the
build's ratio per thousand lines against a Redis build was 1.04. If the
shortcuts took from that 1.14 s the 24% that run 47935780609 measured of the
proved obligations' time over `tests/programs`, the build would be about 2%
shorter. The owner's condition, a build of the same order as a like Rust or
C++ program's, was met there without them.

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

The owner took the decision on the connected literals (*part*) as the one
shortcut of W761 and left the difference closure to item #790, which
measures the shortcut on the downstream programs once the fact sources have
merged (W761's question `closure-now`). The implementation follows the
points below; section "The implementation's measurement" gives what it
measured.

- Take the shortcut after the problem is formed and found within its
  ceilings [DER-2], so that a problem over a ceiling has that outcome in both
  settings with no size estimate.
- Answer only proved. Refuted needs the search of the negated problem first,
  and open is the search's own answer.
- The part takes only literals given with no case: its ground is [DER-1]'s
  sentence about literals added to a set, and a literal that holds in one
  case is not one of the set.
- The shortcut splits, so it answers no question of the basis [DER-3] or of
  [OP-18]'s interval.
- The search of the part pairs only the reads the part names.
- Where the part is the whole problem it saves nothing, and over the
  corpus's small problems it saved almost nothing: the measurement of the
  implementation says whether that matters.
- What a shortcut cannot save is forming, the facts, the joins and
  [OP-18]'s intervals; item #790's measurement on the downstream programs
  says which of those matters, and whether the closure is worth adding in
  front.
