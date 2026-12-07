# Shortcuts of the one derivation

Item #761 (work W761) asks for the difference closure, AUTO and MSR-4 as
shortcuts of the new checker's one derivation
(`compiler/src/semantic/kernel/derive`, item #470), with a setting that turns
them off and the same outcome either way. The draft's [DER-1] is the only
derivation the specification states; `spec/next/rules/retired.tsv` and
`rules/11.tsv` say that the three fast steps of the active specification
([ENT-4]'s closure, [ENT-6]'s AUTO, [MSR-4]'s steps) leave it as shortcuts
that may not change a verdict.

This record holds what W761's research measured before its plan was written.
[RESULTS.md](RESULTS.md) gives the numbers and what they show.

## Status

The measurements of 2026-12-07 are exploratory: the questions below were
written before the runs, but no criterion that would reject a proposal was.
The criterion at the end of this file is written before the implementation's
own measurement and is the one that measurement is judged by.

## Questions

1. What is each of the three fast steps once facts are about values, and does
   [DER-1] prove every obligation it proves, on the same problem? Does the
   basis [DER-3] decide it too?
2. Where does the derivation's time go, per obligation: the state's facts and
   joins, forming the problem, the ceilings, the first theory step of the
   search, the rest of the search?
3. How many proved obligations would a cheaper procedure over the same
   problem prove, and at what cost: interval substitution, a difference
   closure, the theory step on the literals connected to the goal?
4. Does any of them prove an obligation the derivation does not?

## The instrument

[instrument.patch](instrument.patch) is the whole instrument, a patch on the
work's branch at `fa094a3699215e732806268a01229dbc9029d8ab`; it is not on any
branch. It adds a test-only module `kernel::derive::profile` and three report
tests, each of which fails on purpose with its report as the message, as the
derivation study's did.

- **The walk.** The fact sources of #471 have not merged, so the walk gives
  each function the facts the probes' stand-in gives
  (`compiler/src/semantic/tests/kernel_derive/stand_in.rs`): the function's
  requirements at entry, a branch's comparison on each arm, the result of an
  exact `+` or `-` whose domain is proved, and a proved local invariant. It
  poses the domain of each exact `+` and `-` row (both bounds as one
  conjunction), each local invariant, and each unrouted postcondition of a
  function with one result at each return.
- **The derivation.** Each obligation is judged as `derive::judge` judges it,
  each phase timed: the state's facts (the joins' bounds apart), forming,
  the ceilings, the search of the problem with the goal's negation, and for an
  obligation not proved the search with the goal held and the undecided
  joins.
- **The procedures.** Beside it, over the same formed problem, four
  procedures answer whether the goal is proved, each alternative of the
  goal's negation taken in turn:
  - *first*: the theory step on every literal given with no case, which is
    the first thing the search does;
  - *slice*: the theory step on the literals connected to the alternative: a
    literal is connected when it names an atom of the alternative or of a
    connected literal, a read being linked with the atoms of its subscripts
    and with the other reads of its version;
  - *closure*: over the slice, [ENT-4]'s rules 1 to 3 on the bounds between
    two atoms, or one atom and zero, with coefficients 1 and -1, each bound
    tightened as it is written and at each disequality's constant;
  - *interval*: over the slice, each atom's interval from the bounds and
    equalities that name it alone, and a literal of the alternative false at
    every point of that box.
- **Guards.** A walk that takes more than 10 s is abandoned and named; none
  was.

Times are wall time per thread on the fast workflow's runner, which other
jobs share, with debug assertions on (the `gate` profile). They rank phases
and procedures; they are not a benchmark.

## Runs

- Run [47928850428](https://github.com/Ming-Research/Whitefoot/actions/runs/47928850428)
  on `010ca66c4871c471b2d30a160157f7f93b6084a2`: the corpus, `apps/firn`, and
  the two probes of question 1.
- Run [47930184593](https://github.com/Ming-Research/Whitefoot/actions/runs/47930184593)
  on `1d26eb8cbd5425110913886f901f97df86355ef8`, the patch here: the corpus
  and `tests/programs` with the time split by kind of obligation and by
  problem size, and the first probe with more generated cases.

## Criterion for the implementation's measurement

Written on 2026-12-07, before W761's shortcuts exist. The proposal is that
the shortcuts lower the time the derivation spends on the obligations it
proves. With the report test of the patch rerun on the implementation, over
`tests/programs`, with the shortcuts on and off in one run:

- the proposal is **rejected** if the search time of the proved obligations
  with the shortcuts on is more than 60% of that with them off, or if any
  outcome differs between the two settings;
- RESULTS.md's estimate is that it falls to about 15% there, and to about
  30% over the corpus.

A rejection means the shortcuts are taken out again and the cause is
measured before anything else is tried.
