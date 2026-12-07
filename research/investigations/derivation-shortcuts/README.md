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
5. Asked after the plan's first version: does [DER-1]'s own decision, run on
   the literals connected to the goal alone, prove what those procedures
   prove, and what does it cost beside them?

## The instrument

[instrument.patch](instrument.patch) is the whole instrument, a patch on the
work's branch at `ec7390f197b92396f2a18a19e5003dc966d308fd`; it is not on any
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
  joins. For a proved obligation the search is run and timed a second time.
- **The procedures.** Beside it, over the same formed problem, five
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
    every point of that box;
  - *part*: [DER-1]'s decision, the search itself, on a problem made of the
    slice alone, with no choice and no rule, a read that no literal of the
    slice names taken as a plain atom.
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
  on `1d26eb8cbd5425110913886f901f97df86355ef8`: the corpus and
  `tests/programs` with the time split by kind of obligation and by problem
  size, and the first probe with more generated cases.
- Run [47935780609](https://github.com/Ming-Research/Whitefoot/actions/runs/47935780609)
  on `f7b7d884773528ccc03c8f0cd2f12c124f00f5df`, the patch here: the same two
  workloads with the procedure *part*, the search run a second time, and the
  time of each setting over the proved obligations.
- Run [47943186418](https://github.com/Ming-Research/Whitefoot/actions/runs/47943186418)
  on `f6e3b37aa0f01c3d77223c9b0c77c5929bc60c70`, the implementation's
  measurement: the work's branch at `7d23304c3`, with the patch here applied
  (`git apply -C1`, leaving out its `tests/properties.rs`, whose test of
  question 1 is recorded below) and [rerun.patch](rerun.patch) on top. The
  latter times the implemented shortcut (`derive::shortcut::decide`, then the
  search where it does not prove) twice for each obligation, after the
  search's own two runs, and compares the second runs.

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

Added on 2026-12-07 after run 47935780609, still before any implementation.
That run showed that the search run a second time on the same problem takes
0.45 of its first run over `tests/programs` and 0.68 over the corpus, and
every procedure of the instrument runs after the search. The estimate above
compared procedures run later with the search's first run. So the
implementation's measurement gives both settings the same footing: each
obligation is judged twice with each setting and the second time of each is
the one compared. The threshold stays 60%. On that footing the instrument
measured 34% over `tests/programs` for the closure and the intervals followed
by the slice's theory step, and 39% for *part* (RESULTS.md, "The decision on
the connected literals").

The owner then took *part* as the work's one shortcut (W761's question
`closure-now`), so the criterion is applied to it.

Run 47943186418 meets it: over `tests/programs` the shortcut leaves 24% of
the search time of the proved obligations, and no outcome differs
(RESULTS.md, "The implementation's measurement").
