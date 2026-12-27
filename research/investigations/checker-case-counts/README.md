# How many cases, levels and paths the new checker meets

Question (#1751): how deep must case trials nest to prove what existing
programs need (the level bound k of #1749), how many distinct paths does a
reference hold when it enters a loop (the path bound K of #1750), and does any
program form a proof problem over DER-2's 4096 atoms?

The counts are in [RESULTS.md](RESULTS.md), the rows behind them in
`data.tsv`. They count work; they time nothing.

## Method

The new checker runs no derivation from the command line, so an ignored test,
`driver::tests::census_study::census_over_target` in the compiler, checks each
program and hands every function it built to the new checker's fact sources
and overlap permission. The counters are in
`compiler/src/semantic/kernel/derive/census.rs`, compiled only in tests and
off unless started. The level bound is
`compiler/src/semantic/kernel/derive/search/bounded.rs`, part of the real
search and compiled only in tests until #1749 turns it on; no verdict changes.

That describes the commits RESULTS.md names. #1749 has since made trials two
levels deep the checker's rule: the study now asks that rule for each level
(`derive/search/counted.rs`), a level counts the trials of draft DER-1, the
checker's own decision takes the place of the full search, and a relation is
no longer multiplied out, so `splits` and the sizes of expansions are gone.
The levels under the rule as built are in
[bounded-case-trials](../bounded-case-trials/README.md#levels-and-work-under-the-rule-as-built).

Targets: the conformance cases under the active rules (`conformance`), the
draft's cases and ledger under the draft's rules (`next`), `tests/programs`
(`programs`, which builds every function of `lib/std`), Firn's `firn-test`,
Halo's end-to-end program and Snowghost's renderer at the commits
`.github/measure-programs.pin` names, and the program shapes of
`census_study/shapes.rs`.

## What is counted

- A **case** is one case of a split that the full search examined. A case a
  backjump skips is not counted, and a probe is not a case.
- The **level** of a proved problem is the least number of nested case trials
  that proves it. At level 0 the branch is saturated: the theory, the probing
  of a join's choice as the full search does it, rules whose guards are
  entailed, and the disequalities two reads force. At level k every open item
  the full search would split (a choice that is no join's, a pair of reads, an
  excluded, included or unequal literal) is tried case by case at level k-1.
  Refuted cases are dropped; no case left proves the branch; one case left is
  adopted.
- **Setting A** never nests a choice at a join, so what it proves the full
  search proves; levels are counted under it. **Setting B** also tries a join's
  choice; only what it proves at level 2 that neither A nor the full search
  proves is listed.
- A level is **above 4** where level 4 does not prove the problem, and
  **unknown** where the trials ran out (5,000 a problem unless a job says
  otherwise).
- A problem is **open** where the full search does not prove it. That includes
  questions whose ordinary answer is no (whether a state is contradictory,
  whether two iterations are apart), not only unproved obligations; the data
  do not separate them. Open problems are in no level's count.
- A **path** at a loop's header is counted per reference and root, as static
  shapes (step kinds, subscripts ignored) before any summarizing: those of the
  paths that enter the loop, and apart from them those the back edges carry,
  the unchanged ones included. Also counted are the entering places with
  subscripts and the places of the settled description. At an ordinary join
  the distinct places are counted. A reference whose places the checker does
  not know, at a header or a join, is in no count and is listed. #1750's bound must count static shapes for
  these numbers to apply.
- **Size** is DER-2's count of atoms.
- Each run asserts that no bounded proof is denied by the full search or by a
  deeper bound.

A function judged twice with the same name and counts is counted once within a
target's run, not across targets or shards.

## data.tsv

One row per count: the CI run and job, the target, a `kind` (`functions`,
`histogram`, `greatest`, `listed`, `entry`, `level`, `shape`, `sum`,
`refusal`, `unsupported`, `unfinished`, `named`, `unproved`, `nested only`),
and its name, key and value. Histogram keys are a number or a range of
numbers; an `entry` row names where an exception occurs and how often. A
`listed` row of 0 says the run listed nothing of that name. The `named`,
`unproved` and `nested only` rows are lines a run printed, with the times each
was printed as the key. Run durations, and the instruction counts of run
51277633413 under O6091, are only in the CI logs.

## Running it again

Copy [tmp-census.yml](tmp-census.yml) to `.github/workflows/tmp-census.yml` on
the branch to count, run it through the engine (or push to a `wf-try/`
branch), and remove it before merging. Each target's rows are printed in a
step of their own. The shapes of two-way references are slow to count (minutes
for one problem at depth 10), so they have jobs of their own.

The variables of `census_over_target` that change what it does:

- `WHITEFOOT_CENSUS_SUMS` also sums each problem's case trials without and
  with nested joins. Some functions of Firn and Halo then take more than a
  run's time.
- `WHITEFOOT_CENSUS_FLIPS` counts nothing and only names the records that
  nested joins add, which all downstream programs finish in minutes.
- `WHITEFOOT_CENSUS_TARGET=files` judges the programs below
  `WHITEFOOT_CENSUS_SOURCE`, as those in [join-only](join-only/).
- `WHITEFOOT_CENSUS_FUNCTION` also names what stays unproved in that function.

[RESULTS.md](RESULTS.md) says at which commit and run each number was taken.
The template's `sums` jobs are the ones whose sums finished; the counts in the
tables were taken before the sums were added.

## Limits

- The two `when` programs (`range5-pos-children-fresh-values`,
  `der1-pos-a-guarded-range-fact-after-one-arm-writes`) have no level: the
  search does not try an undecided guard yet, which #1749 changes.
- Level 0 adds the disequalities two reads force; #1749's rule does not.
- Two cases whose instances come from two rounds did not finish in 3000 s.
