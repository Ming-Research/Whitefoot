# The join rule's revision and its cost on long chains

Item #787 changes the draft's join rule [STATE-4] (`spec/next/kernel-spec.md`)
and the new checker's join (`compiler/src/semantic/kernel/derive/join.rs`) in
the four places the study #783 found. #783 measured that, under the rule as
drafted, the work the joins hand to the theory step on a chain of tens of
joins grows 7.75 to 11.55 times each time the chain doubles (run 47886553833,
[one-derivation-on-values](../one-derivation-on-values/RESULTS.md)). This
record states the question, the arms that answer it, and the criterion, all
written before the first measured run. [RESULTS.md](RESULTS.md) gives the
numbers.

## The four changes

- **E1.** An input is left out of a join only where the basis finds its facts
  contradictory [DER-3], not where the whole derivation does.
- **E2.** An arm form comes from a fact a remaining input holds that the
  fork's state does not hold. The code before took none from a fact every
  input holds.
- **E3.** A join's supremum of a form reads another join's bound where the
  bound names a connected value, and connects nothing further through it (the
  owner's #450 `join-reach`). It reads the type ranges of the connected
  values. A bound the type ranges of its own values give is not recorded.
- **E4.** A state form's margin is the sum of this join's recorded movement
  bounds of the places it names, each in the direction that raises the form
  (#783 `carry-rule` option 1).
  - A form whose margin is at most 0 is not bounded. The join carries it, at
    the constant it came from, to later joins. A carried form is no fact, and
    only a later join whose fork the carrying join dominates reads it.
  - Where such a form names only the join's joined values, the join also
    records it at its constant plus its margin. This came from arm R-own
    below, added after the testing of #787; the four changes as first
    written recorded none.
  - Any other state form is bounded and recorded, including where its bound
    is its constant plus its margin (#787 `equal-bound` option 1). Its bound
    is carried where it is at most that constant.

## Question

With these changes, does the derivation's work on chains of joins grow at most
five-fold per doubling of the chain? Do the probe programs keep their
verdicts? Which change brings which part of the drop?

## Arms

Each arm adds one change to the one before, so each drop can be attributed to
one change:

| Arm | Code |
| --- | --- |
| B0 | main at `ff29558554e0` as merged into the branch, the join as #470 merged it |
| B1 | B0 and E1 |
| B2 | B1 and E4 |
| B3 | B2 and E3 |
| B4 | B3 and E2: the change as merged |
| B3-drop | B3 with a bound at its constant plus its margin left unrecorded (`equal-bound` option 2), measured for the record of the owner's choice and not merged |

B1 to B4 and B3-drop are the merged code with the later changes taken out,
built on the merged code's interfaces. B0 is main's code with the new probe
file.

## Instrument

The chain test `semantic::tests::kernel_derive::probes` reports, for each
chain and each length:

- the probes;
- the theory-step calls;
- the literals handed to the theory step, in all and in the joins, the joins'
  input checks included;
- the wall time of the judgment.

A report-only commit makes the test fail with that report. The chains:

- q-chainsym, q-flagchain and q-guarded, from #450;
- q-guarded-goals: q-guarded with a goal after each join;
- q-steps: q-chainsym with an inequality over the current value after each
  step.

B0 and B1 are measured at 16, 32 and 64. B0's q-guarded at 64 took 249 s
(run 47915916334), and at 128 it is extrapolated to about 340 million
literals. From B2 on, each arm gets one 16/32/64 sample, then 64/128/256.

## Criterion, written before the runs

From the item's background:

1. On every chain, each doubling of the length multiplies each of the three
   counts at most five-fold.
2. The 21 probes of #450 keep the verdicts #470 gives them, and `q_tie_k4` is
   proved.
3. The new probes get the verdicts below.
4. The corpus test and the tripwire test pass.

Where a change fails one of these, that change does not merge, and the data
goes back to the owner.

## Expected verdicts of the new probes

| Probe | B0 | B1 | B2 | B3 | B4 | B3-drop |
| --- | --- | --- | --- | --- | --- | --- |
| `q_carry_k3` | proved | proved | proved | proved | proved | proved |
| `q_pop_k3` | proved | proved | proved | proved | proved | proved |
| `q_reread_k2` | proved | proved | proved | proved | proved | open |
| `q_reread_two_k2` | proved | proved | proved | proved | proved | open |
| `q_carry_across_paths` | not proved | not proved | not proved | not proved | not proved | not proved |

These are inferences from hand traces against the draft and the code, not
measurements:

- `q_carry_k3` is #783's minimal example.
- `q_pop_k3` is three conditional takes from the back of a sequence whose
  length is an integer. The form through a deque's length waits for the call
  facts of #471.
- The two `q_reread` probes are the plan review's witnesses.
- `q_carry_across_paths` is the design review's witness. Its goal is false at
  a = 100, b = 5, so no arm proves it; on a commit whose joins read carried
  forms with no domination test, it is proved.

## Arm R: a kept form recorded at its constant plus its margin

Written before its runs. The testing of #787 added two probes:

- `q_reread_kept_k2` and `q_reread_kept_two_k2` are the two `q_reread`
  programs with each arm moving its places so that the form keeps its
  constant. The form's margin is then 0, where `q_reread` has 1.
- B0 proves both, and B4 leaves both open (runs 47987254055 and 47987250475).
- The cause is the same as for `q_reread` on B3-drop. The first join carries
  `x <= 10` and records no bound of it. Each later join's supremum reaches
  the first join's value only through that join's movement bound, which it
  reads without following it (E3). So `x0 <= 10` is not connected.

Arm R is B4 with one clause changed: a state form `F <= k` whose margin m is
at most 0 is still not bounded, and is still carried at k. The join also
records `F <= k + m`, as it records a bound, with no theory call. This is
`equal-bound` option 1 extended to margins of at most 0.

Expected, inferred from hand traces and not measured:

| Probe | B4 | R |
| --- | --- | --- |
| `q_reread_kept_k2` | open | proved |
| `q_reread_kept_two_k2` | open | proved |
| every other probe | as above | as B4 |

Criterion:

- items 1 and 2 of the criterion above, at 16, 32 and 64;
- the verdicts in this table;
- the moved-place soundness test passes, and fails once on a commit that
  records `F <= k + m - 1`.

The risk is q-guarded. Its j-th join carries about j forms with the margin
0, and R records each of them. So each later supremum that reaches the
joined value reads about j more bounds. If a join poses O(1) suprema, the
literals stay about four-fold per doubling. If it poses O(j), they grow
about eight-fold, and R fails item 1.

## Arm R-own: only a kept form over the join's own values recorded

Written after R's runs, before R-own's. R failed item 1 on q-guarded-goals
([RESULTS.md](RESULTS.md#arm-r)).

R-own is R with the recording narrowed. A kept form is recorded only where
every value it names is a value this join joins.

- Both new probes need only such forms: `x <= 10`, and `lo - hi <= -3`.
- q-guarded's carried forms `next_k - i <= 1` name `next_k`, which is a value
  from before the fork, so R-own does not record them.

Expected, inferred and not measured:

- the two probes proved, as on R;
- every count of every chain equal to B4's, since none of the five chains
  has a kept form over its join's own values alone;
- the criterion as for R.

## Probe `q_reread_far`: a kept form over a value no join joins

Written before its runs. The plan review of #787 traced a counterexample to
the inference `kept-own-values` option 1 rests on, that a kept form naming
another fork value is rebuilt through that value:

- `x0 >= 3`, `x0 + 3 <= w`, `w <= 1000`.
- k joins each take `x` down by one or keep it.
- Two later joins each give `w - x` or 3, as `y` and `z`, and the goal is
  `y + z >= 6`.

R-own records nothing at the k joins, because the form `x - w` names `w`,
which no join joins. A later supremum reaches `x0` through `x0 + 3 <= w`, and
takes a join's movement bound only where that bound names a reached value.
With k = 3, the middle join's bound `x2 - x1 <= 0` names neither `x0` nor
`x3`, so the chain from `x3` back to `x0` breaks.

Expected, from the review's hand trace and not measured:

| Probe | B0 | B4 | R | R-own |
| --- | --- | --- | --- | --- |
| `q_reread_far_k2` | proved | open | proved | proved |
| `q_reread_far_k3` | proved | open | proved | open |

If R-own leaves `q_reread_far_k3` open, the ground of `kept-own-values`
option 1 is refuted, and the choice goes back to the owner with this run.

## Expected growth

Inferred, not measured. On q-guarded at join j:

- The forms `next_k - i <= 1` have the margin 0 and are carried with no theory
  call.
- `i - next_j <= -1` has the margin 1, and its bound equals its constant plus
  its margin.
- `i - n <= -1` is bounded at -1 and carried.

Each supremum reads the O(j) earlier bounds naming `n` without following
them, so the literals grow about four-fold per doubling.
