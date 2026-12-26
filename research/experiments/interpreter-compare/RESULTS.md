# Results

Each entry carries the run id it was read from.

## Hosted runner: the instrument runs (run 45677950409)

A run of the temporary workflow `tmp-interpreter-compare` (removed with this
work) on commit 513b2f2ce, pushed on 2026-11-25 at 18:42 UTC to a `wf-try`
branch of this work. Runner: GitHub's ubuntu-24.04, AMD EPYC 7763, Linux
7.0.0-1017-azure, clang 22.1.8. Every step succeeded. This host is not the
14900K and shares its machine, so the run shows that the stages work and
decides no ratio and nothing about the 14900K.

- The `inputs` and `selftest` stages passed, the Linux-only launch checks of
  `interp.py self-test` included. The step that restores the old `timeout`
  launch line into a copy of `interp.py` printed "the self-test fails with the
  old launch, as it must".
- `time`, 20 iterations, 2 rounds, `--trial`, CPU 1: the base's CoreMark took
  0.046 s; the candidate/base ratio was 0.9119 and the twin/base ratio 0.9431;
  no interval and no verdict (unresolved, "no floor given", fewer than six
  rounds). The residual over 6 runs: median 0.0004 s, maximum 0.0005 s, not
  checked against a limit. The manifest holds one digest for `image v2h-base`
  and `image v2h-twin`, 8be9a407fe60a0e6bf3ad69b27bcd20d8df01f8d537cbc388cc6c5566a8b49de;
  the candidate image differs (1bd4b129...).
- `sample`, 20 iterations: 397 samples of the base and 390 of the candidate.
  `[unknown]` held 265 and 255 of them (66.751% and 65.385%), samples outside
  every handler 19 and 28 (`wf_box_array_filled`). Handler rows, base and
  candidate: `I32LoadSD` 10 and 13 (2.519% and 3.333%), `BrTableN` 7 and 4,
  `I32LoadD` 7 and 3, `Call` 5 and 5, `I32AddSD` 5 and 5. Most samples of a run
  this short are not in a handler; the cause of the `[unknown]` share was not
  examined.
- `wallclock`, 3 launches per stand-in and chain, minimum / median / maximum
  wall time in seconds, and the median of wall time minus CPU time:

  | stand-in | chain | wall | residual |
  | --- | --- | --- | --- |
  | sleeper (0.21 s, no CPU) | bare | 0.2120 / 0.2126 / 0.2128 | 0.2106 |
  | sleeper | taskset | 0.2133 / 0.2133 / 0.2134 | 0.2105 |
  | sleeper | taskset+timeout | 0.2142 / 0.2144 / 0.2145 | 0.2105 |
  | counter (CPU bound) | bare | 0.3916 / 0.3919 / 0.3942 | 0.0004 |
  | counter | taskset | 0.4151 / 0.4207 / 0.4437 | 0.0005 |
  | counter | taskset+timeout | 0.3952 / 0.4159 / 0.4173 | 0.0004 |

  On this host the sleeper's wall time is its own time under every chain, with
  no step of 0.1 s, and the counter's residual is half a millisecond or less. It
  says nothing about the 14900K's `timeout`.

## Not recorded yet

These were planned for the 14900K, run from `main` by `compiler-compare.yml`
(group `wallclock`, then `interpreters,perf`, a workflow since retired) and
`interpreter-compare.yml`. Nothing is timed on that machine now; a later work
that needs one takes it on the NUC, where its numbers are not compared directly
with the 14900K readings below:

- the confirmation of what put the earlier `compiler-compare` wall times on a
  0.1 s grid: the 14900K's `timeout` and `taskset` (versions and paths) and the
  walls of the sleeping and counting stand-ins under each launch chain; the
  `wallclock` group and its stage are removed once this is recorded;
- the residual limit, chosen from the counting stand-in's wall minus CPU time
  in that run, and a separate later run judged against it;
- the noise floors measured by null runs: `compiler-compare.yml` (fib and
  CoreMark), and `interpreter-compare.yml` (CoreMark) at the iteration count
  not listed under "14900K noise floors of `interpreter-compare`" below, each
  with the settings it holds for.

## 14900K noise floors of `interpreter-compare`

Runs of `interpreter-compare` on 2026-11-26, dispatched from main (instrument
1d961ddab) on the 14900K (runner instances 14900k-2 and 14900k-3), CPU 2, 10
rounds, `residual_limit` 0.005 s, no floor given, so each run measured its own.
Candidate f6eeea63b, base ecbb44629 (the candidate's merge base with main);
the floor is the twin's spread over the base, which the candidate does not
enter. Single launches of one image at 2000 iterations took 0.52 s to 0.62 s
and at 20000 iterations 4.1 s to 5.9 s of CPU time.

| run | iterations | twin/base (95%) | twin noise | spread (upper end) | printed floor | residual median / max (s) |
| --- | --- | --- | --- | --- | --- | --- |
| 45822634878 | 2000 | 0.9998 [0.9942, 1.0114] | 0.0086 | 0.0060 (0.0114) | `coremark=0.0115` | 0.0003 / 0.0048 |
| 45821277644 | 20000 | 0.9935 [0.9377, 1.0033] | 0.0328 | 0.0108 (0.0623) | `coremark=0.0623` | 0.0014 / 4.6760 |

Both runs passed the residual check and so count as floor measurements. The
2000 run is clean: every launch's wall time is within 5 ms of its CPU time. In
the 20000 run five of the 30 launches (rounds 2, 3, 4, 7 and 8) took 0.1 s to
4.7 s of wall time more than their CPU time, and single launches took as little
as 4.1 s of CPU time against 5.6 s for the others. Other jobs shared the machine
then (jobs API, runner and UTC time): the `tests` job of `fast` run 45821663977
on 14900k-7 from 12:39:22 to about 12:43:07, and the `static` job of this
work's `fast` run 45822304427 on 14900k-2 from 12:43:25 to 12:44:24, which was
requested to wait for this run. The 20000 floor is therefore wider than the
machine's quiet state would give; its twin noise of 0.0328 is above the 0.02
resolution, so that run could not itself give a verdict.
The floors hold for this launcher, the byte-copy twin, CPU 2 and the
iteration count of their row (README, "Limits"). They are the floors given to
the deciding runs of the earlier workflow in
`research/investigations/match-dispatch/DESIGN.md`, "Sequential successor
bounds proved at load". The measurement `interpreter-compare` that replaced
that workflow judges `wall` against its own twin at the declared resolution and
takes no floor or residual limit, so these values do not carry over to it.

## NUC requests of the measurement `interpreter-compare`

Two requests on 2026-12-07 (UTC) through `run_tests`, on commit 164f552c4 (base
1834f51b7), one slice of six rounds each on the NUC's one core, every job
passed. The twin is the base's own source, so its ratio to the base is the
run's noise; the comparison they were made for, and the candidate's ratios, are
in `research/investigations/match-dispatch/DESIGN.md`, "Sequential successor
bounds proved at load".

| run | iterations | twin/base `wall` (95%) | twin/base `cpu` (95%) |
| --- | --- | --- | --- |
| 47771172312 | 2000 | 1.0003 [0.9691, 1.0435] | 1.0005 [0.9696, 1.0070] |
| 47771625941 | 20000 | 1.0010 [0.9910, 1.0124] | 0.9991 [0.9944, 1.0160] |

The 2000 interval's upper end comes from one round (round 5: the twin launch's
wall time was 0.8038 s, 0.0285 s above its CPU time). The 14900K floors above
do not carry to these requests.

## Before the fix

The first `compiler-compare` rounds on the 14900K read all 30 fib launches at
0.302 to 0.303 s and all 30 CoreMark launches at 0.402 to 0.403 s, while fib's
user plus sys time was about 0.21 s. Their spreads, floors and "no change"
verdicts are not evidence.
