# One derivation for every obligation, version 2: results under the owner's join rule

Status: measurements of 2026-12-06 and 2026-12-07 against the criteria of
`DESIGN.md`, section "Version 2", fixed before any of these numbers was
taken. Criterion (4), the build time, ran on a runner other jobs shared, as
the owner chose in place of holding the 14900K (below). Version 1's results,
measured on 2026-11-26 under the hard ceiling N and the selector join, are
[`RESULTS-v1.md`](RESULTS-v1.md).

The rule measured is the one the owner chose on 2026-12-06, question by
question, with the recommended option each time; `DESIGN.md`, "What the owner
chose", lists the answers. Version 1's two questions to the owner (the
ceiling's quantity and the join approach) were withdrawn at the owner's
request before these answers, which replace them: there is no ceiling N, and
the join keeps the bounds every arm proves.

## The instrument

- **Experiment compiler.** Branch `e1-v2`, never merged, on main at
  `13601ed37b3b8df9e5b799ca4283f0f4e56b59e7`. Its final commit is
  `8aa3225c51a78aa1c9bfd14d452c88326f2f5747`, named by the retention tag
  `derivation-ceiling-prototype-v2`, which was made in the work's local
  repository and is not confirmed on origin. The shadow walk, the counters, the
  analysis script `e1_analyze.py`, the timing script `e1_time.py` and the
  tests that run them (`compiler/tests/conformance/adapter.rs`, the tests
  named `e1_*`) live on that commit; the probes are also here. The runs
  below name their commits. Every one before the reach check and the build
  time ran on `30356fce1dc098bb9d972e5080a6d2ebbb53a54b` or an ancestor of it.
  The two commits after it add the near-only obligation switch, which is off
  unless its check turns it on, and the load average before each timed
  build. `e1_probes` on the final commit gives every probe goal the same
  answers as the table below (run
  [47772650915](https://github.com/Ming-Research/Whitefoot/actions/runs/47772650915)).
- **How a report reaches this record.** Each report test runs in the fast
  workflow on the 14900K and fails on purpose, its message the report (the
  JUnit file keeps a failed test's output, and the job log needs a signed-in
  reader). The message's first line states the test's own checks:
  `problems: none` is a pass. The engine keeps the last 64 KiB of a message;
  every report below fits.
- **The shadow changes no verdict.** `conformance::adapter::e1_full`
  (run [47714319931](https://github.com/Ming-Research/Whitefoot/actions/runs/47714319931))
  checks every conformance case's source verdict, the programs of
  `tests/programs`, the probes and `apps/firn` with the shadow on in the
  baseline and chosen configurations and the reference: 3,216 cases, 0
  failures, 146 programs and `apps/firn` accepted. The gate's adapter test
  itself, every case built and run, passes with the shadow on
  (`e1_adapter`, run [47714322431](https://github.com/Ming-Research/Whitefoot/actions/runs/47714322431)).
- **The shadow changes no ordinary answer.** `e1_onoff`
  (run [47714325983](https://github.com/Ming-Research/Whitefoot/actions/runs/47714325983)):
  every 60th case (54) and `apps/firn`, with the shadow off and on, 12,228
  records each way, no answer or route different; a copy with one answer
  changed shows one difference.
- **The analysis refuses a file missing a row** (same run as `e1_full`): it
  exits 2 on a copy with one record row dropped, then reports the real file
  consistent over 26,394 batches (122,488 rows).
- **The probe loop and nearness decide what the rule proves.**
  `e1_probe_switches` (run [47714317088](https://github.com/Ming-Research/Whitefoot/actions/runs/47714317088))
  judges `q-flagchain-k8` three ways: proved with probes repeated until
  nothing changes (35 probes); unproved when saturation makes one pass (5
  probes); unproved when the values that make a join near do not grow with
  what a probe decides (7 probes). Each switch is an instrument check only.
- **The reference sees what the rule leaves out.** On `q-swaps-k2`,
  `q-samecond-k2`, `q-armcorr-k2`, `q-minsel-k2` and `q-minsel-k8` the
  reference proves the goal and the chosen rule does not (below).
- **Corrections before measuring.** Nine question probes passed an operation
  chain where the grammar takes one operation per expression, and two nested
  an `if` as the only statement of an `else`; they were rewritten
  (`bfbad580a`, `ab553cd16`) before any of their verdicts was taken. The
  chosen-only mode of the chain tests still ran the reference on [OP-5]
  questions until `f3c786406`; that changed only those runs' time.
- **An obligation that reads everything decides what the chosen rule
  proves (`join-reach`).** The same test judges `q-chainsym-k8` (`x <= n`,
  eight joins each maybe raising `x` by one, goal `x <= n + 8`) twice. In the
  chosen rule the obligation reads every literal of its state. Under an
  instrument-only switch it keeps only the literals its goal reaches, a join
  bound read but not reached through, as a join's own projection does: that
  is `join-reach`'s third option. Run
  [47772650915](https://github.com/Ming-Research/Whitefoot/actions/runs/47772650915)
  (`8aa3225c5`):
  - reading everything: proved, 1 probe, 111 literals handed to the theory
    step;
  - reading near only: unproved, 5 probes, 221 literals.

  The study predicted the second answer: its shallow-reach candidate with
  no split, `v3-shallow-d`, loses this chain from three joins on
  (the study's `data/model-check.csv` at `d4b01a3c7`; from six with a split). With the
  switch present but
  wired to nothing, the check fails, reporting the near-only judgment proved
  (run [47772654646](https://github.com/Ming-Research/Whitefoot/actions/runs/47772654646),
  `a06750507`).

  Each join records 4 bounds (5 at the first) and offers none of them as a
  state form (`offered=0` at all eight joins), since remedy (c) keeps a
  weakened bound off. So no join records a bound tying the joined `x` to `n`.
  Were there one at the last join, the near-only reading would take it and
  prove the goal. What the joins do record are the steps from each join's
  value to the one before; that is read from the code, as the counters give
  only how many bounds there are. The goal is proved by reading those steps
  together, which only an obligation reading everything does.

### What the instrument does not pose

As in version 1, these kinds are written `not-posed` and counted in class 6:
range formations [REF-4], postconditions [FN-9], bounds and call
requirements at sites the walk does not reach, [TYPE-11] requirements,
reference preservation [REF-2] and the separations [EFF-5, OP-11, SHARE-2].

## Criterion (1): what the chosen rule loses, and why

Run `e1_full` above. Over every workload: 21,094 records today proves
(ordinary entailment, or the baseline for a range clause); the chosen rule
proves 14,036 of them; the other 7,058 fall in these classes, in the order
`DESIGN.md` fixes:

| Class | Records |
| --- | --- |
| 1. out of reach: the reference proves it | 5 |
| 2. lost under the remedy: the baseline proves it | 27 |
| 3. item 1 or 2, an S7 result range not recovered | 175 |
| 4. item 5, an origin step | 8 |
| 4. item 8, a written certificate | 33 |
| 5. walk gap: the walk cannot represent the goal or a premise | 210 |
| 6. not posed (below) | 5,559 |
| ninth kind: callee postconditions and contracts | 598 |
| ninth kind: invariant routes | 59 |
| ninth kind: linear routes over facts the walk lacks | 334 |
| ninth kind: ordinary join routes | 50 |
| **total** | **7,058** |

Class 6 by kind: range formations 4,029, postconditions 1,287, bounds 112,
call requirements 77, reference preservation 30, separations 16, [TYPE-11]
requirements 8.

The classes sum to the population, so the instrument is not rejected.

**Class 1 holds a record, so the claim that the owner's choices lose nothing
on these programs is rejected.** Its five records:

| Record | Joins open at the root / near | Probes |
| --- | --- | --- |
| `fn9-pos-result-conditional-joins.wf:26`, call requirement in `joined` | 3 / 3 | 33 |
| `range5-pos-children-fresh-values`, a range clause of `mark` on a loop back edge | 3 / 3 | 32 at the root, 48 below |
| `tests/programs/wfgrep.wf:1518`, call requirement in `exercise` | 18 / 5 | 21 at the root, 10 below |
| probe `q-minsel-k2`, its goal | 3 / 1 | 11 |
| probe `q-minsel-k8`, its goal | 15 / 2 | 15 |

The reference proves each with every join kept and split; the chosen rule,
probing each near join alone, does not. Outside the probes that is two
conformance cases and one program record; neither program is rejected
today, since ordinary entailment proves the three records.

The other classes compare with version 1 (`RESULTS-v1.md`): the remedy for
items 1 and 2 still loses 27 records the baseline proves (33 in version 1),
and the ninth kind, facts outside [RANGE-2]'s sources, is again the largest
class after the kinds not posed.

### The chosen rule and the reference, both ways

Over the 15,843 records the chosen walk judged ([OP-5] questions aside):

| Chosen | Reference | Records |
| --- | --- | --- |
| proved | proved | 14,163 |
| unproved | proved | 9 |
| unproved | unproved | 1,671 |
| proved | unproved | 0 |

No reference judgment reached its node cap. The 9 are class 1's five and
four probe goals ordinary entailment does not prove (`q-swaps-k2`,
`q-swaps-k4`, `q-samecond-k2`, `q-armcorr-k2`), each predicted unproved.

The chosen rule proves 127 records ordinary entailment does not (the
baseline 131); as in version 1, these include the probes' goals and the
negative cases whose goals ENT-2's identity rules or L0's closure keep from
ordinary entailment.

## Criterion (3): the probes of the questions, and the cost of chains

### The probes

Run `e1_probes` ([47714317088](https://github.com/Ming-Research/Whitefoot/actions/runs/47714317088)),
each probe's goal under the chosen rule:

| Probe | Size | Predicted | Source | Measured | Reference |
| --- | --- | --- | --- | --- | --- |
| `q-swaps` | 1 | proved | `v3-ps-d` | proved | proved |
| `q-swaps` | 2, 4 | unproved | `v3-ps-d` | unproved | proved |
| `q-swaps-inv` | 4 | proved | `v3-ps-d` | proved, each invariant too | proved |
| `q-samecond` | 1 | proved | `v3-ps-d` | proved | proved |
| `q-samecond` | 2 | unproved | `v3-ps-d` | unproved | proved |
| `q-flagscut` | 2 | proved | `v3-ps-d` | proved | proved |
| `q-chainsym` | 8 | proved | `v3-ps-d` | proved | proved |
| `q-flagchain` | 8 | proved | `v3-ps-d` | proved | proved |
| `q-order-xy`, `q-order-yx` | 4 | proved in both orders | `v3-ps-d` | proved in both | proved |
| `q-guarded` | 8 | conditions undecided by the bounds; final bound proved | `v3-ps-q0` | as predicted | as predicted |
| `q-armfact` | 2 | proved | `v3-ps-d` | proved | proved |
| `q-armcorr` | 1 | proved | `v3-ps-d` | proved | proved |
| `q-armcorr` | 2 | unproved | `v3-ps-d` | unproved | proved |
| `q-tie` | 4 | proved | `v3-ps-d` | proved | proved |
| `q-matchshapes` | 16 | proved | `v3-ps-strict`, `v3-ps-d` | proved | proved |
| `q-minsel` | 1 | proved | inferred | proved | proved |
| `q-minsel` | 2, 8 | unproved | inferred | unproved | proved |
| `q-minsel-inv` | 8 | proved | inferred | proved | proved |

Every probe comes out as predicted, so "proves what the study predicts" is
not rejected.

### The chains

Each chain is one function of k joins, judged by the chosen rule alone; the
counts are summed over the function's records (`e1_chain_*` tests). Probes
and the literals handed to the theory step:

| Chain | k | Probes | Literals | Literals, ratio to k/2 | Judging, s |
| --- | --- | --- | --- | --- | --- |
| `chainsym` | 64 | 131 | 40,291 | 3.68 | 0.24 |
| | 128 | 259 | 154,275 | 3.83 | 1.69 |
| | 256 | 515 | 603,427 | 3.91 | 13.38 |
| | 512 | 1,027 | 2,386,467 | 3.95 | 112.36 |
| `flagchain` | 64 | 259 | 198,135 | 3.93 | 0.23 |
| | 128 | 515 | 785,367 | 3.96 | 0.94 |
| | 256 | 1,027 | 3,127,191 | 3.98 | 5.52 |
| | 512 | 2,051 | 12,480,279 | 3.99 | 36.45 |
| `guarded` | 32 | 1,121 | 228,891 | 6.95 | 1.80 |
| | 64 | 4,289 | 1,699,883 | 7.43 | 24.60 |
| | 128 | 16,769 | 13,086,795 | **7.70** | 366.24 |

Runs: `chainsym` [47707472291](https://github.com/Ming-Research/Whitefoot/actions/runs/47707472291)
(`6c24bdb0e`); `flagchain` to 256 [47707479396](https://github.com/Ming-Research/Whitefoot/actions/runs/47707479396)
(`6c24bdb0e`) and 512 [47709927352](https://github.com/Ming-Research/Whitefoot/actions/runs/47709927352)
(`f99b8105c`); `guarded` to 64 [47714314673](https://github.com/Ming-Research/Whitefoot/actions/runs/47714314673)
(the measured commit) and 128 [47712089421](https://github.com/Ming-Research/Whitefoot/actions/runs/47712089421)
(`73a3bc582`). The commits between them add tests, switches that are off
by default and a split of the saturation loop into functions; `guarded` gave the same counts at k = 8 to 64 on
`6c24bdb0e` and on the measured commit. `guarded` at 256 and 512, which
`DESIGN.md` names, was not run: at 128 it already takes 366 s of judging and
its counts grow about 7.7 times per doubling, so 256 needs more than the
fast workflow's 15 minutes.

**On `guarded`, the literals handed to the theory step grow 7.70 times from
k = 64 to 128, above the line of 5, so "no worse than quadratic" is rejected
for the rule as ported.** Its probes grow about four times per doubling:
every record probes every earlier join of the chain, and each probe hands
the theory step all of the node's literals, which grow with the chain.

The cause is the order in which saturation tries the choices: oldest first.
The run that changed only that order, newest first (exploratory switch,
`30356fce1`, runs [47713458179](https://github.com/Ming-Research/Whitefoot/actions/runs/47713458179)
and [47713453553](https://github.com/Ming-Research/Whitefoot/actions/runs/47713453553)),
gives every record the same answer and:

| Chain, newest first | k | Probes | Literals | Ratio | Judging, s |
| --- | --- | --- | --- | --- | --- |
| `guarded` | 64 | 257 | 95,275 | 3.87 | 1.05 |
| | 128 | 513 | 374,859 | 3.93 | 7.76 |
| | 256 | 1,025 | 1,486,987 | 3.97 | 61.87 |
| `flagchain` | 64 | 129 | 67,597 | 3.88 | 0.08 |
| | 128 | 257 | 266,253 | 3.94 | 0.39 |
| | 256 | 513 | 1,056,781 | 3.97 | 2.27 |

Newest first, each `guarded` record needs about two probes: its refuting
probe is the join nearest it, which the oldest-first loop reaches last. Firing the rules before probing (another
exploratory switch, `34f27463c`, run [47712906728](https://github.com/Ming-Research/Whitefoot/actions/runs/47712906728))
changed no count. The owner's rule fixes no order; an implementation that
probes newest first stays within the line on every chain measured.

**Time grows faster than the counts.** On `chainsym`, judging time grows 7.0
to 8.4 times per doubling while the literals grow about 3.9 times; by the
criterion this is the theory step's own cost, which solves each probe from
scratch, not a rejection of the rule. `chainsym` at k = 512 takes 112 s of
judging; the study's model took 2.8 s for 1,024 joins with a goal after each
(`join-reach`'s second option).

## Criterion (5): version 1's probes

Same run as `e1_full`:

| Probe | Ordinary | Baseline | Chosen |
| --- | --- | --- | --- |
| `gcd-x-not-two` (`x != 2` gives `2 * x != 4`) | unproved | proved | proved |
| item 1, bit-or operand intervals | proved | unproved | proved |
| item 2, interval product | proved | unproved | proved |
| item 3, power of two shift | proved | unproved | unproved |
| item 4, quotient product | proved | unproved | unproved |
| item 5, same written expression | proved | unproved | unproved |
| item 6, float constant decoding | proved | walk gap | walk gap |
| item 7, join chain | proved | proved | proved |
| item 8, multiplied certificate | proved | unproved | unproved |

As in version 1: the theory step needs no extra rule for greatest common
divisors; the remedy recovers items 1 and 2; the conclusion's claim for item
7 is rejected, since its probe is proved at baseline.

## [OP-5] questions with the bounds alone

Each `if` and `value_if` condition, asked both ways. "Today" is ordinary
entailment's answer, under which a decided condition is rejected; "bounds"
is the chosen rule's question with the bounds alone (`forced-cases`,
`redundancy-basis`); the reference judges the full problem:

| Today | Bounds | Reference | Conditions |
| --- | --- | --- | --- |
| decided | decided | decided | 10 |
| decided | undecided | decided | 3 |
| decided | undecided | undecided | 4 |
| undecided | decided | decided | 29 |
| undecided | undecided | decided | 140 |
| undecided | undecided | undecided | 11,383 |

Under the bounds alone, 29 conditions today accepts would be rejected as
decided, and 7 today rejects would not be; under the full derivation 169
would be rejected. The bounds decide no condition the reference does not.

## Work of the chosen rule (data; no ceiling selects a verdict)

Over the 15,843 records the chosen walk judged:

| Count per record | p50 | p99 | p99.9 | max |
| --- | --- | --- | --- | --- |
| atoms | 6 | 71 | 174 | 776 |
| instances of one fact | 1 | 17 | 53 | 72 |
| probes at the root | 1 | 14 | 37 | 262 |
| probes below the root | 0 | 0 | 18 | 1,362 |
| choices decided by probes | 0 | 5 | 13 | 258 |
| theory-step calls | 3 | 27 | 137 | 10,321 |
| literals handed to the theory step | 45 | 2,448 | 14,072 | 1,007,835 |
| joins undecided after the root's saturation | 0 | 2 | 8 | 18 |
| of them near | 0 | 1 | 3 | 8 |
| N1, open items at the root (version 1's count) | 0 | 3 | 11 | 55 |
| N3, those connected to the goal | 0 | 2 | 10 | 55 |
| judging time, ms (shared runner) | 0.048 | 3.4 | 20.3 | 881 |
| forming time, ms (shared runner) | 0.008 | 0.18 | 0.81 | 21.1 |
| the reference's judging time, ms (shared runner, not the rule's) | 0.021 | 2.8 | 21.0 | 3,003 |

- The defining literals a record reads are not counted on their own. The
  derivation opens each value its problem reaches once, adding that value's
  definition (`expand` on `e1-v2`), and the `atoms` row counts the values
  the problem holds once every reached definition is opened, values with no
  definition included; it bounds how far back a record reads. The literals handed to the theory step count what those
  definitions and the state's literals amount to per call. Same run as
  `e1_full`; times are wall time on the fast workflow's runner, which other
  jobs share, so they rank records rather than benchmark them.

- 14,163 records are proved: 13,649 by the root's saturation alone, 514 with
  a split, all of the kinds the rule still splits. By kind, a record that
  splits on more than one kind counted under each: a disequality (503), a
  choice of [RANGE-3]'s own (32), a read pair (4), an exclusion (2).
- Splits in all: 1,398 disequalities, 177 choices, 176 read pairs, 11
  exclusions. No join was split.
- 14,184 joins: arms p50 2, max 43; candidate forms p50 4, max 68;
  projections max 270; a projection holds at most 77 literals and 14 atoms,
  none over 4,096 atoms; time p50 46 µs, max 3.7 ms.

## Time on the shared runner

These come from the fast workflow's runner, which other jobs share; they
rank, they are not a benchmark. Over `e1_full`: the chosen rule's judgments
8.09 s and their forming 0.35 s, its joins 1.48 s; the baseline's judgments
53.64 s; the reference, uncounted in the chosen time, 135.31 s. The slowest
records are the three cascade range clauses on a loop back edge (0.82 to
0.88 s each, 1,362 probes below the root, 143 splits) and one range clause
with 776 atoms (0.81 s).

## Verdicts per program

Read from each label's records in the chosen configuration, against the
declared verdict (accepted for a program and for Firn):

| Verdict | accepted cases (1,331) | programs (145) | `apps/firn` | rejected cases (696) |
| --- | --- | --- | --- | --- |
| today's, read from the records alone | 1,295 accepted | 143 accepted | accepted | 589 rejected |
| handoff | 1,331 accepted | 145 accepted | accepted | 550 rejected |
| the chosen rule alone | 1,064 accepted | 82 accepted | rejected | 556 rejected |

The rule alone rejects `apps/firn` and 63 of the 145 programs with records,
as version 1's derivation did: it sees only [RANGE-2]'s fact sources, and
the ninth kind above is what it lacks.

## Criterion (4): build time

Run [47772659785](https://github.com/Ming-Research/Whitefoot/actions/runs/47772659785)
of the test `e1_time` on `8aa3225c5`, on the runner `14900k-5`.
- **Builds:** each build pinned to processor 2 (`taskset -c 2`), cold, one
  warmup and five measured rounds, the three builds in rotating order.
- **Firn:** `apps/firn` with the experiment compiler in its timing mode (the
  chosen rule alone, no counters, no reference), and with today's path.
- **Redis:** Redis 7.0.15 at its default `-O2` with `make distclean && make
  -j1`, dependencies included.

`DESIGN.md` has the build hold the 14900K. The owner chose instead to run it
as an ordinary test on a machine other jobs share, recording the load
(answer to `hold-14900k`). So these numbers show where the ratio lies, not a
precise benchmark. The load average before and after each measured build
ranged from 2.6 to 7.6 (the warmup, from 6.6 to 11.8) on 32 logical
processors.

| Build, one core | Median (range) of 5 rounds |
| --- | --- |
| Redis 7.0.15, `make -j1`, `-O2` | 53.14 s (52.15 to 56.67) |
| `apps/firn`, chosen rule | 15.13 s (14.93 to 15.68) |
| of which ordinary entailment | 4.74 s (4.70 to 4.85) |
| of which the chosen rule's walk and judgments | 1.14 s (1.14 to 1.15) |
| `apps/firn`, today's path, no shadow walk (reference) | 14.14 s (13.84 to 14.24) |

- In the chosen-rule build the front end takes a median 9.1 s and LLVM and
  the link 6.0 s; on today's path the front end takes 8.0 s.
- Lines, by `DESIGN.md`'s rule:
  - Firn 37,461: 17,795 in the 28 files of `apps/firn`, 2,466 in the 14
    files of the ten `std` modules its graph compiles, and 17,200 in the
    runtime C units;
  - Redis 199,415: 164,574 in 173 `.c` files and 34,841 in 247 `.h` files.

The verdict quantity, `(Firn wall time - Firn ordinary-entailment time) /
Firn KLOC` divided by `Redis wall time / Redis KLOC`:

| Quantity | Value |
| --- | --- |
| verdict ratio per KLOC, chosen rule (10.40 s over 37.46 KLOC, against 53.14 s over 199.41 KLOC) | **1.04** |
| whole build per KLOC, chosen rule (reference) | 1.52 |
| whole build per KLOC, today's path (reference) | 1.42 |
| raw ratio without the per-KLOC division (reference) | 0.20 |
| per KLOC of Whitefoot source alone, 20.26 KLOC (reference) | 1.93 |

**The ratio is 1.04, below 10, so "within ten times" is not rejected.** The
derivation measured sees only [RANGE-2]'s fact sources, so alone it does not
prove `apps/firn` (section "Verdicts per program"); this is the time of that
derivation, not of one that accepts Firn. The run shows the ratio far within
ten times; it does not give a precise ratio, because other jobs shared the
machine.

Not run:
- the multi-core pair, which `DESIGN.md` lists as reference only;
- main's compiler, whose part here is taken by today's path of the same
  build, the shadow walk off.

**Profile** of one chosen-rule Firn build (`perf record` at 499 Hz on
processor 2, same run), self time as a share of all samples:

| Category | Share |
| --- | --- |
| clang, compiling the runtime C units and linking | 34.84% |
| algorithm: ordinary entailment | 17.80% |
| compiler: other phases (syntax, resolution, lowering, emission) | 13.71% |
| overhead: containers and clones outside the two judgments | 6.98% |
| overhead: allocation | 6.51% |
| overhead: hashing | 3.51% |
| overhead: containers and clones in ordinary entailment | 2.81% |
| overhead: copying | 1.83% |
| overhead: containers and clones in the derivation | 1.39% |
| algorithm: derivation (range judgment) | 1.18% |
| other (in `whitefootc`, the kernel, libc, `ld`) | 3.20% |

- **Overhead does not dominate the build.** Algorithmic work plus the other
  compiler phases and clang make up about two thirds of it.
- **Within the derivation, overhead is about as large as the algorithm.**
  Containers and clones take 1.39%, the derivation's own work 1.18%; the
  allocation, hashing and copying it causes are not split by phase.
- **Estimate:** removing the derivation's container overhead would save
  about 0.2 s of the 15.1 s build, and would move the verdict ratio by about
  0.02.

The ordinary entailment that the verdict quantity subtracts is the
profile's largest compiler category. Its largest single function is the
derivation ledger's edge insertion, at 4.68% of all samples.

## Limitations

- The rule runs on today's range walk, not on the redesign's value form;
  #470 implements it there.
- It sees only [RANGE-2]'s fact sources, so alone it does not prove
  `apps/firn`; classes 6 and the ninth kind say nothing about the owner's
  join choices.
- Arm conditions count as stated facts for nearness, and probes run below
  splits of the second kind, both more than the study's model did.
- The conformance cases and this repository's programs were written to
  exercise the compiler; `apps/firn` is the one real program. Halo and the
  downstream repositories are measured in a later item (`downstream-numbers`).
- The build times ran on a shared machine, by the owner's choice; they bound
  the ratio, not measure it precisely.
- `join-reach`'s second and third options are told apart on one probe; the
  corpus run judges the chosen option only.

## For #470

- Probe the newest choice first: the oldest-first order made `guarded` cubic
  in the theory step's input with no change of any answer.
- The theory step solves each probe from scratch, and its time grows faster
  than its input; it is what makes long chains slow.
- An obligation must read every literal of its state: with remedy (c) no
  join carries a bound from `x` to its value before the chain, so
  `x <= n + k` is proved only by reading every join's step together.
- On `apps/firn` the chosen rule's walk and judgments take 1.14 s of a 15.1 s
  one-core build; the build's verdict ratio against Redis is 1.04 per KLOC.
- Three non-probe records need two joins told apart together or a join that
  is not near (class 1).
- The ninth kind, 1,041 records, is the facts the derivation does not see:
  callee postconditions and contracts (598), linear routes over facts the
  walk lacks (334), invariant routes (59), ordinary join routes (50).
