# Shared corpus cost in Linux unit part 1

## Historical Gate jobs

All six jobs ran the eleven shared readers in one process and passed. Build,
tests and group are the stage-end seconds with `exit 0` in the linked logs.
Whole-job seconds exclude queue time and come from the recorded job timestamps
in [unit-and-receipt-job-rounds-2026-12.tsv](unit-and-receipt-job-rounds-2026-12.tsv)
and the [December 16 engine sample](unit-and-receipt-job-costs.md#limits-from-other-gate-runs).

| Gate run and job | CPU | Whole job | Build | Tests | Group |
|---|---|---:|---:|---:|---:|
| [49791703972](https://github.com/Ming-Research/Whitefoot/actions/runs/49791703972/job/153400942087) | EPYC 7763 | 317 | 190.32 | 102.46 | 293.13 |
| [49835675469](https://github.com/Ming-Research/Whitefoot/actions/runs/49835675469/job/153555719198) | EPYC 7763 | 290 | 178.73 | 92.43 | 271.33 |
| [50474187160](https://github.com/Ming-Research/Whitefoot/actions/runs/50474187160/job/155741920215) | EPYC 9V74 | 331 | 192.52 | 111.52 | 304.26 |
| [50471946370](https://github.com/Ming-Research/Whitefoot/actions/runs/50471946370/job/155734918705) | EPYC 9V74 | 281 | 171.43 | 85.06 | 256.67 |
| [50474835556](https://github.com/Ming-Research/Whitefoot/actions/runs/50474835556/job/155743893372) | EPYC 9V74 | 234 | 136.07 | 78.00 | 214.42 |
| [50475441911](https://github.com/Ming-Research/Whitefoot/actions/runs/50475441911/job/155745791198) | EPYC 9V74 | 229 | 138.12 | 66.59 | 204.86 |

The 293 s cited for run 49791703972 is the `check/unit-shard` stage. The
whole job took 317 s. On the 331 s job the four earliest readers finished
after 87.629–87.661 s each. Their libtest times include sharing the same
initialization, so their durations cannot be added or treated as time spent
checking four separate readers. The relation reader took 23.421 s and the
type-property reader 5.913 s. On the 229 s job at the same checked revision,
the earliest four finished after 59.676–59.703 s, the relation reader took
5.054 s and the type-property reader 6.563 s.

## Attribution question

Which work on the unit part's critical path can be removed while running the
same eleven checks over the same corpus? Run the existing hosted `check-group`
recipe for unit part 1 with phase timestamps. Record the cold build, one corpus
initialization, and each reader's time acquiring the corpus and time outside
that acquisition. Also distinguish checking and recording each case from
judging its recorded forms again. Sums across workers describe concurrent
work, and whole-job elapsed comes from CI job timestamps.

Compare an optimization against the same source corpus, check selection,
assertions and cold gate settings. A change that saves time by discarding
evidence, produces different checked records or reader outcomes, duplicates
the initialization, or only moves work to other jobs is insufficient. Use
first-attempt job times on the slow CPU models to judge the 300 s target and
the sum of job execution times for the same whole-round scope to judge runner
occupancy. Record unmatched hosts and the variation between repetitions.

## What is inside the check and record time?

The [first phase reading](shared-unit-corpus-2026-12.tsv) on
[Xeon 6975P-C](https://github.com/Ming-Research/Whitefoot/actions/runs/50555137121/job/155992749378)
puts 210.50 worker seconds inside the check and recording for 3,292
cases. The interval includes starting and finishing the recordings.
It ends before judging redundancy and releasing the kept forms.
The temporary workflow at `d6f966c3b` did not set Gate's
`CARGO_INCREMENTAL=0`. Its fresh target gives a phase reading but
cannot serve as the control for a Gate build change.

Run the same Linux part 1 check once on a fresh target with Gate's
incremental setting and the Makefile's local ThinLTO setting. Use the
eleven readers and the full ordered walk. Split the workers' time in
`case_records` by the innermost timed scope on each case thread. Show
the outer check, its syntax, resolution and semantic work, the recording
hooks inside it, each finish, the repeated redundancy judgment and
destruction separately. Count cases that can start nested workers and
report them separately because the calling thread can include a wait
while a child performs unmeasured work. Keep the reader measurements
separate from the case times. These timers add work. Use their shares
to choose a comparison, never as evidence of a saving.

In particular, does copying the inventory for each recorded function
cost enough to justify sharing one immutable copy within that inventory?
`state/recording.rs` keeps the callee, type, constant and contract tables
per form. Its two calls to `sources::judged` also build names that the
recording has already built. The permission recording keeps another
copy of each body and runs two judgments with independent summaries.
Compare these costs with forming relations under other sites, collecting
properties, building new states, actually judging them and checking the
source. Only immutable inputs at the same scope could be shared. Keep
the questions, both runs of every repeat check, comparisons, errors and
all per-case observations. Do not pursue a copy change on its own if
even removing the measured copies and their destruction would leave
most of the gap.

For a build alternative take account of the previous cold
[64-unit trial](unit-and-receipt-job-costs.md#unit-repeats-on-december-16)
and [level 1 trial](unit-and-receipt-job-costs.md#combined-unit-work-on-december-16).
Both lost on build plus tests in at least one order in part 2. They
do not establish a saving for part 1. Compare any new build choice
on the unchanged part 1 sources with a fresh target for each arm.
Require the same unfiltered test list, exact selections and successful
results, debug assertions and overflow checks, and a reduction in
build plus test time in both orders before a whole-job comparison.
