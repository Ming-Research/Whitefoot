# Time left for the slowest formal Lean part (#2334)

## Question and comparison

Can the eight machines finish sooner by placing targets that need many of
the same modules together? A part builds the union of the dependencies of
its targets, including the targets themselves. The current assignment
balances the weight of those unions. A move of one target can leave most
of its dependencies on the old machine. Compare moving related targets
together and charging for the longest chain with the existing assignment.
Use only earlier timings or the current fallback for decisions. Keep the
same machines, build origin, imported modules, library boundary and final
check. There is no work transfer between machines.

Use the six dispatches beginning at 11:24 UTC on December 29, including
[the stopped part](https://github.com/Ming-Research/Whitefoot/actions/runs/52510245578),
and earlier small, medium and large splits. Verify checkout and restore
from the jobs. Compare overlapping modules within a run to estimate host
differences. Report new and missing observations, the error replaying the
old split, the single largest target closure and the effect of putting
the slower machines on different parts. A stopped build gives only a
lower bound. A job taking longer than its build includes setup and
reporting. Measure them separately where the logs allow it.

Compare maximum build seconds, elapsed time including the final job and
queueing, and summed occupied job seconds excluding queueing. Report
variation across runs and machine placements. Reject a redistribution
that loses coverage, relies on knowing the assigned host in advance, or
does not reduce the typical maximum on large replays without increasing
typical elapsed or occupied seconds. Compare with the unmodified split
under the same timing inputs to separate assignment from forecast error.
A replay is a forecast. Require a paired large build on the same sources
and starting state before adopting a change. Reject it if the slowest
build does not improve or the full check or occupied time gets worse
beyond the repeat variation. Keep the timeout decision independent of
forecast savings.

## What stopped on December 29, 2026

[Inspection 52522561948](https://github.com/Ming-Research/Whitefoot/actions/runs/52522561948)
at `6e73767028` read [job 162454136473](https://github.com/Ming-Research/Whitefoot/actions/runs/52510245578/job/162454136473).
Part 7 started at 11:24:52 UTC. Its build step began at 11:25:45, the
command at 11:25:48.935 with a limit of 2,947 s. The last Built line was
5311/5427 at 12:14:54.207. The log says deadline exceeded at 12:14:55.948
and exit 124 at 12:14:58.011 (2,949.08 s, including shutdown). The step
exited 1. The earlier report of 2,946 s is approximate. This was a stop
by run-check.pl. No Lean rejection was reported. The job ended at 12:15:37.
The last job built for 180.22 s and passed, and the workflow failed.

The first run and [retry 52520142959](https://github.com/Ming-Research/Whitefoot/actions/runs/52520142959)
both logged manifest `aafb15383354…` for works 1976, 2174, 2060, 2254,
1927 and 2176, checkout `2a7ec5b1c6` on `d4f0de2b14`. These are engine
readings 43413 and 43414, W2176 run 185, attempts 0 and 1. The retry
restored the checked proof tree `dc8f49b173`, forecast zero, built on one
machine for 9.10 s and passed. Use separate runs for the failed check and
the passing verdict. The other five 525102… rows below are checks of
successive prefixes, each with its own manifest. The workflow ref alone
identifies neither the checkout nor the attempt.

## Observations and calibration

[Replay 52524262348](https://github.com/Ming-Research/Whitefoot/actions/runs/52524262348)
at `43451a13c7` reads GitHub's jobs and zipped logs for each run. The
first table gives the checkout, proof tree of the actual restore and of
the scheduling timings, non-final modules and how many lack a training
time, maximum seconds before and after the build step across parts,
observed range of build seconds, elapsed and occupied job seconds, and
the maximum predicted for the **logged targets on their actual hosts**.
All eight parts and the last job restored the selected build in each row.
An asterisk marks a censored maximum. The 525102… rows overlap in time.

| Run | Commit | Build / timings | Modules / missing | Before / after | Built (s) | Elapsed / occupied | Replay (s) |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| 52445701024 | `2e7316736e` | `051f5e14de` / `051f5e14de` | 421 / 34 | 101 / 8 | 187–360 | 852 / 3044 | 292 |
| 52447631541 | `9cacc160d2` | `5384313465` / `5384313465` | 1939 / 1420 | 78 / 20 | 1228–1999 | 2554 / 13925 | 1886 |
| 52461696411 | `57476228db` | `8a7143c9a8` / `d79db738cc` | 1998 / 60 | 83 / 21 | 1176–2022 | 2611 / 12499 | 1880 |
| 52474078415 | `30cb33c65f` | `b4c280aa68` / `b4c280aa68` | 1052 / 9 | 76 / 13 | 605–1051 | 1470 / 6934 | 935 |
| 52479107633 | `344a7bdaca` | `200e6de0a5` / `200e6de0a5` | 2046 / 95 | 73 / 19 | 1227–1999 | 2516 / 13966 | 1856 |
| 52500520654 | `d4f0de2b14` | `200e6de0a5` / `14bf9b37f2` | 2021 / 188 | 82 / 196 | 1140–1921 | 2432 / 13078 | 1830 |
| 52510245643 | `ddfb147365` | `1df6db0132` / `1df6db0132` | 2034 / 10 | 80 / 33 | 1207–1786 | 2362 / 12485 | 1635 |
| 52510252169 | `85cae3f312` | `1df6db0132` / `1df6db0132` | 2050 / 25 | 75 / 20 | 1191–1955 | 2494 / 13381 | 1847 |
| 52510259892 | `54e7b54d1f` | `1df6db0132` / `1df6db0132` | 2562 / 336 | 73 / 25 | 1546–2570 | 3268 / 17370 | 2481 |
| 52510266877 | `2310b5f6a9` | `1df6db0132` / `1df6db0132` | 2567 / 341 | 73 / 25 | 1501–2841 | 3723 / 17553 | 2727 |
| 52510273660 | `3a6906ed75` | `1df6db0132` / `1df6db0132` | 2600 / 374 | 81 / 24 | 1674–2749 | 3479 / 17005 | 2502 |
| 52510245578 | `2a7ec5b1c6` | `1df6db0132` / `1df6db0132` | 2611 / 385 | 70 / 39 | 1742–2949* | 3655 / 20596 | 2771 |

For 52510245578 all forecasts rounded to 1,769 s. In part order the hosts
were EPYC 9V74, 7763, Xeon 6975P-C, 6975P-C, 7763, 6975P-C, 7763 and 7763.
The 1,229 module names common to all eight took 6,178, 6,801, 4,380,
4,321, 6,886, 4,250, 6,562 and 7,099 summed seconds in the plain Built
lines. Thus 7 versus 5 is 1.67 times on identical modules and at least
1.69 times on the stage. Including native products, those common names
account for 66.4% of all reported product seconds. This measures repeated
work under the old assignment. A different assignment changes the set.

Divide each stage by its common-product factor (its common time over the
eight-machine mean). The range contracts to 2,362–2,501 s including the
stop. Host differences explain much of the spread under this model.
The original weights also underpredict the level on this mix of hosts.
Part 7 has a symmetric difference of 40 names between predicted closure
and Built products. Of the union, 24 had no observation anywhere and were
priced from previous estimates. The other seven closures match, as do
all eight in each complete row. A shared cache miss does not explain
the spread. Host contention, Lake scheduling, changes to individual
proofs, mixed ages and speeds of the previous timings and work outside
Built lines cannot be isolated here. The normalized longest chain was
1,139 s against a largest equal-speed part estimate of 2,280 s from
the observed products. The chain alone cannot explain the spread.

## Replaying a different allocation

The temporary workflow at `43451a13c7` contains the exact replay
(`.github/workflows/tmp-formal-load.yml`, step Replay logs on the
corresponding import graphs). The run log retains the intermediate
values. Reproduction from scratch requires read access while the
original logs are retained.

1. Use the scope checkout and selected tree, compare the proof trees
   and follow importers with proof-sources.pl. Remove the library roots
   and modules outside their imports. Check that the logged targets are
   exactly the leaves and that their dependency union covers the graph.
2. For scoring, sum Lake Built seconds by module including suffixed
   products. Divide by the common-product factor and take the median
   across machines that built the module. Score a part at the larger
   of a quarter of its sum and the longest weighted import chain,
   multiplied by its assigned host factor. This approximation misses
   startup, idle cores and some product work. The calibration column
   shows its optimism even with the actual targets. Do not subtract a
   simulated time from a measured time to claim a saving.
3. For placement, train on 52438140611 (`4a5292f94a`), replacing
   observed names with later observations after each row **before** the
   six concurrent dispatches. Freeze training after 52500520654 for
   all six. Round to milliseconds, use the median for unseen modules
   and a minimum of one second as in weights. The original timing key
   `1df6db0132…` missed in [52522935547](https://github.com/Ming-Research/Whitefoot/actions/runs/52522935547)
   at `4d5b007434`. These substitute weights differ from the historical
   setup-to-trace intervals. No reconstructed old plan matched all
   original parts. Run the actual divide routine with these same inputs
   as the control. Neither arm sees its scoring data in advance.
4. Try ten ascending caps L + floor(k(H − L)/10), k = 0 through 9.
   L is the heaviest single target with dependencies, H the old heaviest
   part, in weighted milliseconds. In the existing descending order
   choose the feasible part with least added work, then least load, then
   lowest index. Charge a dependency once per part. Take the first
   complete eight-part assignment reducing the peak without increasing
   total work. Keep the control if none qualifies or more than half
   the graph lacks history. The largest chain over all parts is
   invariant because some leaf reaches its end. It can limit the gain.
5. Permute the eight assigned parts over the recorded machines 200
   times per row with Python Random(2334).sample, the same draws for
   both arms. Replace each measured build in its job by the model
   score, hold other costs and the delays between jobs fixed, and
   shift the join by the change in last part finish. Elapsed spans
   first job creation to last completion. Occupied sums job durations
   without queues. This holds final work fixed even on the stopped run.
   Planning, transfer and final rebuild changes need a live comparison.

Triples give maximum build, elapsed and occupied seconds. The ranges
are the 20th and 180th sorted readings of each metric. Copies count
module placements including repetitions. The last column gives the
median maximum when equal additions prefer the fuller part.

| Run | Copies old / new | Old medians | New medians | Old ranges | New ranges | Fuller (s) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 52445701024 | 1403 / 1403 | 277,786,2678 | 277,786,2678 | 250,294,764,811,2665,2690 | 250,294,764,811,2665,2690 | 277 |
| 52447631541 | 9104 / 9104 | 2104,2659,13377 | 2104,2659,13377 | 1850,2172,2405,2727,13281,13484 | 1850,2172,2405,2727,13281,13484 | 2104 |
| 52461696411 | 9196 / 8034 | 1907,2496,11898 | 1790,2379,11050 | 1886,1923,2474,2511,11892,11903 | 1781,1811,2369,2400,10990,11059 | 1738 |
| 52474078415 | 4402 / 3625 | 910,1328,6194 | 786,1205,5369 | 900,925,1319,1343,6189,6199 | 762,809,1181,1228,5292,5386 | 787 |
| 52479107633 | 9401 / 8035 | 1854,2355,13064 | 1660,2169,11724 | 1819,1871,2336,2371,13045,13084 | 1618,1686,2126,2185,11690,11760 | 1689 |
| 52500520654 | 8892 / 7352 | 1848,2359,12348 | 1686,2197,10906 | 1805,1871,2316,2382,12330,12366 | 1614,1728,2128,2239,10604,10949 | 1686 |
| 52510245643 | 9068 / 7568 | 1699,2275,11620 | 1508,2083,10275 | 1689,1726,2265,2301,11617,11626 | 1494,1518,2069,2094,10263,10299 | 1541 |
| 52510252169 | 9042 / 7567 | 1780,2326,12263 | 1612,2156,11000 | 1759,1806,2298,2352,12251,12276 | 1603,1619,2148,2164,10901,11035 | 1678 |
| 52510259892 | 12314 / 10125 | 2549,3242,16732 | 2253,2951,14654 | 2506,2736,3204,3434,16697,16786 | 2105,2284,2794,2982,14586,14688 | 2252 |
| 52510266877 | 12417 / 9891 | 2655,3537,16886 | 2309,3191,14304 | 2625,2691,3508,3573,16871,16899 | 2175,2357,3102,3239,14036,14412 | 2333 |
| 52510273660 | 12640 / 9925 | 2546,3277,15698 | 2302,3032,13093 | 2503,2615,3234,3345,15677,15718 | 2075,2314,2846,3044,12499,13174 | 2345 |
| 52510245578 | 12712 / 10805 | 2654,3360,18672 | 2336,3042,16420 | 2619,2726,3325,3432,18642,18700 | 2267,2367,2946,3073,16386,16454 | 2348 |

The six 525102… median maxima sum to 13,883 s under the control,
12,497 s preferring the fuller part and 12,320 s preferring the lighter
one. These sums compare choices across cases. They are not a lot's
elapsed time. A prefix may finish before the engine needs it. On
52510245578 the latter rule cuts the modeled median maximum by 318 s
(12%) and the median elapsed and occupied seconds also fall. The
1,514 s heaviest target under the training weights bounds how far the
1,846 s control maximum can fall on identical machines. No placement
can distribute the inside of that target with this build protocol.

These are exploratory refinements on the same sample. Bisection in
52522935547 missed improvements on 52510266877 and 52510273660.
A cap that fits in fewer parts can be too loose, so failure to get
eight gives no direction to bisect. [52523561130](https://github.com/Ming-Research/Whitefoot/actions/runs/52523561130)
at `15d3746c41` reserved the last targets for empty parts. On
52510273660 it left one with only about 2 s of work per core. On
52447631541, missing 1,420 of 1,939 times, the median maximum rose
from 2,104 to 2,127 s and its 90th percentile from 2,172 to 2,393 s.
Hence the conservative majority rule and the requirement that all
eight fill naturally. The sample does not locate an optimal cutoff.
There is no measured speedup of a new implementation yet.

## A finite deadline independent of the redistribution

The engine's timed, timed_jobs and timed_steps give a second sample.
Use proof.yml readings from 34000 on, earliest reading per run_id,
jobs created from 2026-12-28 10:00 to 2026-12-29 12:30 UTC (end
exclusive), joining jobs by work and at and stages by reading and job
name. Keep runs with eight proof-build-part records. In 60 runs the
maximum job duration minus its build was 389.305 s. This includes
both preparation and cleanup. Across the rows in the first table,
the pre-step maximum was 101 s and the post-step maximum 196 s.
In the same window, deduplicating by run_id and job name and taking
the 33 runs with eight positive part durations and all four serial
durations, the largest gap was 73 s. Compute it as last completion
minus first creation minus the scope, longest part, final job and
results durations. This includes scheduling gaps within a workflow,
excluding time before the first job was created.

At `5410f0b61e` the largest proof-build-part cell is 245. With the
highest observed forecast in the replay, 1,768.793 s, the budget is
ceil(245 × (1,768.793 + 30) / 100) = 4,408 s. The command can use
max(1,800, budget + 300) = 4,708 s before the job cap. Part 7 itself
had 1,768.619 s and a nominal 4,707 s stop. The old cap of 3,000 s
less elapsed preparation cut it to 2,947 s.

Proposal for formal parts only, keeping the budget rule and the last
job intact. Allow 90 minutes from the first step to the build cutoff.
At 4,708 s plus even 390 s charged entirely to setup, this leaves
302 s. The first step sets a deadline of 95 minutes because
proof-check.sh reserves five before it for a build. The 100-minute
job leaves ten minutes from cutoff for shutdown and uploads, less
runner startup before that first step. The existing choice, one
parallel wave, final check and results then allow 10 + 100 + 90 + 5
= 205 minutes. Allow 215 for the full workflow including queues.
This is 45 minutes more waiting in the worst case for any full
workflow, with no added delay on success. Queueing and model growth
can still exhaust finite limits. The fast check keeps its own 170.

## The overlapping lot

[Replay 52529943954](https://github.com/Ming-Research/Whitefoot/actions/runs/52529943954)
at `944b9ed9d7` (temporary workflow `tmp-formal-load.yml`, functions
intervals and batch) uses the previous graphs, training and scores.
Times below start at the first creation of a formal job, 11:24:27 UTC.
The first five runs check prefixes. Only the last checkout needs to
pass when the lot succeeds (earlier_commits in wf-agents.toml).

| Run | Start offset (s) | Last part finished (s) | Workflow finished (s) |
| --- | ---: | ---: | ---: |
| 52510245643 | 0 | 1876 | 2362 |
| 52510252169 | 3 | 2061 | 2497 |
| 52510259892 | 5 | 2677 | 3273 |
| 52510266877 | 10 | 3135 | 3733 |
| 52510273660 | 11 | 2964 | 3490 |
| 52510245578 | 0 | 3070 | 3655 |

Observed job records for W2176, run 185 round 1, show the first
failure at 3,655 s. Retry 52520142959 began 10 s later and took
193 s elapsed and 236 occupied. All prefixes had finished by the
successful verdict at 3,858 s. Lean occupied 98,390 job seconds in
the six runs and 98,626 including the retry. Other full workflows
finished by 620 s. Including the initial fast check, which began 12 s
before the formal jobs, adds 5,798 occupied seconds to both arms
(engine readings 43292, 43410–43412 and 43415–43416). The observed
span including that check is 3,870 s and total occupation 104,424 s.
These are job timestamps, excluding any later engine processing.

For each of 200 draws use one Random(2334) stream, drawing a fresh
permutation of eight indices for each run in table order, shared
between the two allocations. Change only part finish times by the
difference between simulated and logged build durations. Shift the
final and results jobs by the change in the last part finish in that
run. Keep queueing, all other phases and the other workflows fixed.
In particular, retain the observed final job even for the stopped
part, so no saving is attributed to avoiding its remaining work.

Compare two conditional outcomes with the same outcome in both arms.
In the first the final checkout passes directly. In the second charge
the historical retry gap, elapsed and occupation to both. Neither
predicts whether a new build will fail or what cache will survive.
The lot ends at the later of the final checkout's pass and the other
required workflows' completion. Charge each prefix job only for the
intersection of its running interval with the time up to that point.
This assumes immediate cancellation. Also count occupation if every
prefix runs to completion to show the impact of cancellation lag.

Each cell gives the 20th sorted value, median and 180th sorted value
in seconds. Savings are paired differences computed before summarizing.

| Outcome | Allocation | Lot elapsed | Lean occupation | Lean occupation without cancellation |
| --- | --- | ---: | ---: | ---: |
| Direct | Old | 3325, 3360, 3432 | 91603, 91685, 91784 | 91821, 91877, 91934 |
| Direct | Proposed | 2946, 3056, 3073 | 78922, 79367, 79700 | 79084, 79514, 79875 |
| Direct | Savings | 270, 295, 446 | 11940, 12332, 12806 | — |
| Retry | Old | 3528, 3563, 3635 | 92046, 92110, 92170 | 92057, 92113, 92170 |
| Retry | Proposed | 3149, 3259, 3276 | 79304, 79737, 80099 | 79320, 79750, 80111 |
| Retry | Savings | 270, 295, 446 | 11992, 12362, 12804 | — |

Under immediate cancellation both metrics improved on every paired
draw in each scenario. These are simulated outcomes for one lot.
The difference between the observed 3,858 s and the old retry median
of 3,563 s illustrates the size of the calibration error. Only a
matched live trial can establish a measured improvement.

## Which runs the admission window covers

At `c21df48593`, only fast.yml calls proof-room.sh. Its query selects
queued and in-progress runs by the workflow basename in
GITHUB_WORKFLOW_REF. The 170-minute window follows the fast workflow's
own lifetime. No formal proof run enters that count at any age.
Changing the full workflow wait to 215 minutes leaves that query,
the limit of 81 fast jobs and the 30-second queue check unchanged.

## Paired rebuild protocol

[Preflight 52532057427](https://github.com/Ming-Research/Whitefoot/actions/runs/52532057427)
at `2fae994ed3` found no original build for the stopped checkout.
Use `2a7ec5b1c691debc3fb49bd22cbb7d11f4b7f3fa` cold in both arms,
with the same candidate scripts and frozen artifact 18149027882,
proof-times-Linux-65add136592c467b8a5e445a45d8ef9fff3147e7,
SHA256 `4171a15dda8a3d675803962f0ba4a985f3d261ce863b5e93c6c2dac1d402dd94`.
This substitutes available scheduling data for the missing historical
record. Both plans cover the same 368 leaves and 2,930 library modules.
The independent closure calculation rejected identical and renumbered
plans. Control and candidate peak work were 9,847.007 and 8,746.893 s,
total work 78,771.930 and 65,203.164 s, maximum chain 1,243.850 s
in both, peak four-core estimate 2,461.752 and 2,186.723 s.

Run both on each part's same hosted machine, control first on even
parts and candidate first on odd ones. Start each with no Lake build,
the same toolchain and a fresh formal deadline. Join each arm separately.
Record actual elapsed and occupied job time. Reconstruct each workflow
by charging common preparation once per job, its own planning, build,
pack, upload, joined stages and results, taking the latest parallel
finish for elapsed and summing runner time excluding queues for occupied.
Report queue effects separately. Exclude the other arm and trial-only
copies and checks. Incomplete or stopped builds give no timing verdict.

For each runner divide candidate by control summed plain Built seconds
on their intersection to get r. Let D be control minus candidate maximum
command seconds. Let U be the larger absolute change in the candidate
maximum after dividing each duration by its r or the control maximum
after multiplying by r, plus 0.02 s for two command readings. This tests
sensitivity to speed changes, without giving a confidence interval.
Require common work on the deciding hosts and both final checks passing.
Accept D > U if neither reconstructed total increases. Reject D < −U.
Otherwise repeat once reversing every order. Require both gains positive
and their mean above both mean U and half the absolute difference of
the gains. For each total require mean candidate minus control at most
half the absolute difference between those two deltas. Report both
values and any regressions. Unresolved uncertainty or failure to improve
rules out the redistribution, independently of the deadline fix.

## Paired rebuild on December 29, 2026

[Run 52532861017](https://github.com/Ming-Research/Whitefoot/actions/runs/52532861017)
at `16946ec062` ran the protocol above. The temporary workflow in that
commit contains the commands. The input artifact was 18148959015.
Eight four-processor hosts used Lean 4.35.0 and the same frozen timings.
Both arms started cold. Each reset removed .lake. No trial build was
saved to the formal cache. Each row gives command seconds followed by
the number of common modules and the two sums of their plain Built
seconds (exclude suffixed products). C denotes split, P formal-split.

| Part | CPU | C | P | Common | C sum | P sum |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 9V74 | 2748.97 | 2395.01 | 1635 | 7487.571 | 7394.675 |
| 1 | 6975P-C | 2111.73 | 1995.39 | 1633 | 5748.926 | 6051.231 |
| 2 | 8573C | 2799.71 | 2521.15 | 1553 | 6957.196 | 6982.341 |
| 3 | 7763 | 3301.32 | 3017.55 | 1683 | 9108.910 | 8879.292 |
| 4 | 6975P-C | 2162.22 | 1837.60 | 1336 | 5029.585 | 4995.561 |
| 5 | 8370C | 3139.33 | 2677.39 | 1073 | 5693.055 | 5647.057 |
| 6 | 9V74 | 2535.55 | 2111.41 | 945 | 4104.646 | 4181.094 |
| 7 | 9V74 | 2842.16 | 1091.42 | 574 | 2735.358 | 2674.935 |

All sixteen commands exited 0. Part 3 sets both maxima. D = 283.77 s
exceeds U = 83.24 s. Both maxima exceed the former 50-minute cutoff
even before preparation. The reduction in peak time holds here even
though the range across parts grew. In particular, part 7 now has far
less work. Host mix and which part gets that host still matter.

The two final jobs found all eight uploads each and reported 2,930
finished modules and 11 left. Coverage, build with warnings fatal,
theorems, runs and syntax all exited 0 twice. The results job checked
the .olean hashes against the expected source paths in each part,
including repeated modules, and found identical products across both
unions. Stage CSVs were present and the trial XML had zero errors.
The control reported runs at 37.0 s against 35 and syntax at 12.5 s
against 10. Candidate syntax took 10.3 s against 10. These stages
execute unchanged commands after the same products on different
hosts. Treat the spread as runner variation for this comparison.
No stage budget changed.

[Job intervals and cache checks 52554763721](https://github.com/Ming-Research/Whitefoot/actions/runs/52554763721)
at `035618631f` read the paired run's job records. From first creation
13:40:25 UTC to last completion 15:38:37 the actual paired trial took
7,092 s, occupying 41,011 job seconds. The longest paired job took
6,403 s of its 150 minutes. The two joins ran in parallel. The trial
fit the fast workflow's outer 170 minutes. That run of the cache checks
also exercised a failed and restored build with Lake and verified that
the formal results XML reports errors for both missing required jobs.

### Reconstructing separate workflows

These are estimates from measured job steps. Seconds by part include
shared setup (job setup, checkout, Prepare, checkout cleanup and job
completion), then Build, Pack and Upload in each arm. GitHub rounds
steps to whole seconds. Build includes its stage reporting.

| Part | Shared | C build/pack/upload | P build/pack/upload |
| --- | ---: | --- | --- |
| 0 | 29 | 2749/8/13 | 2395/7/14 |
| 1 | 27 | 2112/7/16 | 1996/7/15 |
| 2 | 29 | 2801/9/9 | 2521/9/6 |
| 3 | 27 | 3302/11/11 | 3019/10/10 |
| 4 | 27 | 2163/8/14 | 1838/6/13 |
| 5 | 22 | 3140/10/13 | 2679/7/9 |
| 6 | 30 | 2537/8/12 | 2111/6/8 |
| 7 | 32 | 2842/9/9 | 1092/3/4 |

Exclude trial resets (41 s), hash checks (33 s), part input downloads
(11 s), evidence uploads (11 s) and the other arm. Charge 47 s for
planning less the 5 s comparison and 1 s input upload, plus each
division's own 1.74 or 2.26 s. Charge the final jobs less the trial
input download, 549 and 458 s. Their joins took 226 and 183 s and
final checks 292 and 244 s, including build commands of 223.73 and
176.25 s. Charge each the same 17 s results job, including trial
checkout and comparison that cannot be separated from collection
at this resolution. The independent cache test is outside both totals.
These approximations omit sub-step gaps in the parts and use the
trial's checkout and collection costs as proxies.

Summing with the longest part gives 3,959.74 versus 3,584.26 s
without queues. Use the same observed plan wait (3 s), part waits
(4 s on parts 0 and 4, 3 elsewhere), larger join wait (67 s, versus
51 s) and results wait (3 s) for both, giving 4,035.74 versus
3,660.26 s. Summing all jobs without waits gives 22,644.74 versus
18,526.26 occupied seconds. Even charging both the slower final job
removes only 91 s from each improvement. The final hosts differed,
so that 91 s cannot be assigned to placement alone. Both totals fell
and the command gain passed the sensitivity test. Retain the placement
without a repeat. This is one cold checkout. The six-run lot and warm
starts remain simulations.
