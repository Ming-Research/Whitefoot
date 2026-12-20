# Lean stage budget evidence

## Historical checks

- The full [check of `cbd3bcb23dd4`](https://github.com/Ming-Research/Whitefoot/actions/runs/50476083784/job/155747862324) reached its 13,653 MiB cgroup limit during the wide build on Xeon 6975P-C. `Whitefoot.OverlapCaseProof.Judged` and `Whitefoot.FirstCaseWalk` each exited 137, and the build exited 1 after 234.09 s. The [repeat](https://github.com/Ming-Research/Whitefoot/actions/runs/50476813376/job/155750083697) used the same restore key on EPYC 9V74, peaked at 12,325 MiB under a 13,935 MiB limit, and exited 0 after 526.69 s. The two hosts do not isolate what drove peak memory.
- Running `recompute-time-budgets.py against` on the repeat's logged stage records prints `the table has no budget for it` for `proof-build-cached-wide`, although the same log names `proof-build` as its 205 s budget row. A [regression test](https://github.com/Ming-Research/Whitefoot/actions/runs/50585173814/job/156086750397) fails on this missing historical comparison. The independent row also needs its own samples under the original stage label.
- [Fast run 50485418738](https://github.com/Ming-Research/Whitefoot/actions/runs/50485418738/job/155776289435) predicted 93 of 589 modules and 179.032 of 611.508 s, so both estimates fell below a third. It used the 75 s narrow budget and took 294.44 s. The estimate already exceeded the selected row before the build started.
- The [fast check of the tree at `6bb1e2550`](https://github.com/Ming-Research/Whitefoot/actions/runs/50492071506/job/155796663969) restored the main key ending `28aa6e93` at 13:18:06 UTC and rebuilt 319 of 592 modules in 450.59 s. The [main proof push](https://github.com/Ming-Research/Whitefoot/actions/runs/50491945366/job/155796275566) restored the same key, rebuilt the same predicted set by count, and saved the exact requested key ending `e27493ea` at 13:26:40 UTC. The warmup window explains that check's fallback. `proof.yml` publishes the main Lean cache.
- The [W1433 multi-job trial](https://github.com/Ming-Research/Whitefoot/actions/runs/50572614298/job/156051621562) printed six successful command exits and was cancelled at the close of the wide arm. The [named fast proof check](https://github.com/Ming-Research/Whitefoot/actions/runs/50577708606/job/156063715310) completed a 1,172.73 s cold build and all subsequent stages. The multi-job request reached its overall deadline even with all six proof commands complete. Whether an ordinary `fast.yml` proof request has reached that deadline remains open.

## Comparisons to make before resetting budgets

Use timing records for discovery and command exit codes in Actions logs for budget eligibility. Group by stage, CPU model and cache/build layout. Keep fast and formal runs identifiable and retain the earlier samples as history. Replay the old and proposed classifiers against predicted scope, then compare those classifications with completed build times. Test both sides of any estimated-time boundary and cases with missing timing or source records. A cutoff that shifts ordinary narrow edits into the wide group without preserving sensitivity to their slowdowns fails the comparison.

The engine's O5102 and O5103 compare fast proof requests by the main commit they stand on. To attribute the shift, compare `9659a5b33^1`, `9659a5b33` and the combined-library layout on the same runner class with matched cache state and the same phase commands. Compare Lake's work (including any rebuild or link) with the time of the completed executables under the same inputs. Isolate only a difference that repeats and verify attribution by removing the suspected work with the checked outputs preserved. A shift that does not repeat under the matched build is evidence against attributing it to that source change alone.

## Reading the logs

The [stage readings](lean-stage-budgets.tsv) keep the printed seconds and
exit codes of the build, theorem table, case runner and syntax commands.
Prepend `proof-` to the logged build label in the table. The two ratios
are predicted rebuild / whole model, in modules and seconds. A dash means
no estimate. The timestamp is the log line for the end of the build,
which a trial can print after the command has ended. Open a job at
`https://github.com/Ming-Research/Whitefoot/actions/runs/RUN/job/JOB`.
Fast and formal are the named fast check and the full proof workflow.
The trials are selected combined-library controls from the
[rebuild investigation](lean-rebuilds.md), including several independent
restores in one job. Keep those controls separate from routine builds.
The split-library readings are historical examples and include failures.
Only an exit of zero for the individual command supplies a budget sample.
For the regular jobs, the last columns give coverage seconds and exit,
the proof job's result, restored source, number of distinct modules
reported built in the build stage, checkout and whether Lake linked
the coverage executable. Count `Built NAME (` lines, without targets
that have a colon, between the build's START and END. A failed job can
have partial counts. The trials lack this extra set of columns.
The time of an entire job includes the other checks and setup.

## Where the two slow commands stopped

On the four-processor EPYC 7763 image in O5102 and O5103, the two
readings that reproduce both reported medians were failures. In
[50502366511](https://github.com/Ming-Research/Whitefoot/actions/runs/50502366511/job/155828313530)
on `5ecebdc46`, the build failed at `TypeProof/ScopeTypes.lean:1719`.
The theorem, run and syntax commands each invoked Lake, which tried to
build that module again and failed at the same argument. The log reports
9.2, 9.5 and 9.3 s for the module alone. In
[50504498662](https://github.com/Ming-Research/Whitefoot/actions/runs/50504498662/job/155834907871)
on `baebacd92`, each attempt spent 8.2 s on
`ConcurrencyProof/StepWalk.lean`, with argument errors at 781 and 784.
Neither job reached the theorem or syntax executable. The engine's
millisecond readings give (9908 + 8704) / 2 for syntax and
(9915 + 8788) / 2 for theorems, 9306 and 9351 whole milliseconds.

At 15:25:24 UTC on December 19 these were the only two such fast
readings from that base onward. Both are work edits beyond their
respective main bases `9659a5b33` and `0ab6371f2`. The first work
added ScopeTypes. Neither file changed in the main diff from `3cd2a79f1` to
`9659a5b33`. On the first parent's base, the same work and cache key
in [50501113163](https://github.com/Ming-Research/Whitefoot/actions/runs/50501113163/job/155824463413)
failed earlier in SelectedItems. Its 1.18 s per command is also a failed
compile. Timing successful copies of the two main trees would not
recreate either failure.

The control for discarding every stage of a failed job is
[50506143479](https://github.com/Ming-Research/Whitefoot/actions/runs/50506143479/job/155840039688).
A fixture failed, but both commands finished successfully in 3.45 s
(theorems) and 4.79 s (syntax). In the [memory failure](#historical-checks)
the theorem command even rebuilt both stopped modules and then passed
in 70.94 s. That time counts. Skipping commands after build failure
would lose results, and running a previously cached executable could
check the wrong source. The combined library also retries failed
dependencies, as [50584769970](https://github.com/Ming-Research/Whitefoot/actions/runs/50584769970/job/156085508425)
shows for OwnProofs.Common.

Correcting the path premise at 1719 in `7e36e307a` removed the failure
in [50503791733](https://github.com/Ming-Research/Whitefoot/actions/runs/50503791733/job/155832705549).
Correcting both StepWalk calls in `47c2541b2` exposed MemberOtherSteps
in [50504937575](https://github.com/Ming-Research/Whitefoot/actions/runs/50504937575/job/155836292657).
After the latter correction, `06d764de5` passed
[50505427958](https://github.com/Ming-Research/Whitefoot/actions/runs/50505427958/job/155837789574).
These checks verify the failure sites, on different CPUs. The later
7763 run 50507917681 of the second work passed both stages in 3.49 and
4.62 s. The two formal jobs on the exact parent and merge, 50499496771
and 50500736962, passed both stages on different CPUs.

The same distinction explains the two fast theorem readings at the
`a87fa6c53` boundary on 9V45. In 50585235399 Lake retried BindingReports
and TypeInterface (11 s for the latter), and in 50586672629 it retried
SecondCase (3.1 s). Each build and each theorem command exited 1.
Earlier 9V45 run 50579373377 repeated CallSteps (11 s) and 7763 run
50584790308 repeated ConstSources (28 s). These are actual costs of
failed attempts. A successful stage of the same job still counts.

For cases, in 50480003729 the long loop
`inv1-pos-break-free-inner-continue-outer` accounted for 49.179 of
55.17 s on 8573C before `80de6beda`. The [same-source control](lean-headroom.md#row-preparation)
measured the saving from preparing rows without cutting iterations or
changing the 91 records. On the combined library 50586365879 on 8573C
spent 25.959 of 30.27 s in this case. The latter two builds are not
a controlled pair.

## Comparing absolute limits on the time estimate

Keep the strict one-third tests on both estimates. Compare additional
strict upper bounds on the predicted seconds, fixed at the current
smallest, middle or largest narrow budget or selected from the current
runner's narrow cell. Cache timings come from the producer, which can
be a different CPU. The numbers below use the 15 successful restores
logged as narrow in the combined-library trials and checks of #1433.
Actual time is used only to score a prediction.

| Added limit (s) | Moved to wide | Of these, within narrow budget | Still narrow and over |
| --- | ---: | ---: | ---: |
| None | 0 | 0 | 2 |
| 75 | 6 | 4 | 0 |
| 100 | 4 | 2 | 0 |
| 125 | 2 | 0 | 0 |
| Runner's cell | 6 | 4 | 0 |

The two 143 s predictions took 144.58 and 161.29 s on 7763. The four
other moves under the runner's cell are 107 s predicted and 60.80 s
actual on 9V45, 108 and 72.50 s on 6975P-C, and two predictions of
75.479 s that took 40.01 and 41.33 s on 9V74. A fixed 125 s also
separates the original 179.032 s prediction from small edits.
It can leave a prediction above a particular machine's narrow cell.
Retain the logged estimate and flag actual overruns there.

For an independent comparison, take the available routine checks on the
merged layout. Compare the same alternatives on the same jobs. Prefer a
fixed boundary if it catches the observed expensive rebuilds while moving
fewer within-budget restores than the runner's cell. Count both kinds of
disagreement and keep unexpected slow small builds visible. Report the
extra successful wide saves the change could make eligible. Keep
the original labels for every budget calculation. In particular a
replay cannot move a slow reading out of the sample that recorded it.

## The three clocks in ordinary fast checks

The engine's Whitefoot fast job history through 50585264027 contains
2,365 passing and 2,525 failing proof jobs. For each reading, take the
earliest job creation and the latest job creation plus that job's queue
and running time. The longest observed span is 1,335 s in
[50518995257](https://github.com/Ming-Research/Whitefoot/actions/runs/50518995257).
The proof job queued for 3 s and ran for 1,321 s, including a
1,225.95 s wide build. The maximum queue of 718 s belongs to a
different request. These spans do not include engine dispatch time.

Jobs missing from that history matter. The GitHub Actions list of
cancelled fast dispatches since the proof job arrived in
`9cf791ea7` (2026-12-07 21:09 UTC) through 50585264027 includes nine
cancelled proof jobs. Check each job's annotations as well as its
start and completion. Seven have the old 20-minute job timeout
annotation (runs 47981114739, 47989601757, 48127918374, 49486601528,
49535850301, 49535852604 and 49535858204), even though the recorded
job spans are 25 minutes. The other cancelled dispatch in that
interval, 47937668078, skipped proof.

| Run | Proof queue (s) | Build exit 124 (s) | Proof start to cancellation (s) | Dispatch to completion of results (s) |
| --- | ---: | ---: | ---: | ---: |
| [50580381381](https://github.com/Ming-Research/Whitefoot/actions/runs/50580381381/job/156071999264) | 2 | 1262.03 | 1454 | 1464 |
| [50582552525](https://github.com/Ming-Research/Whitefoot/actions/runs/50582552525/job/156078701493) | 3 | 1262.13 | 1454 | 1465 |

Each later run stopped the build at its command deadline, started the
theorem stage, printed 150 s of progress there and was cancelled with
the **24-minute job** timeout annotation. Results succeeded. Both ran
the split library. A dash in a stage's time and exit columns means
there was no completed command in the log. A longer overall request
limit could not have completed either job.
