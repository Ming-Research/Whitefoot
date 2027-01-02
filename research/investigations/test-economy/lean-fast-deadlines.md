# Time left for a fast Lean build

## Question and comparison (#2378)

Does the build command stop at its own allowance or at the time left in
its job? Compare the same logged estimates, CPU rows and preparation under
the existing deadlines and larger finite ceilings. Select fast.yml runs
from 2026-12-29 11:00 UTC onward in the engine's timed jobs, with a failed
run and a part lasting at least 3000 s or proof lasting at least 4500 s.
Include the three longest passing builds by job length and a recent pass
at each width, the unestimated builds and shorter failures as controls.
This deliberately samples the boundary. It cannot recover the population
or incidence in an earlier report without its run list.

Use the command's START limit, STOP reason, END status and prior located
Lean diagnostics. Count memory stops separately. Compare the time on
either side of the command with the job and stage limits and allow for
queueing outside jobs. A stopped duration is a lower bound. Reject a
ceiling that still truncates a sampled stopped command within its
estimate-based allowance, or loses time for upload and reporting. Prefer
the smaller sufficient limit. Report additional occupied seconds as a
bound separately from any observed completions. Do not change the number
of machines, cache policy or formal checks in that comparison.

## Log replay on 2026-12-30 UTC

[Inspection 52687014375](https://github.com/Ming-Research/Whitefoot/actions/runs/52687014375)
at `91a204ea81` read the job times and archived logs of 68 runs. The
temporary workflow in that commit lists the sample. [Inspection
52688571185](https://github.com/Ming-Research/Whitefoot/actions/runs/52688571185)
at `be5a094351` checked the command lines and the causes of missing
estimates. For a join use **the estimate printed by proof-check after
overlay**, since the first estimate in the log can precede the overlay.
In 52638764092 the first was 3280.068 s, the final one 151.960 s and the
command took 114.40 s. In 52518633310 the corresponding figures were
4293.920, 4267.710 and 4450.12 s.

[Command rows](lean-fast-deadlines.tsv) retain every deadline stop and
selected controls. Width 1 means no part ran. P is the proof job and a
number is a part. CPU comes from the engine's timed_steps and machines
joined to timed by reading, run ID and unit. Cache compares the .lake
restore key in the job log with the requested key. None means no restore
observed. Pre and post are seconds from job start to START and from END
to job end rounded to seconds. They include setup before the first step
and later checks where run. Old is the START limit. Elapsed and exit are
the command's END, including shutdown. Every 124 here also printed STOP
deadline exceeded. Located counts occurrences of Lake errors with a Lean
file, line and column before STOP in that command. Zero does not rule
out other errors or an error in another part. Memory flags an explicit
memory limit report.

| Job | Runs with a stop | Stops | Stops with located errors | Stops with memory reports |
| --- | ---: | ---: | ---: | ---: |
| Three parts | 10 | 13 | 6 | 2 |
| Six parts | 19 | 27 | 1 | 0 |
| Single | 22 | 22 | 6 | 0 |
| Join | 1 | 1 | 0 | 0 |

* In 52663658554 parts 0 and 2 on EPYC 7763 restored the selected
  directory and stopped with no located error. Four other machines
  finished their parts. The final job reported 90 modules left and
  2676 finished, failed at Require every part and took 329 s. The
  engine's reading 45877 gives 3 s queue per part and 4 s for the join.
  In 52652437987 part 0 reported three located errors and exited 1 in
  1866.86 s before two stops on other machines. In 52617604203 all
  three parts reported memory exhaustion. More time cannot cure that.
  In 52504991832 the interrupted job was static at checkout, distinct
  from part 0's exit 1. No cancellation is counted as a deadline stop.
* In 52552119177 the 6975P-C allowance already equals the printed 4415 s
  limit. Four located errors preceded STOP. A later job deadline alone
  cannot extend it. In 52543213099 and 52630613105 the estimator reported
  a cycle after a restore, with 2476 of 3132 and 290 of 2994 modules to
  rebuild respectively. One hit 1260 s with no located error, the other
  exited 1 at 22.77 s with five. The cold 2400 s floor applied to neither.
* In 52518633310 the join missed its key after six passing parts.
  Overlay left 2069 modules, and classification including importers
  estimated all 2613. In 52593070916 an empty start left 431, all 3005
  were in the rebuild estimate and the actual build passed after 1251.44 s.
  A full estimate is possible even where many products are reusable.
  These examples predate the cache increase and say nothing about its effect.

## What larger job deadlines buy

Replay the table with the rows of `.github/time-budgets.txt` at
`5017a74f03`. For an estimate E in milliseconds the allowance in seconds
is max(1260, ceil(cell × (E + 30000) / 100000) + 300). The cell is 145
on 9V45, 170 on 9V74 and 6975P-C, 245 on 7763, 8573C and unmapped
models. The proposal uses 5400 s for an unestimated fast build, cold
or restored. This rounds up the observed whole estimate 5096.645 s
plus 300 s to a minute. It is a finite fallback, with no prediction
that a cold build on a slow machine finishes by then. Keep the budget
row and reporting independent of that choice.

For each stopped row compare its allowance with the build ceiling less
preparation, conservatively charging preparation from job start. Sum
the positive increases from old limit to the smaller of the two for the
additional command seconds if every stopped command uses all its time.

| Part / proof build ceiling, minutes | Allowances still cut, of 63 | Extra machine seconds up to |
| --- | ---: | ---: |
| 90 / 120 | 54 | 149367 |
| 120 / 180 | 15 | 239595 |
| 145 / 215 | 0 | 248769 |
| 150 / 225 | 0 | 248769 |

The largest preparation plus allowance is 8635 s on three machines
(52535251296 part 1), 6851 s on six (52534706756 part 2), 12709 s
alone (52519251726 with 886 s before START) and 13082 s in the joined
controls (52593070916). At 145 / 215 there are only 65 s left on the
first and the last exceeds its ceiling. Take the first five-minute
increments leaving at least five minutes on all four maxima, 150 / 225.
Keep ten more minutes for part shutdown and upload and fifteen for
proof, including five for later stages. The retained commands have at
most 32 and 107 s after END respectively. The job clock starts before
the first workflow step, so these are margins, not guarantees.

The four contributions to the last bound in table order by job type
are 51398, 76153, 114836 and 6382 s. These are potential machine costs,
not a forecast of wall time, retry savings or verdicts. For example
52663658554 gains at most 2040 and 2039 s on parallel commands. In
52650230804 the single command gains up to 7344 s. In 52543213099 the
gain in allowance is 4140 s. The short estimated 52671446260 still has
1260 s and returned after 308.01 s. No successful command needs extra
time in the replay. A future estimate beyond the envelope is still capped.

## Queue and cache boundaries

Fast jobs can use 10 + 160 + 240 + 5 = 415 minutes serially, with
cleanup beside results. In the engine's fast job records since 12-29
11:00 UTC, 52667281313 had 2930 s elapsed from first creation to last
finish for these jobs, against 30 + 1816 + 165 + 5 s in the jobs on the
longest path by duration. Allow 20 minutes for such gaps (914 s here)
and dispatch overhead, for 435 minutes in all. This does not promise a
wall-clock bound. In wf-agents `4b7dca4e3b` the hosted wait in
`crates/carry/src/host/github/fast.rs` uses Waiting::tick and ran_for.
Observed waits with no running job and a queued job can be excluded.
A creation-time cutoff can therefore omit an active run even if it equals
the timeout. Count paginated queued and in-progress fast runs regardless
of creation time. Preserve the capacity and wait checks.

At `5017a74f03` the initial selection in `.github/proof-sources.pl`
orders up to ten history entries by work left and may supply no main
entry. A formal key prefix alone does not prove ancestry. The save in
`.github/workflows/proof.yml` is on the main ref and may be for a
commit being checked for merge. For a divided fast join missing its
selected key, use current main history order and the same configuration's
formal entries. Reclassify against what actually restored before adding
the parts. A trace in that newer base can postdate division, so its
timestamp alone cannot show a part built a changed module. The complete
Lake check and the independent requirement for every part remain necessary.

## Candidate trial criteria

Use the proof tree `b426edb9aae22776a8d3cc4f6e798b6b0d6037bd` of
`4dc31cfb43` for the broad trial. Start cold with a recorded main
timing file, keeping that file fixed for the three-part, six-part and
single builds. Record its key and digest, targets, processor model,
effective estimates and command limits. Measure the two joins separately
from their parts. Keep each dispatch inside the pre-merge engine limit
of 170 minutes, using a shorter trial deadline if needed and recording
that cap. A trial cap reached without a verdict leaves the question open.

Use one uninterrupted execution per build. The old stop on the same
runner is the earlier of its former command limit and 3000 s for a part
or 4500 s for proof after the deadline step, including preparation.
Require at least one build still running there to finish successfully
or report a located Lean error before its new limit. A faster completion
is a control. Reject a short estimated check that loses its former
command limit or waits after completion. Record START, STOP if any, END,
the final stage status, XML, time in jobs and time queued separately.
Do not infer a completion time for a stopped command.

Independently restore real Lake products with the cache actions, using
a known key and a deliberately absent key. Compare the matched key and
restored files against main history and the checked configuration. For
a mixed setup and trace, ask Lake before and after suppressing the
interval. Reject changed Lake freshness, a missing fallback log, a
spurious next-build interval or any passing result with failed,
cancelled or missing parts. Use fixtures for listing races and unavailable
entries without deleting shared caches. Do not attribute any difference
to the cache capacity or the number of jobs admitted.

## A later single-machine stop on work 2387

Keep this case separate from the original 68 runs and their replay totals.
[Inspection 52714565559](https://github.com/Ming-Research/Whitefoot/actions/runs/52714565559)
at `304adbbc0d` and
[inspection 52715043959](https://github.com/Ming-Research/Whitefoot/actions/runs/52715043959)
at `858bce8f2e` read existing logs. Neither reran the work.
Engine readings 46102 and 46128 give job times and CPU models.
All times below are UTC on 2026-12-30. Keys below omit the common
configuration and abbreviate tree hashes.

The 145 in observation 8496 was the author's count relative to main
before submission, without confirming a build was available. The checked
commit `9797acc752c2` includes `c9e003fa5862` as a parent and differs
from it in 14 proof files. Its proof tree is `34bd5c0752dd`.

In [52697729662](https://github.com/Ming-Research/Whitefoot/actions/runs/52697729662)
the formal build of that main parent, tree `83199b924309`, was absent
from the five logged candidates. Both selection and the proof job restored
timings for `9a7ef109288b`. Selection ranked the formal build of
`c48f9649d741`, tree `9a7ef109288b`, first with 2904 affected modules and
17724 seconds of work. The six proposed parts had estimates of 2341 to
2342 s. Selection had queued for 155 s, so the 30 s admission rule chose
one machine. The proof job queued for 452 s and restored that exact
`proof-lake-v2` key. Against the restored directory it found 611 changed
modules and 2904 to rebuild out of 3481, with 3281 prior timings.
Selection and restoration agreed. This case involves no divided join.

The four-processor Xeon 8573C estimated 4431.077 s of 5045.171 s.
Its cell of 245 gives a 10930 s budget and 11230 s command allowance.
At 07:01:25 the command got 4395 s, consistent with the old 4500 s
ceiling less 105 s since the deadline step. The job had begun 107 s
before START. STOP reported a deadline at 08:14:40. END recorded exit
124 after 4397.15 s. Peak memory was 12027 of 13934 MiB. No located
Lean error was found. Static passed. The proof job lasted 4547 s,
including about 43 s after END. With the approved 13500 s ceiling even
charging 107 s leaves 13393 s, enough for 11230 s. That gives up to
6835 extra command seconds. The completion time remains unknown.

The source record excluded 898 unfinished modules with 4059 s of prior
work. The log confirms a save of `fast-proof-v3-34bd5c0752dd-partial-4059-…`
at 08:15:19 and a lookup hit one second later. This establishes a saved
entry with progress, without establishing a successful resumed build.

In [52710470955](https://github.com/Ming-Research/Whitefoot/actions/runs/52710470955)
the checked commit `f84ab69b2535` had also changed
`proof/Fixtures/AppendReading.lean` since the stop. At 08:21:52 the
partial entry ranked second. The now available formal build of
`c9e003fa5862` ranked first with 145 modules and 945 s of work.
The selected and restored build tree was `83199b924309`. The separate
timing keys were `83199b924309` at selection and `6ad8aad1ddb7` in proof.
The restored directory required 145 modules from 14 changes. The EPYC
9V74 estimated 236.339 s, got 1260 s and exited 1 in 195.68 s with a
located error. Six modules remained. A new partial entry for
`3cc379061b02` was saved and cleanup deleted the prior partial at 08:33:00.
The first partial was eligible but never restored by this follow-up.
The shorter run cannot measure the benefit of resuming it or extending
the deadline.

## Hosted controls and trial bounds

On 4b3646094e, run 52726267314 used real Actions caches under isolated
keys with a compiled Sample module. The exact key restored work, the
missing key restored main, and an absent first fallback with main second
also restored main. Neither a double miss nor an initially cold check
restored files. Single-machine alternatives restored work before main.
The labels describe fixture keys, not a live eviction. Lake with
`--no-build` returned 0 both before and after the mixed interval was
removed and 3 both times after a source edit. The job took 39 seconds.

Run 52726267208 independently restored each old rule. The deadline
tests reported 2947 and 4402 seconds for the part and single cases and
rejected the old cold fallback. The join tests rejected twelve keys,
a mixed interval and the old verdict. The separate Lean control failed
on an expected name missing the generated suffix `_fixtures`.

For the cold trial, keep the selected proof tree and its other source
inputs. Use candidate scripts and budgets, one timing artifact from
main and distinct part numbers 0–2 and 3–8 in the same run. Limit
planning to 5 minutes, concurrent builds to 115 and joins to 35,
leaving 15 for gaps under the original engine wait. Stage deadlines
are 110 and 30 minutes respectively, so builds stop at 105 and 25
minutes including preparation. Only parts and the single build can
demonstrate a crossing. A join tests product reuse and the final verdict.

## Cold builds past the old stop

[52979276814](https://github.com/Ming-Research/Whitefoot/actions/runs/52979276814)
at `816ad4c04f` built the proof tree of `4dc31cfb43` from nothing on
2026-12-31, with the candidate scripts and one timing file for every job
(3232 of 3233 modules timed, SHA-256 `394aca50…`). The plan job checked
the timing file and both divisions. Limit is the START limit under the
trial's own 110-minute job deadline. Since clock adds the logged setup
steps after the deadline step to the command's time, rounded to seconds.
The old stop was 3000 s on that clock for a part and 4500 s for proof.

| Build | CPU | Estimate, s | Limit, s | Command, s | Since clock, s | Past the old stop |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| Three, part 0 | EPYC 9V74 | 2842.197 | 5183 | 4479.11 | 4504 | yes |
| Three, part 1 | EPYC 7763 | 2842.198 | 6277 | 4749.47 | 4772 | yes |
| Three, part 2 | EPYC 9V74 | 2841.996 | 5183 | 3582.34 | 3611 | yes |
| Six, part 0 | EPYC 9V45 | 2245.046 | 3599 | 2431.41 | 2459 | no |
| Six, part 1 | EPYC 9V74 | 2244.841 | 4168 | 3013.42 | 3044 | yes |
| Six, part 2 | EPYC 9V45 | 2244.856 | 3599 | 2304.00 | 2331 | no |
| Six, part 3 | EPYC 9V74 | 2245.052 | 4168 | 2968.15 | 2995 | no |
| Six, part 4 | EPYC 9V45 | 2245.023 | 3599 | 2156.67 | 2183 | no |
| Six, part 5 | EPYC 9V45 | 2245.051 | 3599 | 2189.30 | 2217 | no |
| Single | EPYC 9V74 | 4371.700 | 6265 | 5142.45 | 5176 | yes |

Every command exited 0. Five of the ten builds were still running at the
old stop and finished between 44 and 1772 s after it. The single build
also ran coverage before the build and theorems, runs and syntax after it,
all with exit 0. Its limit was the trial's cap. The former stop would have
lost a passing verdict in each of these five, so the criterion set above
is met without inferring a time for any stopped command.

The three-part join on EPYC 7763 and the six-part join on Xeon 8573C each
received 3222 finished modules, left 11 to build, and passed every stage.
Their products were in place after 85 and 237 s and the builds took 344.56
and 315.69 s. Neither join passed the old stop.

By job time the three parts and their join occupied 13541 s, the six and
theirs 16075 s and the single build 5247 s. The engine recorded no queue
times for this trial workflow. The parts' deadline steps all ran within
two seconds of each other. This is one cold sample on mixed processors. It does
not compare the widths, and it does not show how often a stopped build in
the replay would have finished.

## The exchange between machines

This section describes the exchange before machines deleted what the others had
taken. See [lean-machine-speeds.md](lean-machine-speeds.md) for what replaced it.

Main at `fabcf47225` makes each module on one machine and hands it to the
others through artifacts. `.github/actions/proof-share/exchange.mjs` spaces
a machine's uploads so that its share of the 1000 artifacts the package
lists lasts 95 minutes, the stage of a formal part. A fast part may now run
to minute 155. In the replay sample 31 of the 40 stopped parts have an
allowance above 95 minutes. Those come from the older division, in which
machines repeated modules.

We evaluated `pause` on 2026-12-31 for a machine that always has a product
to give and whose uploads take no time. This is an upper bound on the
artifacts, not a run. Each machine's room is its share of 950, and the
other jobs keep 50. The last column gives the seconds between two uploads
once 15, 30, 60 and 90 minutes have passed.

| Machines | Planned for, min | Runs to, min | Artifacts of all machines | Upload interval, s |
| ---: | ---: | ---: | ---: | --- |
| 3 | 95 | 95 | 927 | 10, 15, 30, 46 |
| 3 | 95 | 155 | 981 | 10, 15, 30, 46, then 200 |
| 3 | 155 | 155 | 927 | 10, 19, 39, 59 |
| 6 | 95 | 95 | 906 | 22, 44, 90, 138 |
| 6 | 95 | 155 | 1014 | 22, 44, 90, 138, then 200 |
| 6 | 155 | 155 | 912 | 26, 52, 107, 161 |
| 8 | 95 | 95 | 888 | 34, 69, 137, 200 |
| 8 | 95 | 155 | 1032 | 34, 69, 137, 200 |
| 8 | 155 | 155 | 944 | 39, 81, 162, 200 |

Left at 95 minutes, six and eight machines could pass the 950 they share,
and even the 1000 that are listed. Planned for 155 minutes they stay below
950. The price is a longer interval in the first 95 minutes, by 5 s at
minute 15 and up to 25 s at minute 60. No interval passes 200 s, and a
machine is given up after 300 s without a sign.

[53003380379](https://github.com/Ming-Research/Whitefoot/actions/runs/53003380379)
at `c8219f6352` put the old rules back one at a time. With the duration
left at 95 minutes the exchange's test failed, as one of three machines
gave 327 artifacts of its 316 in 155 minutes. With the old bundle it
failed because that bundle took a start without a duration.

[53004003416](https://github.com/Ming-Research/Whitefoot/actions/runs/53004003416)
at `9ca4bbd9c3` went on with the rest. The controls failed where the bundle
lost the duration on its way to the detached process, where `fast.yml` gave
none, where an old kept state suppressed a partial save, and where only the
matrix's result was asked while a part was unknown or skipped.
[53005874682](https://github.com/Ming-Research/Whitefoot/actions/runs/53005874682)
at `ad5bd850c3` showed that the old condition let `proof` build after a
join that had found a part failed.

Main then changed what `pause` follows: a machine's own progress and no longer
the time gone by ([lean-machine-speeds.md](lean-machine-speeds.md)). The table
above is of the former rule. The time a part may take still bounds the new one,
which pauses 200 s as soon as the room left would only just last that long. So
`fast.yml` still gives the exchange its 155 minutes, and the exchange's test
covers both lengths.
