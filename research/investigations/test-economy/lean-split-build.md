# Can the Lean build before a merge run on several machines? (2026-12-25, item 2038)

The build stage of `proof.yml` averaged 1,002 s over 92 restored builds from
2026-12-23 to 2026-12-25 (the engine's `timed_steps`). This record asks how to
divide it over GitHub's standard four-processor machines. It is exploratory up
to the comparison on merged commits, whose criterion was fixed before its runs.

## Model

36 passing merge checks from 2026-12-23 21:18 to 2026-12-25 04:32 UTC give the seconds of each
product Lake built (`Built` lines of the job log) and `git` gives the imports
of the checked commit. A schedule of those times on four processors predicts
the build stage of the same run: mean 960 s, without the 30 s that the roots
outside the library take, against 990 s measured.

A machine that builds a set of modules must also have what they import. In the
model each machine builds that itself from the same kept build, so one module may
be built on several. Modules that nothing else imports are assigned one by one
to the machine that ends first, then moved from the fullest while that helps.

| Division | Longest machine (s), all on one CPU model |
| --- | ---: |
| One machine | 960 |
| Fixtures on one machine, the models on another | 850 |

`proof/Fixtures` is 29% to 46% of the work, but what the fixtures import
makes the fixture machine build 82% to 90% of all of it. Starting and joining the
machines costs more than the 110 s it saves.

The machines are not alike. Relative to EPYC 7763, which took 9 of the 36
runs, the same modules took 0.55 to 0.84 of the time on the others. The slowest
machine decides, so the next table draws each machine's CPU from the 36 runs.
It leaves out the first six runs, whose times predict the division of the later
ones, and one run of 264 s.

| Machines | Longest machine, mixed CPUs (s) | 90th percentile (s) | One CPU model (s) |
| ---: | ---: | ---: | ---: |
| 1 | 980 | 1,477 | 980 |
| 2 | 781 | 1,244 | 720 |
| 3 | 636 | 949 | 566 |
| 4 | 576 | 890 | 500 |
| 6 | 494 | 803 | 421 |
| 8 | 448 | 717 | 383 |
| 12 | 418 | 635 | 365 |

## Can products of two machines be put together?

[Run 51732838257](https://github.com/Ming-Research/Whitefoot/actions/runs/51732838257)
built `1c01758fb` twice from the kept build its merge check had used, 605
modules each. One `.olean` differed, that of `Whitefoot.OwnProofs.Common`.
With half of the modules from each machine, Lake then built 292 products
again in 538 s. In
[run 51738127286](https://github.com/Ming-Research/Whitefoot/actions/runs/51738127286)
six compilations of that module on one machine gave two results. With `lean -j1`
six gave one result. The order in which Lean's threads finish shows in the file.

With `weakLeanArgs := #["-j1"]` in the lakefile, which Lake leaves out of its
traces, all products of the machines were identical in both trials below, over six CPU
models, with every module that several machines built compared.

One thread a module does not slow a build. `1c01758fb` took 1,044 s against
1,008 and 1,067 s before on EPYC 7763. Compiled alone on one machine and without the native
libraries Lake loads, eight of ten slow modules took the same time
(`CleanupTransfer` 302 s both ways),
`ViewSources` 53 against 50 s and `ViewShared` 53 to 55 against 41 to 55 s
([run 51741819345](https://github.com/Ming-Research/Whitefoot/actions/runs/51741819345),
stopped after ten).

## Trials on eight machines

Each machine restored the kept build, built its modules and what they import,
and uploaded the new files. A last job restored the same kept build, unpacked
all eight, ran the whole `lake build --wfail` and then the other five stages.

| | [`1c01758fb`](https://github.com/Ming-Research/Whitefoot/actions/runs/51738908403), 600 modules | [the same commit from nothing](https://github.com/Ming-Research/Whitefoot/actions/runs/51741819345), 1,392 modules |
| --- | ---: | ---: |
| Build on one machine (s) | 685 to 1,067 | 1,590 (Xeon 6975P-C) |
| Builds of the eight (s) | 304 to 380 | 535 to 899 |
| Longest of the eight jobs (s) | 447 | 933 |
| Last job (s) | 151 | 172 |
| Of which `lake build --wfail` (s) | 37 | 63 |

Without `-j1` the last build of the first trial took 553 s, for the module above.
The merge check of `1c01758fb` had taken 801 s as one job on a Xeon 6975P-C, one of the
faster models, against about 610 s here with the 10 s division. No EPYC 7763 was among the
eight of the first trial.

An estimate for the 29 runs of the second table: a whole check of
1,121 s (980 s, 30 s for the roots and about 111 s of other steps) becomes about 685 s
(448 s, about 65 s to start and upload, 162 s for the last job and 10 s between
jobs), 39% less. Four machines give 813 s, 27% less. Below a build of about
200 s dividing costs more than it saves.

## Comparison on merged commits

The criterion was fixed in the plan of item 2038 before these runs: at least
four commits that the engine merged, whose build on one machine took at least
600 s; both arms start together from the kept build that the commit's own merge
check restored; the division is merged only if the sum of the times from the
start of the first job to the end of the last Lean job is at least 20% lower
with it. Each arm ran once, with the workflow and scripts of the work's branch.

| Commit | One machine (s) | Eight (s) | Build on one (s) | Builds of the eight (s) | Last build (s) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `d044fed1f` | [2,212](https://github.com/Ming-Research/Whitefoot/actions/runs/51759604929) | [919](https://github.com/Ming-Research/Whitefoot/actions/runs/51759605043) | 2,091 | 374 to 627 | 77 |
| `d3c7ec04c` | [2,061](https://github.com/Ming-Research/Whitefoot/actions/runs/51759604156) | [1,399](https://github.com/Ming-Research/Whitefoot/actions/runs/51759604126) | 1,564 | 425 to 816 | 88 |
| `8d1aee757` | [1,500](https://github.com/Ming-Research/Whitefoot/actions/runs/51759605087) | [1,018](https://github.com/Ming-Research/Whitefoot/actions/runs/51759605130) | 1,391 | 392 to 693 | 87 |
| `f7ebb7c35` | [1,520](https://github.com/Ming-Research/Whitefoot/actions/runs/51770758167) | [887](https://github.com/Ming-Research/Whitefoot/actions/runs/51770758264) | 1,413 | 381 to 564 | 91 |
| Sum | 7,293 | 4,223 | | | |

The sum is 42% lower, so the division passes. GitHub chose the machines, and
the arms did not get the same ones:

| Commit | One machine | The eight | Last job |
| --- | --- | --- | --- |
| `d044fed1f` | EPYC 7763 | 2 EPYC 7763, 2 EPYC 9V74, 2 EPYC 9V45, Xeon 8573C, Xeon 6975P-C | Xeon 6975P-C |
| `d3c7ec04c` | Xeon 6975P-C | EPYC 7763, 2 EPYC 9V74, EPYC 9V45, 4 Xeon 6975P-C | EPYC 9V74 |
| `8d1aee757` | EPYC 9V45 | 2 EPYC 7763, 4 EPYC 9V74, 2 EPYC 9V45 | EPYC 9V74 |
| `f7ebb7c35` | Xeon 6975P-C | 3 EPYC 9V74, 3 Xeon 6975P-C, Xeon 8573C, Xeon 6973P-C | Xeon 6975P-C |

The first commit gains most because its one machine was the slowest model.
Without it the sum is 35% lower. For `d3c7ec04c` the checkout of the first job
took 213 s with the division and 7 s without. One run an arm says nothing of a single
commit's gain.

In each of the four, 1,884 to 2,174 products (`.olean`, `.ilean`, `.c`, `.so`)
were made by several machines, and none had two contents.

Two runs on other commits do not count. `700caefa6` was chosen first, but the
cache no longer had its kept build. Neither had it that of `1c01758fb`, and
[that run](https://github.com/Ming-Research/Whitefoot/actions/runs/51753050269)
divided for one start and built from nothing: the parts did not make 377 of
the 1,400 modules, and the last job built them in 451 s and passed.

## Trials of failures

- [A wrong theorem](https://github.com/Ming-Research/Whitefoot/actions/runs/51759604771)
  in `Fixtures/KernelRfl.lean`: its part and the last job failed, the last
  job's log names the file and line, and the result says that a second run
  would fail too.
- [A part stopped after 4 minutes](https://github.com/Ming-Research/Whitefoot/actions/runs/51764577151),
  and in the same run a part whose download of the Lean installer met a server
  error: the last job built the 150 modules left in 263 s and passed, and the
  check failed. The download is now tried again.
- [A small change](https://github.com/Ming-Research/Whitefoot/actions/runs/51764577730),
  estimated at 129 s: no part started, and one job checked it in 110 s.

## After a part Lean rejects (item 2073)

The engine starts looking for the failing work only when the whole run has
ended. In the two divided merge checks that had a failed part by 2026-12-25,
the last job still ran:

| Run | Parts (s) | First failed part (s) | Last job (s) |
| --- | --- | ---: | ---: |
| 51861500979 | 412 to 638 | 588 | 261 |
| 51863315244 | 430 to 582 | 460 | 265 |

Where Lean rejected the code the run now ends with the parts. Stopping the
other parts too would save the 50 and 122 s between the first failure and the
last part. GitHub's `fail-fast` does that on any failure, so a download or
machine fault would lose what the other parts built. Stopping them only on a
rejection needs the part to cancel the whole run, with a token that may write,
in a job that runs the checked code.

## A module outside the shared library

In [run 51781260619](https://github.com/Ming-Research/Whitefoot/actions/runs/51781260619)
the first machine took 1,060 s to build and the others 324 to 542 s, against an
estimate of 326 s each. The division had given it `RunChecks.Chapter9` and
`RunChecks.Ownership`, which are a library of their own. To build them Lake
first built the whole precompiled library that they import, 812 products
against 166 to 428 on the other machines. The division now leaves to the last job every
module that the three roots of the shared library do not import.

With the same change and the same kept build, the parts then built for 311 to
537 s ([run 51794628289](https://github.com/Ming-Research/Whitefoot/actions/runs/51794628289)),
and the check took 805 s from the start of the first job to the end of the last
Lean job, against 1,482 s before.

## Limits

The build stops at the later of 30 minutes and 300 s past its budget, or at the
deadline its job sets if that is earlier, by minute 50 in a part and 75 in the
last job. The job's limit is set so that a build is not cut before its own stop.
The largest budget cell gives 245 s for each 100 s of the estimate plus 30 s.

- A part of a build from nothing is estimated at about 640 s, so it stops at
  1,942 s; its job may take 60 minutes.
- The last job may have to build everything. At an estimate of 1,590 s, the time
  of the build from nothing above, it stops at 4,269 s; the job may take 90
  minutes.
- With 10 minutes for the choice and 5 for the results, the four jobs may take
  165 minutes one after another. The engine waits 170 for each full workflow.

To keep the wait at 100 minutes, the part and the last job would have had 40 to
50 minutes each. On the slowest CPU models a rebuild of the whole model, then
estimated at 1,133 s, has a budget of 2,850 s
([proof-build-cache.md](proof-build-cache.md)), so it stops only at 3,150 s,
about 52 minutes.

## Room

Files pass between jobs as artifacts, outside the 30 GB of the cache. The eight
uploaded 208 to 260 MB each in the first trial. From 2026-12-23 to 2026-12-25 at most 81
hosted jobs that the engine recorded ran at once, of the 120 allowed.
