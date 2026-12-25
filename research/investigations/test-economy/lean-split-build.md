# Can the Lean build before a merge run on several machines? (2026-12-25, item 2038)

The build stage of `proof.yml` averaged 1,002 s over 92 restored builds from
2026-12-23 to 2026-12-25 (the engine's `timed_steps`). This record asks how to
divide it over GitHub's standard four-processor machines. It is exploratory:
no criterion was written before the readings.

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

## Room

Files pass between jobs as artifacts, outside the 30 GB of the cache. The eight
uploaded 208 to 260 MB each in the first trial. From 2026-12-23 to 2026-12-25 at most 81
hosted jobs that the engine recorded ran at once, of the 120 allowed.
