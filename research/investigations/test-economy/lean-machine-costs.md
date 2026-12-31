# Where the machine time of the Lean checks goes

For #2320, read on December 31, 2026, after the division by measured speeds
(#2436) and the longer limits (#2378) had merged. The question was how much
machine time a divided Lean build repeats, and which change would save some.

## The load

The engine's records of the fast workflow cover 10.1 hours of that day:

| checks with `proof` | runs | jobs | machine minutes |
| --- | ---: | ---: | ---: |
| one machine, `proof` alone | 157 | 542 | 1,035 |
| one machine, with other checks | 253 | 1,180 | 2,608 |
| divided, `proof` alone | 90 | 1,059 | 7,551 |
| divided, with other checks | 242 | 3,077 | 27,964 |

The parts alone took 31,073 minutes, about 51 machines on the average. Of 200
divided runs of 41 works, each on a commit of its own, 158 had a failed part.
Of the 159 pairs of runs that follow each other in one work, 21 began within 10
minutes, 87 within 30, and 11 began before the parts of the run before had ended.
Those 11 earlier runs took 1,382 of the 20,879 minutes. The records do not say
whether anybody used their results.

## Work that several machines repeat

Lean itself compiles each module once since #2436. Each machine still compiles
and links the C code of the modules it takes. `lean-part-costs.pl` sums the times
Lake prints for that, as elapsed times, over the four processors of every machine
from its first to its last line (`lean-part-costs-2026-12-31.tsv`):

| runs | repeated seconds | of the capacity | median run |
| --- | ---: | ---: | ---: |
| 40 recent divided fast checks | 8,848 | 1.2% | 0.5% |
| 75 formal checks on six or more machines | 89,085 | 3.6% | 0.6% |
| 52998463903, from nothing | 28,771 | 44% | |

(Runs 53035901578 and 53039428391. Some of the formal checks predate #2436.) The
C code of a module changes seldom: a changed proof or an importer rebuilt for it
leaves the `.c` file as it was, and Lake keeps the compiled code. The two fifths
measured in lean-machine-speeds.md are those of a build from nothing, which only
a new toolchain or lakefile asks for. Machines that also exchanged these files
would save about 1% in daily use, so this is not done.

## Other numbers of machines

`lean-replay.pl` takes the seconds of each module from the products of twelve
passed runs, divided by the speed of its machine, and ends them on 3, 4, 6 and 8
equal machines with the workflow's own division. A part spends about 105 s
outside the build. The twelve together:

| machines | ends after, s | against eight | machine time against eight |
| ---: | ---: | ---: | ---: |
| 3 | 13,594 | +101% | -30% |
| 4 | 10,798 | +60% | -25% |
| 6 | 7,977 | +18% | -13% |
| 8 | 6,747 | | |

The machine time counts the 105 s of each part. The decision for eight was taken
on such numbers, and these do not change it. (Run 53039428391.)

## Steadier times to divide by

The kept times of one module differ between builds. With the times of the run
itself, which no record can know, the twelve builds would end after 6,050 s
instead of 6,747 s, 10% sooner. The shortest of the last five records gives
6,613 s (2%), their median 6,691 s (1%). That is not worth keeping several records.

## Machines that take over modules while they build

A machine that has nothing to do could take a module that a slower one has not
begun. That corrects a division made from wrong times or speeds. Speeds are
measured in the run itself since #2436. For wrong times the replay gives an
estimate of the gain: the division that knows the run's own times ends 10% sooner on
equal machines. It is not a strict bound, as the division is not the best one
possible, and it says nothing of a machine whose speed changes during a build. The
build steps of the eight machines took 8,977 s for the longest and 8,444 s on the
mean, summed over the twelve runs, and in nine runs the longest was within 10% of
the mean. Those times include waiting for another machine's modules. Taking over needs a
place where all machines agree, module by module, who builds what, while the
machines share only the run's artifacts. This is not done.

## Compiling the edited modules first

Of 211 divided runs, 82 compiled under 2,400 s of Lean, which one machine does in
ten minutes. In 79 of them a module failed and what imports it was never
compiled. One machine could compile the edited modules before the build is
divided. `lean-first-modules.pl` works out what would be left for 63 runs
(`lean-first-modules-2026-12-31.tsv`): where the edited modules take at most 120 s,
45 runs would do this, 8 would then need one machine instead of eight, and 37
would begin their parts about 114 s later. The machine time saved is 1.1%. In
many of the short runs the module that failed was not an edited one. This is
not done either.

An estimate counts every importer of an edited module. Run 53035972170 was
estimated at about 300 s on each of eight machines and compiled 3 modules in 6 s.

## The fixed cost of a machine

Means of the 318 passed parts of the fast checks sampled:

| step | seconds |
| --- | ---: |
| build | 591.5 |
| restore the kept build | 53.0 |
| install Lean | 14.5 |
| check out | 11.9 |
| take the scripts of the exchange | 9.0 |
| measure the speed | 5.6 |

The scripts are five files of the workflow's own commit, for which the step
fetches that commit whole. Run 53043281671 checked out an older commit, whose
copies of four of the five differ or do not exist, and took the files twice each way:

| fetch | fetching, s | reading, s | together, s |
| --- | ---: | ---: | ---: |
| whole commit | 9.51, 10.70 | 0.01, 0.01 | 9.5, 10.7 |
| `--filter=blob:none` | 0.21, 0.44 | 0.46, 0.87 | 0.7, 1.3 |

With the filter the four files are missing after the fetch and `git show` gets them.

## The jobs around a check on one machine

A check of `proof` alone on one machine took four jobs: the choice of the start
(21 s), the check (363 s), the results and, where a build was kept, the deletion
of older ones. The check waited 12 s for its machine, and from the first job's
creation to the last one's end 436 s passed.

One job for everything would have to bear the name `proof`, and so would the last
job of a divided check, since the first job learns only while it runs whether
the build is divided. The engine sorts the jobs of a run by name and keeps the
first of each name (`Reading::normalised` in wf-agents), so its records would hold
the short first job and lose the result of the last. Two jobs of different
names need no change there. #2320 therefore keeps two jobs: `proof` publishes the
results itself, and the job `results` runs only where it did not.

Both forms were then measured on December 31, 2026, at the same time, on the same
commit (`3abc91d3ee`) and from the same kept build, which had every module (runs
[53049925560](https://github.com/Ming-Research/Whitefoot/actions/runs/53049925560)
and [53049925473](https://github.com/Ming-Research/Whitefoot/actions/runs/53049925473)):

| measured | before | after |
| --- | ---: | ---: |
| jobs that ran | 3 | 2 |
| seconds of these jobs | 200 | 201 |
| from creation to the published result, s | 232 | 220 |
| from creation to the end of the last job, s | 234 | 223 |
| from the end of the check's artifact to `test-results`, s | 9 | 2 |
| step that takes the scripts, s | 9 | 1 |
| build and checks of the model, s | 57 | 76 |

No build was kept there, so the fourth job, the deletion, was skipped in both. One
run of each form cannot tell the total times apart: the check itself differed by
19 s between the two machines. What the form changes is the machine that is no
longer started, the 7 s to the result and the 8 s of the fetch.

The other cases ran as copies of the new workflow in one trial commit:

| case | run | result |
| --- | --- | --- |
| second attempt | [53048552785](https://github.com/Ming-Research/Whitefoot/actions/runs/53048552785) | the second attempt's results are read |
| `static` beside `proof` | [53048552772](https://github.com/Ming-Research/Whitefoot/actions/runs/53048552772) | `results` collects both |
| Lean error, one machine | [53048552832](https://github.com/Ming-Research/Whitefoot/actions/runs/53048552832) | `proof` fails and its results name the error |
| Lean error, divided, older scripts in the checked commit | [53048552762](https://github.com/Ming-Research/Whitefoot/actions/runs/53048552762) | the same; taking the scripts 0 to 2 s |
| failed checkout | [53048552849](https://github.com/Ming-Research/Whitefoot/actions/runs/53048552849) | fails; `results` runs and finds nothing |
| limit of one minute | [53048552826](https://github.com/Ming-Research/Whitefoot/actions/runs/53048552826) | cancelled, not passed; `results` runs |

What these jobs cost over ten hours is an estimate from the engine's records, not a
measurement of the new form. It takes the jobs of `fast.yml` created from 10:30 to
20:36 UTC on December 31, 2026, in the 700 runs with a job `proof`. The table at the
top was read over the same hours to a slightly later end, and so has 742 runs.

| checks with `proof` | runs | jobs | all jobs, min | `proof-start`, min | `results`, jobs and min | deletion, jobs and min |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| one machine, `proof` alone | 154 | 531 | 1,023 | 54.2 | 152, 16.4 | 71, 13.3 |
| one machine, with other checks | 242 | 1,128 | 2,528 | 86.5 | 241, 28.5 | 157, 30.8 |
| divided, `proof` alone | 81 | 949 | 6,637 | 102.4 | 80, 9.7 | 77, 14.5 |
| divided, with other checks | 223 | 2,818 | 26,219 | 199.6 | 216, 27.8 | 214, 41.8 |
| together | 700 | 5,426 | 36,407 | | | |

- Two jobs, the form chosen: the `results` jobs of the checks of `proof` alone and the
  deletion jobs of the checks on one machine go. Those are 460 jobs and 70 minutes,
  0.19% of the machine time. The sweep on main and the upload in `proof` take a
  little of it back.
- One job for the choice and the check would also save `proof-start` in the 396 checks
  on one machine: 396 jobs and 141 minutes, 0.39%. That is an upper bound, since the
  choice itself would still have to be made. Each check would also be spared the wait
  of about 12 s for the second machine.

A skipped job whose name is an expression is listed with the expression as its
name (run 53041002556).

## Finding the commits of kept builds

The deletion of superseded builds ran in the check that kept the new one, and so
knew its commit. A deletion for several checks at once has to find the commit of
an entry by its `proof/` tree. The engine deletes the branch of a request after it
has read the run. In run 53043642984 a dry run looked for the 48 fast entries
(105 GB) among the commits of all remote branches: 34 were there, 2 had the sources
of a commit of main and 12 had no commit on a branch. The clone held commits
for 9 of the 12: seven on the branch of a work, not yet pushed, and two
on the branch of an earlier request. Later the same afternoon run 53043923232
found all of the seven on a remote branch. Of 52 commits that fast runs had checked
over the eight hours before, all were on one (run 53043281671). So a commit
is out of reach for a while, until its work's next request pushes it again. By
the rule of that deletion, one of the 48 entries was superseded. Whether GitHub
gives a commit that no branch holds by its id was not seen: none was left to try.

After a divided check, whose machines keep a build together, a job still deletes the
builds it supersedes. For the others the workflow of each push to main looks through
the whole cache (`proof-sources.pl sweep`). It takes the newest commit of a work with
the sources of an entry, since a newer trial merge can have them too. An entry whose
commit no branch holds stays until a later sweep finds it. Run
[53049925545](https://github.com/Ming-Research/Whitefoot/actions/runs/53049925545)
swept the real cache with a token that only reads, in 2.5 s: of 45 entries 1 had
sources of main and 9 no commit on a branch, and it asked to delete one.

## The longest chain of imports and `FlowRows`

`Whitefoot.ConcurrencyProof.FlowRows` was a candidate for a split, as one of the longest
modules. The chain was computed with the script and the module times of #2434, which
shortens the longest chain and had not merged:

| sources | module times | longest chain, s | with `FlowRows` taking 1 s |
| --- | --- | ---: | ---: |
| with #2434 | both records | 552.7 | 552.7 |
| without #2434 | first record | 727.1 | 727.1 |
| without #2434 | second record, loaded machines | 1,266.7 | 1,073.5 |

With #2434 the longest chain through `FlowRows` has 549.3 s, and another of 552.7 s
does not pass through it. So no split of this module, however good, shortens the
build by its chain, and none is made. Only the times of loaded machines, without
#2434, say otherwise.

## To repeat it

The workflows that ran the scripts are `.github/workflows/tmp-lean-native.yml` at
`7691d1e6cf`, `d862141a0a`, `c3b502394b`, `e562b95873`, `255274dad2`, `d1df7d1675`,
`603e26e246` and `cdf6ec94a7`. The trials of the new form are the workflows
`tmp-*.yml` of `7b04ab3a4e` and `fa0856f230`.
