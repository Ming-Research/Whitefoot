# The Lean rebuild estimated before a check

For #2423, on December 31, 2026. `estimate` of `.github/proof-sources.pl` says,
before a check is sent, which kept build the check would start from and how many
modules it would build again. The header of the script has its request, answer
and codes. The question here was whether the answer agrees with what CI then
does. It would have failed on a start other than CI's, or on a module built
that the answer did not count.

## The same choice as `select` and `share`

A runner saved one list of the kept builds and one file of module timings, and
ran `estimate` and main's own `select` and `share` on both
([run 53041596067](https://github.com/Ming-Research/Whitefoot/actions/runs/53041596067),
nine commits, each as a fast and as a formal check). The keys, their order, the
seconds of work and the number of machines were equal in all 18 cases:

| start | cases | modules to rebuild |
| --- | ---: | --- |
| a passed build of the same sources | 4 | 0 |
| a failed build | 3 | 12, 178, 1,909 |
| a passed build of other sources | 11 | 49 to 4,057 |

Three more cases agreed in
[run 53047347947](https://github.com/Ming-Research/Whitefoot/actions/runs/53047347947).

## Finished runs

The logs of a run hold the ranked keys (at most ten), the key restored and each
module Lake built. A request made from the keys of the log was given to
`estimate`. It holds only the candidates the log lists and no timings of that
day, so these cases compare modules and no seconds. The list of 257 finished
runs gave 170 with a choice and a build, 19:50 to 22:07 UTC
([rows](lean-rebuild-estimate-2026-12-31.tsv), from
[run 53049099567](https://github.com/Ming-Research/Whitefoot/actions/runs/53049099567)):

- `modules.rebuild` was the number `select` had printed in all 170.
- 77 started from a failed build, and 96 built 24 modules or more.
- All 170 restored the first choice. No run among the 257 searched restored
  another, so the loss of the first choice is shown by a test only.
- No module was built that `modules.rebuild` or `uncounted` had not counted,
  compared by name.

Where fewer were built than counted:

| runs | all counted were built | the others |
| --- | ---: | --- |
| 75 passed | 60 | 15 left 3 to 2,992 modules as they were |
| 94 failed | | each names a failed module. In 68 it and what depends on it are all that is missing |
| 1 cancelled | | 1,163 modules not reached |

- **A product that stays the same.** Lake builds what imports a module only if
  the module's product changed. No module left in a passed run had a changed
  source. Run 53035972170 counted 260 modules and built 12.
- **A module that fails.** Its importers are not built. A warning fails a module
  too, since the build runs with `--wfail`.
- **The last job.** After a failed part it builds nothing. In 8 of the other 26
  failed runs only a root of the library or a program is missing, which no part
  builds. In 4 of them the root's source had changed.
- In the last 18 failed runs, 1 to 1,508 modules with unchanged sources are
  missing that do not depend on a failed one. The logs do not tell whether their
  imports came out the same or Lake had not reached them.

So `modules.rebuild` with `uncounted` was an upper bound in these runs, and the
code `importers_may_stay` says so. A key of a failed build without roots can hide
more. 3 of the runs had one, and none built more than was counted.

## What CI's choice does not count

In 31 runs Lake built up to 5 modules more than `select` counts. A module
outside the shared precompiled library that imports any of it (`Runs`, `Syntax`,
`Theorems`, `StandardAxioms`, two of `RunChecks`) loads the whole library's
compiled code, so any change of the library makes it again. `select` counts only
those that import the changed module. Run 53040684151 counted 3 and built 8. The
first version of the estimate missed them as well. `uncounted` now holds them,
with the code `shared_library`. The choice itself is unchanged.

Readers of the files in `proof/fixture-inputs` are the other modules it does not
count (`fixture_inputs`). A line added to that list or taken from it makes the
module it names again too, with every file and source as it was. No compared run
showed this. Commit `9b727a8dcc` adds only the line of `JoinMeasures`: from its
parent's build, `rebuild` is 0 and `uncounted` 8.

## Two small checks sent for this

The lists were read as the checks began (run 53047347947). Both started from the
kept build of main's `f1771dda19`, the first choice of the estimate.

| change | counted | by `proof-check.sh` | built | estimated, one machine | build stage |
| --- | --- | ---: | ---: | ---: | ---: |
| a comment in `CallProof/Dedup.lean` ([53047344541](https://github.com/Ming-Research/Whitefoot/actions/runs/53047344541)) | 4, and 4 uncounted | 4 | 1 | 59.7 s | 24.8 s |
| a newline in `tests/conformance/JoinMeasures.txt` ([53047348367](https://github.com/Ming-Research/Whitefoot/actions/runs/53047348367)) | 0, and 8 uncounted | 3 | 1 | 0 s | 28.3 s |

Neither edit changed the product of the module that was built, so nothing that
imports it was. The second check is one that CI's choice calls complete. The
build stage includes Lake's own start and its look at every module, which the
estimate leaves out.

An earlier pair of the same edits lay by mistake on a commit of main whose build
was not kept yet. They became two wide builds: 3,318 modules counted and one
uncounted, 3,319 built. The estimate for eight equal machines was 927 s, and the
slowest machine built for 1,053 s
([53042479669](https://github.com/Ming-Research/Whitefoot/actions/runs/53042479669))
and 974 s
([53042482730](https://github.com/Ming-Research/Whitefoot/actions/runs/53042482730)).

## Cache changes

They are no error of the estimate, whose answer is of the list it was given.
Between the lists of the two snapshot runs, about 45 minutes apart, the builds of
`proof.yml` went from 9 to 8 and those of `fast.yml` from 47 to 49. No compared
run met a start that had gone.

## Limits

All runs are of one afternoon and one toolchain. Seconds were compared for four
checks only. The queue, the set-up, the restore, linking and the later stages are
not estimated.

## To repeat it

The workflow `tmp-lean-estimate.yml` with its script is at `d3ef5eeafa` (the
snapshot) and `53a0ead32a` (the finished runs). For one check, save the request
and run `perl DIR/proof-sources.pl estimate REQUEST`, as the script's header
says.
