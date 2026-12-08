# Measurements on the NUC that no other job disturbs

Question: what put a second job on the NUC while the engine measured there, and what keeps a measurement's scratch
directory and readings from another job's?

Rule to reject: the scratch directory of a measurement job is named by its runner and removed, at the job's start, only
under that name (`whitefoot-measure-<runner>` in `.github/workflows/measure.yml`). It is rejected if the first engine
measurement after the change fails in its prepare step, or if a hosted run of the step's text under one runner name
deletes the directory of another runner or of the old form (`tmp-measure-scratch`, run on this branch).

## The failure of W787's compute-regression (run 47972635669)

Read from the public run records (2026-12-08, UTC):

| Run | Runner | Step | Start | End |
| --- | --- | --- | --- | --- |
| 47972635669 (W787, compute-regression, slice 2, rounds from 7) | `nuc-2` | Prepare the measurement | 02:39:59 | 02:41:55 |
| 47972635669 | `nuc-2` | Time the measurement | 02:41:55 | 02:41:55, failed |
| 47972831612 (`tmp-measure-728`, a push of the work branch of item 728) | `nuc` | Make the checkouts of the base, the twin and the controls, and the scratch directory | 02:41:26 | 02:41:42 |

The step of `tmp-measure-728` removed every `/dev/shm/wf-agents-measure-*` (the loop the file copied from
`measure.yml`, git `3c6b36e31`). The scratch directory of W787's job, `wf-agents-measure-47972635669-1`, was made in the
step that ended at 02:39:59 and was in use until its timing step, which began at 02:41:55 and failed in the same second;
the removing step ran from 02:41:26 to 02:41:42, between the two. The directory and the failure agree in time and in path;
the failure was not reproduced on the machine.

The loop in `measure.yml` assumed that nothing else ran on the machine ("the engine runs one measurement at a time ...
so none is in use"). Two runners, `nuc` and `nuc-2`, carry the label `nuc`, so any job that asks for `[self-hosted, nuc]`
is placed on one of them whatever started it.

## What can run on the NUC

Read from the workflow files of the organization's repositories on their main branches and from the git history:

- Dispatched by the engine with the machine as an input: Whitefoot `measure.yml`, wf-agents `measure.yml` (the
  measurement `rust-build` is declared on `nuc` alone in its `wf-agents.toml`) and wf-agents `fast.yml` (declared on
  `14900k` only), and Firn-wf `redis-bench-measure.yml` (the runner defaults to `nuc`).
- Started by a push, with the label written in the file: a temporary workflow of a work branch. `tmp-measure-728.yml` is
  one (`runs-on: [self-hosted, nuc]`).

Two layers keep other jobs off. `.github/check-measure-declaration.py`, which `make static` runs, fails any workflow of
this repository whose `runs-on` or `runner` value names a machine a measurement declares; `tmp-measure-728.yml` would have
failed it. It finds the file when the check runs, after a push has already started the temporary workflow, and it reads
only this repository. A runner group that admits only the measurement workflows, on main, stops the job before it starts
and covers every repository of the organization. The owner makes the group in the organization's settings (Actions, Runner
groups): the repositories Whitefoot, Firn-wf and wf-agents; "Selected workflows" with
`Ming-Research/Whitefoot/.github/workflows/measure.yml@refs/heads/main`,
`Ming-Research/wf-agents/.github/workflows/measure.yml@refs/heads/main` and
`Ming-Research/Firn-wf/.github/workflows/redis-bench-measure.yml@refs/heads/main`; then `nuc` and `nuc-2` move into the
group. A runner group needs a plan that allows custom groups, which the repository does not show.

## How a measurement recognises a directory nothing uses

A runner runs one job at a time, so a directory made under this runner's own name before the job began belongs to a job
that has ended. The step now removes exactly `$SCRATCH_ROOT/whitefoot-measure-$RUNNER_NAME` and makes it again. The name
differs from the engine copy's `wf-agents-measure-*`, so the engine copy's loop, which also runs on the NUC, does not match
it. Directories of the old form that earlier runs left are removed by that loop on its next run.

Other ways, and why not:

- A lock held by a background process for the job's length, tested by `flock` at cleanup: it needs `flock` on the machine,
  a new script and test, and a process that outlives its Actions step, which could not be tried before the merge; after a
  killed job the orphaned holder would keep the directory for as long as it sleeps.
- Asking the GitHub API whether the run in a directory's name is still running: run ids are per repository, and runs of
  other repositories (Firn-wf) share the machine.
- Removing by age: a measurement may run up to 60 minutes, so a live directory can look old.
- Looking for processes by name: nothing runs between two steps of a job.

## W788's compare-firn failure (run 47966833354)

The run began at 01:57:17 and ended at 02:04:24. Its step "Time the measurement" ran 02:03:56 to 02:04:19, 23 seconds;
`measure/compare-firn` waits at most 400 times 0.05 s for the server to answer. The runs the public API lists for the
window 01:30 to 02:10 are 142 of Whitefoot and 35 of wf-agents, and none of Firn-wf, Halo-wf, Snowghost-wf and
Whitefoot-kit. Of those, the ones that overlap the failed step are `fast` and `ci` on `14900k`, hosted gate, I/O-host,
sanitizer, proof and design-readiness runs, `fast-state`, and W788's own measurement; the engine's own record of its
holds of the NUC shows no overlap either. Not read: Design-skill and wf-board (the API's rate limit stopped the read), and
the `runner_name` of each Whitefoot job in the window. So there is no sign of a job that ran beside it; that does not
prove there was none.

The candidate of that run (git `d6d19c877`) changed `measure/compare-firn` to build the pinned `firn-test` of Firn-wf
through `.github/measure-firn.py source firn-test`, and left the server's start as `"$image" "$port" 0 - 0`, the arguments
of the `apps/firn` it replaced. Whether `firn-test` takes them is a guess; confirm from the run's log, which needs a
login, or by starting the pinned `firn-test` with those arguments. The cause stays unconfirmed here and is reported as an
observation for item 788.
