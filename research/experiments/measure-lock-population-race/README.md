# The measurement lock's drain check on hosted runners

Item 1606. `ci/measure-lock.py` releases the host lock only after the scope's
`cgroup.events` reads `populated 0` or the scope is gone from its verified
parent. `.github/test-measure-lock.py` failed intermittently on GitHub's
hosted runners with exit 75 and `recorded scope still has live processes`.

## Question

Does the scope still read as populated for a moment after its only process
exited and was reaped, and does re-reading the same evidence for a bounded time
remove the failure without keeping a lock that has a live writer?

## Which failures this explains

Checked with `git merge-base --is-ancestor a87fa6c5323a <commit>`:

- O5306 (commit 2c7104a69) contains the ENODEV fix of item 1570 and failed with
  `recorded scope still has live processes`. The populated-1 read below
  explains it.
- O5212 (4f15ff778) and O5230 (497e4866d) do not contain that fix. Their
  `[Errno 19] No such device` is the defect item 1570 already handled. The
  ENODEV-while-listed read below was seen on the current guard, not on those
  two failures.

## Readings (hosted ubuntu-24.04, systemd 255, kernel 7.0 azure/aws, 4 CPUs)

`probe.py` mirrors the guard's inspection of a scope after its process exits.
Run 50621569816, 90 s per case:

| case | exits | first read still `populated 1` | ENODEV, scope still listed |
| --- | --- | --- | --- |
| no load, after the pidfd is readable | 4677 | 1 (gone within 1.1 ms) | 0 |
| no load, after `wait()` | 4623 | 0 | 0 |
| 4 busy processes, after the pidfd | 2354 | 3 (longest 3.9 ms) | 0 |
| 4 busy processes, after `wait()` | 2495 | 1 (within 1.1 ms) | 2 (within 1.1 ms) |

So a reaped process can still count as populated for about a millisecond. The
kernel mechanism is a guess; the reading is measured.

Reproduction on the guard before the change: the three failing tests in a
loop under four busy processes (run 50621569816), 1 failure in 81 iterations,
`test_completed_work_keeps_status_during_release_contention`, with the message
of O5306.

## Stress: the guard's `run` on `true` under load

`stress.py` loops `run` on `true` for 480 s in a job with four busy processes
and counts what `drained` met. Run 50624236729, four jobs per guard:

| guard | iterations | refusals | transient reads absorbed | longest absorbed wait |
| --- | --- | --- | --- | --- |
| fixed (a re-read for up to 1 s) | 5483, 6601, 5734, 7275 (25093) | 0 | 6, 3, 7, 5 (21) | 10.2 ms |
| before (`a87fa6c5323a`) | 5189, 5376, 6312, 6647 | 1 in each job | 0 | |

A refusal keeps the lock, and one process owns it, so the later iterations of
a "before" job all report a bad status (3272 to 5939 of them). That follows
from one process looping and is not a second failure mode.

Mutation check for the new test of non-transient failures: a guard that
re-reads every `Refusal` and `OSError` fails
`test_non_transient_failures_are_not_reread` (5.0 s against the bound of 1 s)
in run 50624233885.
