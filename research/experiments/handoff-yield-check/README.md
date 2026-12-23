# Handoff and yield-check measurements

Serves item #159, which measures how long a context waits beside long
computations and compares it with the current runtime. The measurement
`handoff-latency` of `wf-agents.toml` (`measure/handoff-latency`) runs it on
the NUC, with three sides (the base commit, a second checkout of it and the
commit measured), each side building the witness programs of its own commit
with its own compiler. Its results are reported, not judged.

Pieces and what each reports:

- `ready-1`, `ready-2`: the time in milliseconds from letting a guard go to the
  waiting context's first step
  (`tests/programs/ready_beside_computations.wf`), at one and two drivers. A
  call makes 64 attempts (`ready-2`: until 64 show a reassignment, at most
  128) and stops early once 8 attempts took more than 3 ms.
- `poll-ring-1`, `poll-noring-1`, `poll-ring-2`: the largest lateness in
  milliseconds of sixteen 1 ms sleeps and a read, beside a context looping on
  atomic statements (`tests/programs/lone_timer_writer.wf`), 64 runs.
- `turn-1`: the wall time in milliseconds of a context polling an object until
  a context it started writes it (`tests/programs/poll_contexts.wf`), 64 runs.
- `own-c1`, `own-c2`, `take-c1`, `take-c2`: nanoseconds per uncontended atomic
  statement (`research/experiments/shared-take-overhead/`), on one and two
  CPUs, three seconds a run. The candidate side also records the C reference
  `c_reference.c` (the same work with a plain counter and with a spin lock),
  six runs each, in the published details.
- `firn-counts`: the scheduler's yield requests and reassignments of the pinned
  Firn server over one `SET` run at pipeline depth 16. A runtime whose report
  has no `yield_requests` counter reads 0 yield requests.

`latency.py` runs one piece of the first four groups in one side; the script
runs `firn-counts` itself.
