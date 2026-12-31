# Timing tests that fail now and then under the sanitizers

Question: why did `a_periodic_sleeping_reader_progresses_beside_one_busy_writer`
(asan, adapter route, one driver, 46 ms against 44) and
`a_ready_context_starts_beside_computations_on_every_driver` (tsan, two
drivers, 58 of 128 runs placed, 64 needed) fail on code that did not change
them?

`probe.py` repeats the witness programs, and variants of them, on a hosted
runner under each sanitizer, idle and beside busy loops:

- the sleeping reader with only its sleeps measured and with only its read
  measured, to tell the runtime's timers from the read, whose duration also
  holds the delay of the test process that writes the byte;
- the ready witness as it is, and a variant in which the context that lets the
  waiter go first sees, without reaching a wait, that the other computing
  context computes. If placement by idle drivers explains the missed quota,
  the variant places every run.

Exploratory: it looks for the cause and accepts no change by itself.

## Results (2026-12-31, hosted `ubuntu-24.04`, 4 processors)

`probe.py`, 200 runs a cell, run
[53035046508](https://github.com/Ming-Research/Whitefoot/actions/runs/53035046508)
on 9cc60bc54b (Xeon 6973P-C). Runs of the ready witness at two drivers that
made a role handoff, idle / 4 / 8 busy loops:

| Witness | asan | tsan |
|---|---|---|
| as it is | 200 / 190 / 191 of 200 | 108 / 131 / 136 of 200 |
| the two computing contexts meet before the waiter is let go | 200 / 200 / 200 | 200 / 200 / 200 |

No run of either exceeded 44 ms. The quota therefore fails under tsan because
an idle driver often takes the waiter or a computing context first: the
witness lets the waiter go once both computing contexts have run, not while
both compute.

No run of the sleeping reader, or of its sleeps or read alone, exceeded 19 ms.

`under-load.py`, run
[53039655196](https://github.com/Ming-Research/Whitefoot/actions/runs/53039655196)
on d49e8074dd (Xeon 8573C), asan: 1,124 runs a cell beside three rounds of the
sanitized corpus programs, at most 18 ms; 84 runs a cell beside 24 busy loops,
at most 23 ms. The 46 ms run was not reproduced, so its cause is not
established.

The temporary workflow that ran both scripts is in commits 36cf3908e8 and
d49e8074dd.

## A larger sample, with attribution

`attribute.py` repeats the witnesses on ten hosted runners, five a sanitizer,
beside the sanitized corpus programs (25 minutes), alone (15) and beside 12
busy loops (5). It records waits for a processor, long sleeps and timer gaps
of the virtual processors. `under-load.py` counted a preempted thread as
waiting only when the kernel gave its state as 0; kernels that mark
preemption with 0x100 were missed, so its records of waits are incomplete.

A late run is the host's when the waits for a processor and the processor
gaps on its threads, overlaps counted once, make up the time over 44 ms. It is
the runtime's when they do not. If late runs occur beside the corpus and are
the host's, none may occur alone: otherwise competition from the corpus is not
their only cause.

`broken.py` runs the witnesses on a runtime that never hands a role over, one
that also never asks for a yield, and one that serves nothing after a yield.
A witness, as it is or changed, is kept only if it notices the faults it
covers; `ready-meeting.wf` is the variant that places every run.
