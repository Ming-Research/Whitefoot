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

`probe.py` and `under-load.py` are in commit 44009dd53f, `broken.py` in
21b05ce505.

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

### Results of the larger sample (2026-12-31)

Run [53043167942](https://github.com/Ming-Research/Whitefoot/actions/runs/53043167942)
on 21b05ce505, ten runners of four models with 4 processors. The table leaves
out the read witness, which only measures a longer wait. Largest lateness in
ms, both sanitizers, and runs over 44 ms:

| Beside | Runs of the nine other cells | Largest | Over 44 |
|---|---:|---:|---:|
| nothing | 119,187 | 12 | 0 |
| the sanitized corpus programs | 137,475 | 26 | 0 |
| 12 busy loops | 13,302 | 68 | 2 |

Beside 12 loops, five more runs of the held-statement witness ended with 251:
its computing statement had not begun within 50 ms, so they measured nothing.
In both late runs the threads repeatedly waited 3 to 21 ms for a processor.
The timing tests take 31 s (asan) and 40 s (tsan) one at a time.

On a runtime that never hands a role over, every run of the changed ready
witness failed at one and two drivers under both sanitizers (160 of 160). The
present one missed the fault in 16 of 40 tsan runs at two drivers, the runs in
which nothing had to be handed over. The job then hung on the runtime without
a monitor, because this script, unlike the tests, had no time limit.

### Where the two failures ran

No GitHub run of `sanitizers.yml` on c0d9bfab3f or 771166b354 failed. The
engine's records show the batch's Linux checks of both commits on the build
machine (`.github/direct-check`), and the failing check of c0d9bfab3f took
841 s against 374 s for the later passing check of 771166b354. That machine
runs the test jobs in slots of four processors while the Lean proofs use every
processor at nice 10, so its load is not the hosted runners'.

## A verdict that subtracts the host's part

`judge.py` gives the runtime's report the time the program's threads waited
for a processor and judges lateness less that time; 250, which stands for any
longer time, is never reduced. Accept it if no run of the runtime as it is
fails beside any load, and every fault that a witness notices alone still
fails there under the new verdict. Otherwise reject it. The witness these
runs call `ready-meeting.wf` is now the test program
`ready_beside_computations.wf`.

### Results (2026-12-31)

Run [53051717229](https://github.com/Ming-Research/Whitefoot/actions/runs/53051717229)
on adbd67ea44, seven hosted runners with 4 processors. The runtime as it is,
ten cells, both sanitizers, three runners:

| Beside | Runs | Over the limit | Of these the host's | Failing |
|---|---:|---:|---:|---:|
| nothing | 42,340 | 0 | 0 | 0 |
| 12 busy loops | 14,475 | 1 | 1 | 0 |
| 32 busy loops at nice 10 | 22,830 | 0 | 0 | 0 |

The late run was 67 ms late and its threads had waited 1,037 ms in all. One
more run ended with 251. Alone, the threads waited at most 27 ms a run.

Broken runtimes alone, 30 runs a cell and sanitizer (10 where every run hung):

| Fault | Cells that notice it | Failing |
|---|---|---|
| no handoff | changed ready 1 and 2, read | every run |
| no monitor | lone at one driver (hangs), changed ready 1 and 2, map 1, read | every run |
| nothing served after a yield | lone at one driver (132 to 133 ms), map 1 (88 to 90 ms) | every run |
| nothing served at takeover | none, also in 240 s a load and sanitizer | none |

The last fault needs a race these witnesses do not force; its own C tests in
`driver_service_test.c` guard it. The verdict meets its criterion.

Its limit: the time waited is that of the whole run and of all threads, more
than what delayed the measured step. Beside 12 or 32 loops the fault after a
yield made the lone witness late by 45 to 134 ms in some cells, and every one
of those runs was the host's by this count. A run excused so must therefore not count toward
the runs a case needs. Faults that hold a context until the computation ends
read as 250 and failed beside every load.

`map 1` had no run over 44 ms beside 12 loops (0 of 1,447). Before the change
of 2e596db296 it had 7 to 13 of 600
(`../../experiments/map-bounded-wait-yield/README.md`).

The 46 ms run itself stays without a measured cause: it was not traced, and no
run here repeats it on the build machine. The new report line would tell.

## The changed tests (2026-12-31)

A temporary workflow ran the changed witnesses and verdict on hosted runners
with 4 processors; `final.py`, `trials.py` and `break.py` are its scripts.
`trials.py` ran in run
[53060152768](https://github.com/Ming-Research/Whitefoot/actions/runs/53060152768)
on 3f908d7504, the repetitions in
[53067861082](https://github.com/Ming-Research/Whitefoot/actions/runs/53067861082)
on c0bb867dea, and the rest in
[53064959576](https://github.com/Ming-Research/Whitefoot/actions/runs/53064959576)
on a1d54b09e0. The temporary workflow is in those commits.

- Ready witness at two drivers, 200 runs under each sanitizer, idle and beside
  8 busy loops: all 800 made a role handoff, at most 24 ms, none excused.
- Runtime with no handoff, whole `programs` part under each sanitizer: the
  ready and read cases fail with 250.
- No monitor: the sleeping reader, ready, read and map statement cases fail in
  both parts.
- Nothing served after a yield: the sleeping reader fails under asan (140 ms)
  and the map statements under tsan (96 ms). Under tsan the sleeping reader
  passed on this broken runtime, its late runs of 47 to 151 ms excused by
  waits of 136 to 205 ms: the price of a bound taken over the whole run.
- The runtime as it is, the `busy_driver` tests and the sleeping reader beside
  12 busy loops: 20 of 20 repetitions under each sanitizer.
- One processor, asan, busy loops: 20 runs over 44 ms, every one with a wait
  above zero (254 to 801 ms); all late by the limit alone, none by the verdict.
- Every wrong variant of the verdict, of the harness's input delay and of the
  runtime's report line fails a test.

Two faults found on the way. Repetitions on a1d54b09e0 passed 16 (asan) and 15
(tsan) of 20: the read case failed, with no message in the log, while the
`waited` line was printed only beside driver lines, which a one-driver run
with no event lacks; with the line printed on every reporting run they passed
20 of 20. An earlier count of the ready witness built the old program, since
the new one had been written where nothing reads it.

The build machine was not tried. A batch's reply repeats each ` is skipped: `
line of a passing job, which shows how often runs are excused there.
