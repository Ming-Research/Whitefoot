# Why the macOS gate failed (item #2062)

Gate run 51782249534 (main 29c850000, `macos=true`) failed on macOS in three
groups. The numbers below were measured on GitHub's `macos-15` runner
(3 virtual CPUs, Apple M1) by temporary workflows of this work, on 2026-12-25.
Lateness is in milliseconds.

## Unit group: the job's time limit

The job was cancelled at the 15-minute limit of `gate.yml`, after building for
about 700 s and finishing 1260 of 5200 tests. Run 51800384430, with ThinLTO
off, built in 546 s and ran all tests in 637 s; one test failed
(`draft-snapshot-neg-shared.wf` needs the Linux snapshot exporter).

## The lone timer writer: two assumptions about the host's waits

A C probe (run 51806510679), 400 waits each, beside one spinning thread,
default scheduling class, median lateness:

| wait by | 1 ms | 20 ms |
| --- | --- | --- |
| `pthread_cond_timedwait_relative_np` | 4.0 | 45 |
| `nanosleep` | 4.0 | 53 |
| `kevent` with `NOTE_CRITICAL` | 0.04 | 0.10 |

The test's harness sleeps 20 ms before it sends the byte, and the program
counts that sleep's overrun as its own lateness. With a Python harness that
copies the test (run 51806510679, 100 runs), the harness's own sleep was late
by a median of 49 to 93 and the program reported 48 to 83; the program's
sixteen sleeps alone were late by a median of 24, at most 26.

With the harness spinning for the 20 ms instead (run 51808504593, 400 runs a
row):

| programs at once | drivers | median | p99 | max | over 44 |
| --- | --- | --- | --- | --- | --- |
| 1 | 1 | 17 | 54 | 91 | 7 |
| 1 | 2 | 21 | 40 | 104 | 3 |
| 3 | 1 | 20 | 33 | 50 | 2 |
| 3 | 2 | 19 | 34 | 41 | 0 |
| 8 | 1 | 41 | 123 | 161 | 167 |
| 8 | 2 | 44 | 113 | 130 | 190 |

So a precise harness is not enough for the 44 ms limit: the host's own waits
exceed it in up to 2 runs in 100 even alone.

On macOS the runtime has one driver and no kernel ring whatever `WF_DRIVERS`
and `WF_IO_NO_NATIVE_RING` say (`wf_driver_select_count` in
`compiler/src/backend/completion/bridge.c`), so the two "drivers" rows of each
load above are repeated measurements of one configuration, and the test's three
configurations are one there.
