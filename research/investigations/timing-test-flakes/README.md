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
