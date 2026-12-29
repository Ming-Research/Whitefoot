# Where does the map sleeper spend the time after its deadline?

The one-driver program in tests/programs/sleeper_beside_map_statements.wf
queues four short-statement loops beside a sleeper. It reports whole ms
from the deadline to its clock read. A status above 44 fails the test.
The earlier [map experiment](../map-bounded-wait-yield/README.md) found a
tail under 12 busy processes even after removing the mover's yield.

Compare the same traced executable on one hosted Linux runner, first alone,
then with 12 busy processes. Alternate allowing the busy processes all CPUs
and confining them to the first half, leaving the witness free on all CPUs
in both arms. This removes competition on half the CPUs without ending
the load. Start with 20 solo launches and stop after three shared-arm
overruns or 300 pairs. Check the trace of each overrun against the status.
Use monotonic time, thread CPU time and Linux schedstat runnable delay
at monitor scans, requests, transfers, context entries and returns, timer
expiry and the sleeper's clock read. Compare deltas on the same thread,
counting overlapping intervals only once. A gap without CPU time alone
cannot distinguish a blocked thread from a runnable one.

Attribute a reproduced tail to CPU competition only if runnable delays
on the path to the clock read account for the excess, and removing
competition removes both those delays and the overruns. Reject that
explanation for a long uninterrupted runtime operation or a stall without
corresponding scheduling delay. With no reproduction or ambiguous delays
the result is inconclusive. A loaded reproduction alone cannot identify
the cause of an earlier untraced failure.

## First comparison

[Run 52523799851](https://github.com/Ming-Research/Whitefoot/actions/runs/52523799851/job/162499613031),
6d0ab0fc68, ubuntu-24.04, four CPUs, AMD EPYC 9V74. The trace used
the same sample as the sleeper's clock read and checked every exit code.

| Arm | Runs | Middle ms | Max ms | Above 44 |
| --- | ---: | ---: | ---: | ---: |
| Solo | 20 | 7 | 8 | 0 |
| Shared | 300 | 7 | 52 | 1 |
| Free | 300 | 7 | 17 | 0 |

In shared launch 109 the monitor transferred the role at +1.661, +13.655
and +26.729 ms. The replacements started other contexts at +1.677,
+16.654 and +27.661. Only the next return with the role retained expired
the timer at +37.664. The sleeper read at +52.939. Across those transfers
the reported runnable delays stayed at 38, 1620 and 1103 microseconds
on the monitor and the two executors respectively. Thus the scheduling
criterion failed. The CPU clocks show gaps but cannot explain them alone.
The first solo trace also shows that expiry and resumption are distinct:
expiry at +1.636, then three other runs, then the read at +8.057 ms.

## Does repeated takeover defer timer service?

In compiler/src/backend/completion/bridge.c, wf_context_run reaps on
a retained fairness return. On displacement the context goes to ingress.
The replacement enters wf_context_drive with no such reap, so a nonempty
queue can defer expiry to the periodic reap at 64 resumptions.

Force the observed race on the same one-driver program without busy
processes. Pause each fairness return just before reclaiming service until
the monitor has transferred the role, starting when a sleep is pending and
ending at expiry. Compare the same executable with and without one reap
after acquiring each reservation, three pairs. Reject this explanation
if takeovers do not postpone expiry across multiple runs, if the original
does not exceed 44 ms, or if the change fails to expire at the first
takeover after the deadline and bring the read within 44 ms. This tests
sufficiency of the schedule, not how often a host produces it.

[Run 52524572088](https://github.com/Ming-Research/Whitefoot/actions/runs/52524572088/job/162502261723),
2639a2631d, ubuntu-24.04, four CPUs, AMD EPYC 7763. Times are ms
after the deadline. Each pair ran the original path first.

| Pair | Original expiry | Original read | With reap, first takeover | With reap, expiry | With reap, read |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 147.932 | 156.533 | 2.271 | 2.280 | 8.760 |
| 2 | 152.788 | 161.386 | 1.692 | 1.700 | 8.159 |
| 3 | 148.396 | 156.995 | 2.138 | 2.145 | 8.607 |

All three controls crossed multiple takeovers after the deadline. All
three changed runs expired the timer on the first such takeover. The
experiment stopped forcing transfers at expiry in both arms. It isolates
the delay before expiry. The remaining time includes ready queue service.

Skipping service at takeover suffices to break the limit. It also occurred
in the loaded trace. We cannot infer the schedule of the untraced 45 ms
failure in run 51963384341, or rule out independent host delays. The
temporary workflow at each cited commit contains the corresponding
instrumentation and launch conditions.
