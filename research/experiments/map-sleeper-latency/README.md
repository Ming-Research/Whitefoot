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
