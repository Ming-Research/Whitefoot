# Time left for the slowest formal Lean part (#2334)

## Question and comparison

Can the eight machines finish sooner by placing targets that need many of
the same modules together? A part builds the union of the dependencies of
its targets, including the targets themselves. The current assignment
balances the weight of those unions. A move of one target can leave most
of its dependencies on the old machine. Compare moving related targets
together and charging for the longest chain with the existing assignment.
Use only earlier timings or the current fallback for decisions. Keep the
same machines, build origin, imported modules, library boundary and final
check. There is no work transfer between machines.

Use the six dispatches beginning at 11:24 UTC on December 29, including
[the stopped part](https://github.com/Ming-Research/Whitefoot/actions/runs/52510245578),
and earlier small, medium and large splits. Verify checkout and restore
from the jobs. Compare overlapping modules within a run to estimate host
differences. Report new and missing observations, the error replaying the
old split, the single largest target closure and the effect of putting
the slower machines on different parts. A stopped build gives only a
lower bound. A job taking longer than its build includes setup and
reporting. Measure them separately where the logs allow it.

Compare maximum build seconds, elapsed time including the final job and
queueing, and summed occupied job seconds excluding queueing. Report
variation across runs and machine placements. Reject a redistribution
that loses coverage, relies on knowing the assigned host in advance, or
does not reduce the typical maximum on large replays without increasing
typical elapsed or occupied seconds. Compare with the unmodified split
under the same timing inputs to separate assignment from forecast error.
A replay is a forecast. Require a paired large build on the same sources
and starting state before adopting a change. Reject it if the slowest
build does not improve or the full check or occupied time gets worse
beyond the repeat variation. Keep the timeout decision independent of
forecast savings.
