# Two reported runtime job failures

On 2026-12-12 the Linux `runtime` step stopped before the runtime build or
tests began. Its background LLVM install ran a runner-wide `apt-get update`.
The Ubuntu and LLVM indexes responded, while the runner's preinstalled
Microsoft package source returned HTTP 403 for `noble/InRelease`. APT exited
100 and the toolchain wait failed. The time-budget step passed. The second run
of the same candidate, `f4e28f82f8e4`, fetched the Microsoft index, installed
Clang and LLD from apt.llvm.org, and passed the runtime group. The jobs name
the candidate in their titles because the workflow runs from a separate
revision. [Failed job](https://github.com/Ming-Research/Whitefoot/actions/runs/48982422708/job/150658280257),
[passing job](https://github.com/Ming-Research/Whitefoot/actions/runs/48983234691/job/150660878120).

The 2026-11-25 report quoted the retired reserve diagnostic from the map
test's negative control. The recipe at `1d05f4e7690b` requires the binary
built with `WF_CMAP_IGNORE_ACTIVITY` to emit that diagnostic and exit 1.
The December passing job prints the same line. In November the failing Make
target was `sched-smoke`, whose second idle helper failed the watch assertion
on the experimental `par-threads` branch. That assertion is absent from the
current main-line scheduler. [November job](https://github.com/Ming-Research/Whitefoot/actions/runs/45697468552/job/139498509691).

The proposed correction gives the LLVM installer an explicit APT source list
consisting of the hosted image's Ubuntu sources and the signed apt.llvm.org
entry. Selecting these sources addresses the observed dependency on an
unrelated package index. A retry still depends on that index, and a runtime-only
change leaves the other consumers of the shared installer exposed. Gate
commit `dae7098a29e3` used the Ubuntu-only form of source selection before the
apt.llvm.org installer was introduced.

The correction fails its check if either APT phase still uses the runner's
default source directory, if the hosted runtime cannot build and run with the
selected sources, or if a needed source fails and the install still reports
success. The observed Microsoft 403 is evidence of the original failure. A
successful hosted run with the limited source list can establish that the
installer no longer requests that index, even when the index is available.
