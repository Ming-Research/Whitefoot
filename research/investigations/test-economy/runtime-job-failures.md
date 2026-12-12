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

The shared LLVM installer uses the hosted image's Ubuntu sources and the
signed apt.llvm.org entry for both APT phases. A retry would still depend on
the unrelated index, and a runtime-only change would leave the other consumers
of the installer exposed. Gate commit `dae7098a29e3` used the Ubuntu-only form
of source selection before the apt.llvm.org installer was introduced.

The install command self-test checks the source settings for both APT phases
in all three modes and requires strict index updates. It failed against the
unrestricted installer at `baba0596ef68`. The hosted runtime run checks that
the selected sources can supply the toolchain and that the C tests can run
with it. [Regression check before the fix](https://github.com/Ming-Research/Whitefoot/actions/runs/48990031433/job/150682218685).

The source-selection self-test and runtime group passed on `71cda94bebaa`.
This run used a self-hosted runner with LLVM already installed, so it checked
the generated command and exercised the C tests. The hosted merge check
exercises the install itself.
[Fast CI after the fix](https://github.com/Ming-Research/Whitefoot/actions/runs/48996940194).
