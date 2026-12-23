# Measurements

How Whitefoot's timing workflows are run: which are measurements the engine runs on the NUC, where the other manual workflows run, what each keeps of its own, which programs the compiler's own build is measured on, and how a request of the build measurements is sized.

### decision timing-workflows-are-declared-measurements-on-the-nuc
Workflows timing a change against its base are engine measurements on the NUC, `measure/<name>` in `wf-agents.toml`; a many-core run is a hosted trend or a bare script until a work needs more.
- replaced: Each timing workflow with its own rounds, stop and interval, pinned to logical core 2 of the 14900K beside CI jobs, was on main; the owner changed it, because none was declared to the engine, two could pin one core at once, and each judged by its own rules.
- rejected: the owner proposed holding a few cores of a machine back for the timing workflows while its other jobs ran; the owner rejected it, because the engine empties the whole NUC for a measurement.
- rejected: an agent proposed declaring the scaling workflows (par-suite, par-default-accept, scale-echo) as measurements too; the owner rejected it, because an agent could then name them itself, and they need more threads than the NUC and the owner's nod each time.
- rejected: an agent proposed declaring par-suite, the demand-splitting acceptance and the competitor and echo sweeps now, shrunk to the NUC; the owner rejected it, because their works stand still and the criteria may change first.
- rejected: an agent proposed deleting those four runs with their scripts and criteria; the owner rejected it, because the work on scaling or demand splitting would have to recover or rewrite them.

### decision the-nuc-takes-only-the-engines-jobs
The NUC's runners take only the measurement workflows the engine dispatches: a runner group admits them on main, and a static check fails a workflow of this repository that names the machine.
- rejected: an agent proposed leaving the runners open to every workflow and only clearing scratch directories that no run uses; the owner rejected it, because a temporary workflow on the machine still takes processors and memory and disturbs the readings.

### decision the-14900k-times-nothing
No workflow, script or guide times a program on the 14900K.
- replaced: Letting the owner start a timing run on the whole 14900K, behind its machine gate, was on main; the owner changed it, because results compare only on one machine, and perf cannot count instructions in its Hyper-V guest.

### decision diagnostics-without-a-ratio-stay-out-of-measurements
The interpreter's instruction sample, the firn profile and the placement study's layout reading stay in manual workflows without timing; the one-off probe and the then pairs are gone.
- rejected: an agent proposed deleting all six diagnostics, so that a measurement is only ratios; the owner rejected it, because a diagnostic a person reads, such as an instruction's share, would have to be written again.

### decision measurements-publish-selected-details
An opted-in slice can publish script-selected details as a separate artifact after its timing CSV if the engine and job deadlines allow it, with publication failures reported as warnings.
- rejected: an agent proposed keeping successful commands' standard output and error; the architect rejected it for the owner, because researchers would have to extract the relevant records from build and debug logs.
- rejected: an agent proposed trying publication for every request; the architect rejected it for the owner, because publication time would reduce the budget for later slices of ordinary comparisons.

### decision depth-one-key-value-pieces-use-a-cheaper-client
`compare-firn` drives GET, SET and MSET at depth 1 with `redis-load`, a client cheaper than redis-benchmark, and compares the request rate the server then bounds.
- rejected: an agent proposed judging the two-server-CPU pieces by the server's CPU time per request under redis-benchmark; the owner rejected it, because it showed 0.39 to 0.64 us of an added 1 us (data: `research/experiments/compare-firn-nuc/README.md`).

### decision data-placement-is-not-controlled-in-a-measurement
A measurement does not record where a kernel's data is mapped or set a kernel aside for it; the rotation of the sides and the twin's interval show what noise it adds.
- replaced: A control that recorded both arms' mapping calls and set aside a kernel whose 32 positions ranked unlike in two rounds was on main; the owner changed it, because it is one more mechanism and adds two minutes a run, and the NUC is an Intel, not the AMD hosts that showed the effect.
- rejected: an agent proposed keeping the mapping record and reporting a data-placement flag as an extra metric; the owner rejected it, because the script would keep strace and its record logic, and each slice's preparation would add a kernel record.

### decision compiler-build-is-measured-on-the-downstream-programs
Build measurements use pinned sources for Firn's `firn-test`, Halo's end-to-end program and Snowghost's layout oracle, with the same `firn-test` for server speed and check time.
- replaced: Measuring this repository's own copy of Firn, `apps/firn`, for the server's speed and check time was on main; the owner changed it, because 28 of its 30 files differed from Firn-wf's, and a move of the language's rules would move one program twice.
- rejected: an agent proposed fetching the newest commit of each downstream's default branch on every run; the owner rejected it, because two runs then measure different sources and cannot be compared, and a downstream that breaks fails the whole measurement.
- rejected: an agent proposed timing Snowghost once on hosted machines, alternating the two compilers; the architect rejected it for the owner, because noise of a few percent could hide the expected 3% change and require a looser criterion.

### decision firn-measurements-stop-on-no-limit-of-their-own
The firn-build and firn-bytes scripts time each step, noting a prepare call's seconds in the step summary, and set no time limit; the engine's `too_long` or the job's hour cuts them.
- rejected: an agent proposed a stop in the script at the limit less three minutes, failing with each step's seconds in the log's tail; the owner rejected it, because it is one more mechanism to keep and holds only in the first slice, as the script cannot know the slices' total.

### decision firn-build-default-is-the-cold-check-on-four-cpus
The firn-build default is `cold-check` on the CPUs 0 to 3, and a request may name several of the other scenarios.
- replaced: Naming each rebuild scenario alone in a request, the default held to a first slice of 40 minutes, was on main; the architect changed it for the owner, because slices of a few rounds let one request run several scenarios.
- rejected: an agent proposed a default of `cold-check` and `edit-function-body`, the 40-minute line moved to 50; the owner rejected it, because it takes an estimated 47 minutes on a new commit and one slow run cancels it (data: `research/experiments/measure-firn-first-run/README.md`).
- rejected: an agent proposed raising the workflow's hour for a job and `too_long` to two or three hours, for a default of most scenarios; the owner rejected it, because the limit holds for every measurement, so a stuck one holds the NUC for hours, and a full default takes hours.

### decision firn-build-runs-in-slices-within-three-hours
firn-build runs in slices of 2 rounds with a `too_long` of 3 hours, enough by estimate for one request of every scenario but `cold-build`.
- replaced: A `too_long` of 1.5 times the longest first slice, 55 minutes, was on main; the architect changed it for the owner, because a request could then run only about two scenarios (data: `research/experiments/measure-firn-first-run/README.md`).
- rejected: an agent proposed 80 minutes in all; the architect rejected it for the owner, because a request could then name only about four scenarios, though the default would still stop after 12 rounds, in under 50 minutes.
- rejected: an agent proposed 60 minutes for firn-build; the owner rejected it, because a request with kept compilers would hold the NUC nearly an hour, others waiting, and a third slice of the default would hang on 35 seconds (data: `research/experiments/measure-firn-first-run/README.md`).

### decision firn-bytes-runs-unsliced-within-the-hour
firn-bytes declares no `slice_rounds` and a `too_long` of one hour, so requests that do not fit it together are made apart.
- rejected: an agent proposed a job limit and `too_long` of 2 hours, so that every scenario fits one request; the architect rejected it for the owner, because a stuck measurement could then hold the NUC for 2 hours.
- rejected: an agent proposed asking the engine to slice a request by its pieces; the architect rejected it for the owner, because it needs a change in another project and in this measurement's preparation, with no date.
