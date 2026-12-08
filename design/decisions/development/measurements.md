# Measurements

How Whitefoot's timing workflows are run: which are measurements the engine runs on the NUC, which the owner starts on the whole 14900K, what each keeps of its own, and which programs the compiler's own build is measured on.

### decision timing-workflows-are-declared-measurements-on-the-nuc
The workflows that time a change against its base are measurements declared in `wf-agents.toml`, each a file `measure/<name>` run on the engine-only NUC, with the engine's rounds, stop and judgment.
- replaced: Each timing workflow with its own rounds, stop and interval, pinned to logical core 2 of the 14900K beside CI jobs, was on main; the owner changed it, because none was declared to the engine, two could pin one core at once, and each judged by its own rules.
- rejected: the owner proposed holding a few cores of a machine back for the timing workflows while its other jobs ran; the owner rejected it, because the engine empties the whole NUC for a measurement.
- rejected: an agent proposed declaring the scaling workflows (par-suite, par-default-accept, scale-echo) as measurements too; the owner rejected it, because an agent could then name them itself, and they need more threads than the NUC and the owner's nod each time.

### decision the-nuc-takes-only-the-engines-jobs
The NUC's runners take only the measurement workflows the engine dispatches: a runner group admits them on main, and a static check fails a workflow of this repository that names the machine.
- rejected: an agent proposed leaving the runners open to every workflow and only clearing scratch directories that no run uses; the owner rejected it, because a temporary workflow on the machine still takes processors and memory and disturbs the readings.

### decision owner-started-timing-runs-take-the-machine-gate
A timing workflow the owner starts on the whole 14900K sources the machine's gate in the step that times, so the machine's other jobs wait until the step ends.
- rejected: an agent proposed no gate, with the owner confirming the machine is idle before each start; the owner rejected it, because a busy machine gives numbers that are not clean, and neither the engine nor the workflow would see it.

### decision diagnostics-without-a-ratio-stay-out-of-measurements
The interpreter's instruction sample, the firn profile and the placement study's layout reading stay in manual workflows without timing; the one-off probe and the then pairs are gone.
- rejected: an agent proposed deleting all six diagnostics, so that a measurement is only ratios; the owner rejected it, because a diagnostic a person reads, such as an instruction's share, would have to be written again.

### decision data-placement-is-not-controlled-in-a-measurement
A measurement does not record where a kernel's data is mapped or set a kernel aside for it; the rotation of the sides and the twin's interval show what noise it adds.
- replaced: A control that recorded both arms' mapping calls and set aside a kernel whose 32 positions ranked unlike in two rounds was on main; the owner changed it, because it is one more mechanism and adds two minutes a run, and the NUC is an Intel, not the AMD hosts that showed the effect.
- rejected: an agent proposed keeping the mapping record and reporting a data-placement flag as an extra metric; the owner rejected it, because the script would keep strace and its record logic, and each slice's preparation would add a kernel record.

### decision compiler-build-is-measured-on-the-downstream-programs
The compiler's build seconds and bytes are measured on Firn's `firn-test` and Halo's end-to-end program at commits this repository pins; `apps/firn` only checks that the output is unchanged.
- rejected: the owner proposed measuring `apps/firn` alone; the owner rejected it, because it is enough only to check that the output is unchanged.
- rejected: an agent proposed fetching the newest commit of each downstream's default branch on every run; the owner rejected it, because two runs then measure different sources and cannot be compared, and a downstream that breaks fails the whole measurement.
