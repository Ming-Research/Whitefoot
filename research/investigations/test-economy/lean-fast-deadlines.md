# Time left for a fast Lean build

## Question and comparison (#2378)

Does the build command stop at its own allowance or at the time left in
its job? Compare the same logged estimates, CPU rows and preparation under
the existing deadlines and larger finite ceilings. Select fast.yml runs
from 2026-12-29 11:00 UTC onward in the engine's timed jobs, with a failed
run and a part lasting at least 3000 s or proof lasting at least 4500 s.
Include the three longest passing builds by job length and a recent pass
at each width, the unestimated builds and shorter failures as controls.
This deliberately samples the boundary. It cannot recover the population
or incidence in an earlier report without its run list.

Use the command's START limit, STOP reason, END status and prior located
Lean diagnostics. Count memory stops separately. Compare the time on
either side of the command with the job and stage limits and allow for
queueing outside jobs. A stopped duration is a lower bound. Reject a
ceiling that still truncates a sampled stopped command within its
estimate-based allowance, or loses time for upload and reporting. Prefer
the smaller sufficient limit. Report additional occupied seconds as a
bound separately from any observed completions. Do not change the number
of machines, cache policy or formal checks in that comparison.
