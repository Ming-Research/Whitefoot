# MemberClauses fixture build cost

## Question and decision rule

How much of the Lean build is spent evaluating the 22 member-clause cases,
and how much elapsed build time can independent modules save? The original
source at `ab562f0fd459ef10d05910423a40d0d5039d0946` has the same blob as
`8804ac0bcd`. Its only importer is the fixture root. Its one evaluation
concatenates the faults from all 22 calls before throwing.

Build the original with Lake and the pinned toolchain on a hosted Linux job.
Build its imports first so both the original and the instrumented module
start with the same built dependencies and no valid fixture result. Record
the checkout, CPU model, processor count, run, starting cache state, Lake's
fresh module duration and the build command's wall and CPU time. Queue
time, dependency preparation, and build time are separate readings.

Run the same 22 calls in source order with monotonic timings. Keep every
program, parameter, expected fault prefix, and verdict check. Measure source
formation, solo-code construction and the outstanding-obligation check
separately. Compare the diagnostic build with the original as a check on
instrumentation overhead. Large unexplained differences require investigation
before the per-case distribution is used to predict the result. A phase
interval locates the work. Attributing the cost within that phase requires
a same-input control with the same obligations and verdict.

Using the readings, compare independent groups by subject with groups
balanced by time. Start with the largest measured calls and keep each
case intact. The largest case and total case time divided by available
processors form lower bounds on the case portion. Account for shared
definitions, repeated import work, and the fixture root separately. Prefer
the smallest comprehensible split that approaches the observed limit.
Retain it only if a GitHub rebuild on the same runner with the same built
dependencies shortens both the fixture build command and the longest
fixture path, including the new shared module if present. If a marginal
difference could be runner noise, repeat the pair in reverse order before
claiming a saving. A faster fixture path alone does not establish a
shorter full proof run.

## Prior evidence

[The counterexample-file study](lean-counterexample-files.md) found that
`lake env lean` alone interpreted the model for its probe and overstated
the normal build time. Use Lake build targets here. The older MemberClauses
durations supplied with the item are leads. This comparison uses fresh
GitHub readings and reports the actual CPU beside each result.
