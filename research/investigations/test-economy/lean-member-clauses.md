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
Claim a full rebuild speedup only if a GitHub build on the same runner with the same built
dependencies shortens both the fixture build command and the longest
fixture path, including the new shared module if present. If a marginal
difference could be runner noise, repeat the pair in reverse order before
claiming a saving. A faster fixture path alone does not establish a
shorter full proof run.

If one indivisible case accounts for nearly all elapsed time, test isolation
only for its distinct benefit. After building both shards, an edit to the
other cases should rebuild their shard without reevaluating the outlier.
Report that edit separately from a rebuild of both shards.

## Prior evidence

[The counterexample-file study](lean-counterexample-files.md) found that
`lake env lean` alone interpreted the model for its probe and overstated
the normal build time. Use Lake build targets here. The older MemberClauses
durations supplied with the item are leads. This comparison uses fresh
GitHub readings and reports the actual CPU beside each result.

## Original build and case readings

[Run 52748858482](https://github.com/Ming-Research/Whitefoot/actions/runs/52748858482)
tested `e2e8131890231a5e8960a0ff07fc019fd2ca90e8` on a hosted Intel Xeon
Platinum 8573C with four logical CPUs, Lean 4.35.0. No Lake cache was
restored. Preparing the imports took 337.46 s. The original fixture took
1,610 s in Lake and 1,611.41 s for the build command, including 0.32 s
reported separately for the immediate import's native object and library.
The instrumented module took 1,673 s in Lake and 1,673.65 s for the command,
with the imports already built. Both commands exited 0. The job lasted
3,659 s. Queue duration is unavailable in the returned job log.

| Case | Source (ms) | Solo code (ms) | Outstanding obligations (ms) | Total (ms) |
| --- | ---: | ---: | ---: | ---: |
| shiftQuotient true | 1 | 14 | 174 | 189 |
| quotientChain true | 1 | 9 | 54 | 64 |
| unary iabs true | 1 | 7 | 45 | 53 |
| unary ineg true | 1 | 7 | 18 | 26 |
| guardCases true | 1 | 6 | 77 | 84 |
| remainder true | 1 | 9 | 215 | 225 |
| power true false | 1 | 9 | 61 | 71 |
| power true true | 1 | 9 | 66 | 76 |
| shiftQuotient false | 1 | 13 | 392 | 406 |
| quotientChain false | 1 | 8 | 125 | 134 |
| unary iabs false | 1 | 7 | 35 | 43 |
| unary ineg false | 1 | 6 | 26 | 33 |
| guardCases false | 1 | 7 | 79 | 87 |
| remainder false | 1 | 10 | 1669360 | 1669371 |
| power false false | 1 | 9 | 97 | 107 |
| power false true | 1 | 9 | 94 | 104 |
| checkedDomain 0 | 1 | 7 | 33 | 41 |
| checkedDomain 1 | 1 | 7 | 45 | 53 |
| checkedDomain 2 | 1 | 6 | 56 | 63 |
| third family round | 1 | 11 | 458 | 470 |
| division domain | 1 | 3 | 7 | 11 |
| index bound | 1 | 6 | 31 | 40 |

The 22 measured calls total 1,671.751 s, of which the 21 others total
2.380 s. The 62.24 s command difference between builds is much larger than
the full cost of those 21 cases. It does not affect identification of the
outlier, but limits any claim of a small gain across rebuilds. Independent
modules can overlap at most 2.380 s of measured case work in a build that
reevaluates the outlier. More shards offer no meaningful gain for that
build. Isolating the outlier can help when only the other cases change.

The detected cost is in the Lean model's obligation check. The paired
fixture divides by three in the accepted case and two in the rejected
case, while both take the remainder modulo three. A focused attribution
run uses the original cases and the same ordered fault computation, with
separate clocks around state propagation, site obligations, non-call
reporting, and call requirements. The accepted case is a nearby control.
The rejected case must still report its original requirement fault.

## Where the remainder case spends its time

[Run 52759121445](https://github.com/Ming-Research/Whitefoot/actions/runs/52759121445)
tested `7f6a2a2f58082de18e2a4f0fed443a4f64893620` with Lean 4.35.0 on a
hosted AMD EPYC 7763 with four logical CPUs. It prepared the imports in
389.02 s from an empty Lake cache, then built the instrumented module in
1,433 s in Lake and 1,434.09 s for the command, exit 0. The job lasted
1,851 s. The job log does not give queue time.

| Remainder case | Source (ms) | Solo code (ms) | States (ms) | Site obligations (ms) | Non-call reporting (ms) | Call requirements (ms) | Total (ms) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Matching divisors | 1 | 10 | 118 | 86 | 2 | 7 | 225 |
| Different divisors | 1 | 10 | 188 | 147 | 1 | 1431137 | 1431484 |

The clocked copy of `SoloMember.unproved` applied the same operations to
the same member and state, with the call check separated from the other
work. It returned no fault for the matching divisors and
`a requirement of bounded at [0, 0, 4], phase 0` for the different divisors.
The call phase contains argument binding and derivation of the callee's
requirements. The run isolates that phase. It supplies no finer attribution
within the call and no measurement of the Rust compiler on downstream programs.

The original negative input, including the helper definitions generated by
the fixture, is:

```wf
fn limit(x: i64, y: i64) -> result: unit pure contract {
  requires x <= y;
} {
  return unit;
}
fn bounded(x: u64, y: u64) -> result: unit pure contract {
  requires x <= y;
} {
  return unit;
}
fn equal(x: u64, y: u64) -> result: unit pure contract {
  requires x == y;
} {
  return unit;
}
fn probe(a: u64) -> result: unit pure contract {
  requires a < 1000_u64;
} {
  for (i in 0_u64..8_u64) {
    let r = a % 3_u64;
    let q = a / 2_u64;
    let v = q * 3_u64;
    let sum = v + r;
    bounded(x: sum, y: a);
  }
  return unit;
}
```

For reproduction, use the isolated diagnostic job from the measured
commit. Its generator applies clocks to the precompiled Lake path and
checks the original case expectations. It reads `probe`, enters the
iteration at `[0]` with `MemberResults.params`, and checks that the
outstanding obligations contain exactly one fault with the original prefix.
The nearby accepted input changes only the divisor of `q` to three.

## Split and incremental rebuild

[Run 52765137422](https://github.com/Ming-Research/Whitefoot/actions/runs/52765137422/job/163315543463)
at `ad9d3b7374e0caedcba4df0658c5a77225bd19af` used one hosted AMD EPYC
7763 runner with four logical CPUs and Lean 4.35.0. The job took 3,229 s.
Queue time was unavailable. From an empty Lake cache, preparing
`Fixtures.MemberResultCases` took 380.32 s. Both builds reused those imports.
The original command also built that dependency's object and dynamic
library (322 and 44 ms). Lake rebuilt the changed fixture at the same
path and built both new modules from scratch.

| Lake targets, in order | Wall s | User s | System s |
| --- | ---: | ---: | ---: |
| Original at the trial commit's HEAD~2 | 1343.23 | 1342.75 | 0.86 |
| Both split evaluations | 1465.25 | 1467.67 | 1.58 |
| Both after editing only the ordinary module | 4.19 | 3.73 | 0.58 |

Lake reported 1,342 s for the original module. The shared
`MemberClauseChecks` took 1.2 s plus 117 and 42 ms for its object and
dynamic library. Its independent consumers took 3.7 s for
`MemberClauseCases` and 1,463 s for `MemberClauses` (the mismatched
divisors alone). The longest path including the shared build was about
1,464.4 s. The split command took 122.02 s longer in this pair.
One ordered pair cannot attribute that difference to the split.
There is no demonstrated full rebuild saving.

After a comment edit in `MemberClauseCases`, Lake rebuilt only that
module (3.6 s). The slow module's compiled file retained its timestamp.
This isolates ordinary edits while changes to shared definitions still
require both evaluations. These commands target the fixtures directly
and exclude the fixture root and the rest of the proof check.

## The slow case since

A new evaluator of the derivation (#2137) answers the question of the
mismatched divisors in 205 ms, with the same verdict
([readings](../spec-redesign/LEAN-L9/2137.md#every-question-before-and-after)).
The build times above are those of the evaluator before it.
