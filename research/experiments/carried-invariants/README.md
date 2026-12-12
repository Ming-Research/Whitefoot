# Can the checker distinguish sibling obligations?

This is the first sample of the
[carried invariant comparison](../../investigations/carried-invariants/README.md).
It tests what can be observed at a call. It does not compare the cost of
the proposed limits.

## Reproduce

The manual trial commit is `9bfeb8bc0e55f2710f79e3e4f7f55921a4a4980c`.
Its parent `cd496ee81c40e7800f5b11bb0c92bc265781b283` specifies the
comparison. The trial's only change outside this directory is the
temporary dispatch in `measure/firn-check-time`. The trial can be run by
naming that commit to `run_tests` with measurement `firn-check-time` and
input `arguments=carry-pilot=sample`. No ordinary invocation selects
this probe. To inspect the dispatcher use
`git show 9bfeb8bc0 -- measure/firn-check-time`.

The manual preparation runs [prepare.sh](prepare.sh) once, on the candidate
sources in a fresh directory. It attaches [pilot.rs](pilot.rs) to the
private invariant tests there and builds the library test executable with
the gate profile. [meter.rs](meter.rs) is a separate research library
linked only to that executable. It forwards to the system allocator and
counts successful requests on the sampling thread, a resize at its new
size. The pilot checks an empty interval and a vector with 41 bytes of
capacity. A missing test report fails preparation.

The input is [pilot.wf](pilot.wf), Git blob
`abacbb02023f634e26302c1a5730e30fa2992baf`. The active front end records
the analysis forms. For each pair, the pilot checks the carried paths
against field ordinals 0 and 1, the entry facts against the original
values and the call goals against each field's current value after both
writes. It compares the claims in a walk with a fixed answer and a fresh
walk calling `derive::judge_with` at the actual point with the actual
assumptions. Only the latter supplies relation outcomes. The adapter
stops if asked for an operation interval or a clause judgment.

## Negative control on 2026-12-12

[Run 48990870533](https://github.com/Ming-Research/Whitefoot/actions/runs/48990870533/job/150684846511)
used the trial commit against `47bf9ed3db54576c578254097a0ad84c76ef1012`
on one NUC core for the sample. The build took 181.74 s and exited 0.
The test command took 0.10 s and exited 101. The special request
`carry-pilot=negative` required the three altered observations to pass.
Its final assertion failed with all three mismatches. The ordinary sample
requires precisely these errors from the negative controls and checks the
unmodified observations separately. The readings below were printed
before the deliberate failure in preparation. There were no timed rounds
or measurement CSV for this run.

| Change to the right-failure observations | Reported mismatch |
| --- | --- |
| Remove the second answer | missing or extra path |
| Repeat the first answer in both positions | wrong field |
| Substitute the walk with both outcomes preset to proved | wrong outcome |

| Input | Matched entry invariant facts | Draft call obligations | Real relation judgments | First payload in call order |
| --- | ---: | ---: | ---: | --- |
| Empty pair | no carried paths | 0 | 0 | none |
| Two slots under one index | 1 | 1 clause | unavailable | unavailable |
| 7, 8 | 2 | 2 | 2 | none |
| 7, 31 | 2 | 2 | 2 | right, ordinal 1 |
| 30, 31 | 2 | 2 | 2 | left, ordinal 0 |

The three calls in their respective functions were at analysis block 0,
instruction 6. For 7, 31 the payload gave REL-6 at `need(pair: &pair)`,
clause `leaf.v <= 9_u64`, instance `need`, atom `31_u64 <= 9_u64`,
disposition `Refuted`. The pilot selected the first payload in the
ordered answers at that point. It did not observe the compiler selecting
a rejection across sites or rendering a diagnostic. No draft terminal
proof roots or retained derivation trees were available for these
draft-only answers. The clause was observed in the recording walk,
then explicitly refused by the adapter.

For 7, 8 one counted invocation preceded three timed invocations per
row. The table preserves the raw readings from that failed run.

| Interval | Requests | Bytes requested | Elapsed samples (ns) |
| --- | ---: | ---: | --- |
| Enumerate | 30 | 3746 | 1175, 1012, 966 |
| Lift both items | 305 | 7872 | 19178, 5993, 5980 |
| Fresh state and whole source walk with derivation | 1580 | 68407 | 67547, 64469, 64755 |
| Rejudge two claims on the existing state | 170 | 23982 | 12589, 12455, 12380 |

The intervals overlap in what they do. In particular a warm replay does
not isolate the cost of the original judgments by subtraction. The
allocation counter was off during timing but its wrapper was still
linked. The range of the lift samples alone rules out relying on a
single invocation for timing. Use batches, repeat with the instrument
absent and compare the same inputs before attributing any cost.

The [harness](../../../ci/measure.py) returns the tail of a failure and
discards a successful command's output. The successful path writes to
the job summary. The [workflow](../../../.github/workflows/measure.yml)
uploads the timing CSV alone. Verify retrieval of the complete diagnostic
rows independently of the timing verdict before expanding the run.
