# Comparing carried invariant obligations

The [investigation](../../investigations/carried-invariants/README.md)
gives the questions, criteria and conclusions. The pilot below tests
what the checker can distinguish at a call. The [graph comparison](#extraction-graph-tool-and-calibration)
measures the work to decide each limit. The [calibration](#supplementary-observations)
observes the checker on the same family of types.

The [focused workflow](https://github.com/Ming-Research/Whitefoot/blob/de2ce9dc1bfbed98a35d394e63148ec514e45a4f/.github/workflows/tmp-carry-extract.yml)
at `de2ce9dc1` gives the commands for [run 50572053863](https://github.com/Ming-Research/Whitefoot/actions/runs/50572053863).
To repeat it, run those commands by hand at that revision on a Linux host.
The extraction job includes the pilot, the altered observations
and duplicate lift, the small graphs, the boundary programs, the pinned
compositions and the independent deep samples. The model job checks
the graph tool and reproduces the saved counter and elapsed tables.
The original [pilot](#reproduce-the-pilot) and the [NUC calibration](#elapsed-controls)
have separate measurement revisions.

### Reproduce the proof and binding controls

The controls ran as `tmp-carry-observations.yml` at `7af3a209f` and
`d17ca43e7`; a repeat runs its commands by hand.
The same [trial script](https://github.com/Ming-Research/Whitefoot/blob/d17ca43e707178e2f436515b7b7cf1eecbfa0176/.github/test-carry-observations.sh)
checks the original calibration row and the freshly extracted indexed
store before altering each. The [results](../../investigations/carried-invariants/README.md#two-substitutions-that-preserve-counts)
give the sites and exit codes. Both controls remain in `graphs.py selftest`.
The binding fixture includes a type from the group and a separately
written function. Both legitimately use the argument itself as source.

At `fd30db144` the same workflow name selects a short check of the
self-test summary. It reverses only the two validator fixes in a copy
and checks that the count falls by two. A fixture counts as caught
only if it fails and reports every expected reason.

## Reproduce the pilot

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
walk judged by the derivation the compiler gives the fact sources. Only
the latter supplies relation outcomes. At the trial commit that was the
pilot's own call of `derive::judge_with`, which stopped at an operation
interval or a clause. Since `06125e7d6dd512f767ef7620ad2af5fe9b9efef0`
it is the compiler's own adapter
[`One`](../../../compiler/src/semantic/kernel/sources/derivation.rs),
which the draft's rules also use, wrapped only to count the goals asked
and declined.

The same preparation runs outside a measurement. The temporary workflow
`.github/workflows/tmp-carry-pilot.yml` of commit `06125e7d6` ran it on a
GitHub machine, printed the report, ran the negative request and
downloaded an earlier slice's artifact. It was removed after that run;
`git show 06125e7d6:.github/workflows/tmp-carry-pilot.yml` gives it.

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
discards a successful command's output. At the trial commit the report
went to the job summary only, which no session could read. See the
retrieval routes below.

## Independent controls on 2026-12-12

At `5f84f94091e3870d3220899532d8e0b6ae5e1bb0` the
[static job](https://github.com/Ming-Research/Whitefoot/actions/runs/48991871044/job/150688073399)
and [nine focused tests](https://github.com/Ming-Research/Whitefoot/actions/runs/48992214078/job/150689152819)
passed. The latter provide two kinds of evidence.

- The draft [invariant tests](../../../compiler/src/semantic/kernel/sources/tests/invariants.rs)
  checked carried order, lifting within two binders and the goals at a
  call. Their [additional cases](../../../compiler/src/semantic/kernel/sources/tests/invariants/adversarial.rs)
  checked multiple declarations at one path, payload order and a nested
  range fact at entry. They use scripted outcomes.
- The [active manifest](../../../tests/conformance/manifest.jsonl)
  supplied the expectations for four unchanged cases. The implicit
  caller (`type11-pos-range-implicit-caller`) and growth of a paged
  store (`ent5-pos-grow-paged-snowghost-invariant`) were accepted. The
  writer (`type11-neg-range-writer-exit`) was rejected under RANGE-3.
  The dispatch loop (`range2-pos-module-boxed-dispatch-backedge`) ran
  with exit status 0.

Neither group ran the research adapter or proved a draft clause at a call.

## Ordinary sample in the measurement on 2026-12-12

[Slice 1, run 49006517325](https://github.com/Ming-Research/Whitefoot/actions/runs/49006517325/job/150735291459)
ran the trial commit with `arguments=carry-pilot=sample` on the NUC and
passed in 406 s. Its preparation exits nonzero unless the unaltered
observations match and each altered one gives exactly its mismatch, so
the pass establishes both. The report itself went to the job summary
and was not recovered. The timing CSV (SHA-256
`3933a42a3c5eb0c5ec8df2770518ab1666400fc744345fd0185cd83d56ce1a1c`)
times `whitefootc --check pilot.wf` from compilers built from identical
compiler sources: medians 0.0425 s base, 0.0443 s twin and 0.0433 s
candidate over six rounds. It is a control of the vehicle, not a reading
of the pilot.
[Slice 2, run 49034727700](https://github.com/Ming-Research/Whitefoot/actions/runs/49034727700/job/150826758415)
stopped in 14 s at the host check lock left by a process that the
cleanup of another work's cancelled run had ended (observation 4022).

## Sample with the compiler's derivation on 2026-12-19

[Job 155861334028 of run 50513032454](https://github.com/Ming-Research/Whitefoot/actions/runs/50513032454/job/155861334028)
ran commit `06125e7d6dd512f767ef7620ad2af5fe9b9efef0` on GitHub's
`ubuntu-24.04` machine (AMD EPYC 9V45, four processors). The build took
173.63 s and the sample 0.06 s, both exit 0. The scratch copy built with
`rustc 1.100.1`, not the repository's pinned nightly, because the archive
left out `rust-toolchain.toml`. [prepare.sh](prepare.sh) now copies it
and `.cargo`. The [first sweep](RESULTS.md) confirmed the pin in the
scratch copy. The earlier sample gave these SHA-256 digests.

| File | SHA-256 |
| --- | --- |
| pilot.wf | `23e4d8aa0f4858ec48d628462a35e73c7f9f648b78516af407c820d0a0dd91e4` |
| pilot.rs | `170ecd3ae42446a88e62a7c1479511e3ed8fe0e526278a1c4e12e7c9a13f1018` |
| meter.rs | `7b75b35ae2db143e4c6dfb10a2b4c928b1a454c9bd36b6a81229b70b0dce4d98` |

| Input | Goals asked | Declined | Draft carried answers (walk order) | First not proved | Shortcut proofs | Theory calls | Theory literals |
| --- | ---: | ---: | --- | --- | ---: | ---: | ---: |
| Empty pair | 0 | 0 | none | none | 0 | 0 | 0 |
| Two slots under one index | 1 | 1 | none; `unformed = [RangeClause]` | none | | | |
| 7, 8 | 2 | 0 | 1, 2 | none | 2 | 2 | 2 |
| 7, 31 | 2 | 0 | 1, 2 | right, ordinal 1 | 1 | 4 | 16 |
| 30, 31 | 2 | 0 | 1, 2 | left, ordinal 0 | 0 | 6 | 30 |

The payload for 7, 31 is unchanged from the trial: REL-6 at
`need(pair: &pair)`, clause `leaf.v <= 9_u64`, atom `31_u64 <= 9_u64`,
`Refuted`. The derivation's work counters are deterministic, so they can
compare arms on any machine. Allocation counts were the same as on the
NUC for enumeration (30 requests, 3,746 bytes) and lifting (305, 7,872).
The fresh walk with derivation took 1,598 requests and 69,607 bytes
against 1,580 and 68,407 at the trial; main's sources changed between
them and no removal control isolates the difference. Elapsed samples on
this shared machine (lift 3,816, 3,575 and 3,546 ns) only size later
batches.

The negative request in the same job exited 101 with `rejected altered
observations [Err("missing or extra path"), Err("wrong field"),
Err("wrong outcome")]`. The derivation now lists a clause it declines as
not formed instead of stopping the walk, so the row case checks that
listing.

## Extraction, graph tool and calibration

The [first results](RESULTS.md) include the failed growth criteria, the
coverage gaps and the job that produced each table.

These carry the comparison past the pilot, as
[Where each comparison runs](../../investigations/carried-invariants/README.md#where-each-comparison-runs)
divides it. [prepare.sh](prepare.sh) stages the instruments in the same
scratch copy; the repository's compiler has none of them.

- [probe.rs](probe.rs) becomes a child of the compiler's invariant module,
  and [probe.patch](probe.patch) has the walk call it: the carried set
  function records, while a test has started the probe, the line of the
  boundary function that asked (by `#[track_caller]`), the point the walk
  was at, the root type, the prefixes visited and the ordered list. The
  probe also dumps the owned-part graph of a root in the shape of the
  model's `CarryInputs`: each type instance, its steps in order with
  their targets, and its declared invariants with their own bound
  variables. A rank is the invariant's place among its type's
  invariants.
- [extract.rs](extract.rs) becomes a child of the adversarial invariant
  tests, so that it checks that fixture's own programs as its tests
  compose them. `carry_extract` checks each input of
  [inputs/list.tsv](inputs/list.tsv) with every form observed, walks each
  form again under the compiler's one derivation with the probe on, and
  writes JSON lines: each carried set, each written root (the roots the
  function's and its callees' signatures name at each boundary position,
  apart from the walk), each form's draft answers and work, and each type.
  `carry_calibrate` runs the boxed fork `Fork<T: drop> { left: Box<T>;
  right: Box<T>; }` at the depths `CARRY_CALIBRATE` names, with and
  without a leaf invariant, and writes the walk's prefixes and outputs,
  facts at entry, carried goals at each call, the derivation's
  work and the allocation requests and bytes of enumeration, lifting and
  the whole walk. The hosted workflow invokes `prepare.sh` with `build`,
  `pilot`, `extract` and `calibrate` separately, using one scratch directory.
  Only a measurement with `CARRY_ELAPSED` set requests elapsed samples.
  The argument to `graphs.py calibration` after the dump is the same
  comma-separated list of depths as `CARRY_CALIBRATE`. Missing rows,
  forms or calls and incomplete derivation counters fail the comparison.
- [graphs.py](graphs.py) uses Python's standard library to read the dumps,
  the scratch sources for caller locations and the indexed-store source
  for the binding control. It reproduces the walk on
  every recorded root (list and prefix count), reconciles the written and
  carried roots both ways, runs each arm, computes each candidate's
  thresholds, generates the synthetic matrix and the Lean file for the
  model, and checks four mutations of each dump: a dropped step, merged
  instances, a reordered declaration and a lost site. A falsifier the
  investigation fixed is printed as `CRITERION holds` or `CRITERION
  FAILS` and leaves the exit status alone, which only a fault of the tool
  or a mismatch sets.

The mixed-binder control has a declaration with two binders below an
index, and a field there leading through one more index to a declaration
with none. Only the second fits. The pruning search buckets the minimum
remaining cost by binder count, so a path to a cheaper declaration can
improve a node before its predecessors use that cost. The blocked fork
control puts a fork below a declaring node, with every leaf leading back
to that node. A second field of the root reaches the same declaration
independently. Each bounded walk must find both items without expanding
the blocked fork. On a cyclic graph both check completions with the
prefix's nominal types excluded.

With `CARRY_COMPARE` set, extraction replays each form on fresh state.
Calibration always does so. One replay reverses each level of the walk
and restores path order by a stable sort. Another caches the list for
each root type within that form. The third shares a derivation result
only among equal goals at the same point in one batch of draft carried
obligations. The batch publishes no intervening facts. Each answered
occurrence keeps its own outcome and payload. Compare the whole result
of the fact sources, including selected exits and repairs. Report work
and hits separately.

Each list's `questions` links a goal to its item ordinal, hence to the
original path, declaring instance and rank. Record the program point,
sequence within the form, record or draft status, the complete goal
given to the derivation and whether it answered. Compare these typed
values across replays before rendering them. A declined clause retains
its binders, guards, conclusions and bound values. The pilot also
compares the actual declined goal with the earlier recording. In the
negative runs `CARRY_ALTER_CLAUSE=guard` adds a false guard and
`CARRY_ALTER_CLAUSE=root` clears the roots in the reversed walk only.

[inputs/sharing.wf](inputs/sharing.wf) passes the same pair twice at one
call, changes one field and repeats the call. This separates reuse within
a batch from reuse across a write.

[inputs/derived.wf](inputs/derived.wf) holds both range controls' declaring
types in one struct, and [inputs/shapes.wf](inputs/shapes.wf) the shapes the
synthetic matrix names that the corpus inputs lack: equal and distinct
generic arguments, an array of boxed nodes whose element holds the same
array type, a cycle a prefix blocks, and three subscripts.

## Retrieval routes

A deterministic reading needs no measurement: [prepare.sh](prepare.sh), run by
hand on a Linux host, writes it to the report. An
elapsed reading on the NUC needs a measurement request with
`publish_details=yes`. [prepare.sh](prepare.sh) writes the report to
`$MEASURE_SCRATCH/../details/carry-pilot-base-prepare.txt`, which the
[workflow](../../../.github/workflows/measure.yml) publishes as
`measurement-details` after timing succeeds. A job of this repository
with `actions: read` can download another run's artifact by run ID:
[job 155861333697](https://github.com/Ming-Research/Whitefoot/actions/runs/50513032454/job/155861333697)
downloaded slice 1's `measurement` artifact and printed the same CSV and
digest as above. The [calibration details](#elapsed-controls) use this
route for the separate samples.

## Supplementary observations

The [supplementary convention](../../investigations/carried-invariants/README.md#supplementary-accounting)
defines the new units. In the synthetic tables a leading `+` identifies
a previously uncounted operation. Summing the other components must
reproduce every historical refusal total in [first-graphs.txt](first-graphs.txt).
For the empty comparison, consumption excludes reverse adjacency and
supplementary setup. The arm's decision includes both. In a ratio row
each position compares one depth with its successor. A dash marks
missing evidence. The tool tests the inequalities on integers.

[sweep.sh](sweep.sh) runs the new lift controls and the deeper rows in
the same scratch build. In each calibration object `lifts.sites` lists
consumer, [block, instruction], direct count and nonempty count in order
of first invocation. The `records` points identify the direct obligations
and `launches` the calls. The isolated `lift` sample still measures
allocations. [first-sweep.jsonl](first-sweep.jsonl) has no actual lift
observations and must fail the current completeness check. With
`CARRY_DUPLICATE` set, the first claim is lifted twice in the original
observation interval. The second walk for the allocation sample runs
with recording off. The duplicate must change just the first claim's
count and the corresponding total.

[boundaries.sh](boundaries.sh) runs [transitions.py](transitions.py)
with the compiler and graph tool. Each digit of a case names one leaf
type in field order, so `0001` and `0100` have the same multiplicities.
The latter also reverses declaration order. The suffix `extra` adds an
unreachable type. Split two-field roots at K = 1 and larger ones at K = 2.
The minimal programs have a single reference boundary
besides the entry point. The whole and split variants also have a caller
that preserves all fields and one that changes the last value to 31.
The comparison checks field identities in the extracted type graphs,
ordered results and the refutation at the last field. Its negative
control redirects the first field to the second in a copy of the dump.

For the generated callers, the fork and the derived holder, argument i
refers to caller parameter i. Resolve each expected field against that
parameter at the launch, including the write in `last_bad`. Compare
the resulting relation with the actual claim. For a clause compare
the entire lifted clause, point and root version with its bound value.
Only then map the local field back to the original owner's ordinal
and compare the problems in order. This keeps state-local value numbers
out of the comparison between programs. In each dump the answered
draft goals must also match the answers' claims and points in order.

The additional [fork](inputs/fork-split.wf) splits the two branches
of the declared depth-two calibration input. Compare the field names,
declarations and answers at both entries and both launches in order.
The [nested](inputs/need-split.wf) and [payload](inputs/twice-split.wf)
trials expose limits of splitting. Print their paths and compare them
with `fixture-need` and `fixture-twice`, including the original variant
guards. Field names alone cannot establish that two tags agree.
The [comparison excerpts](rewrites.txt) retain the 21 input rows,
declaration counts, additions to [model.tsv](model.tsv) and
[transitions.txt](transitions.txt), and the paths, answers and work
of these trials. The source of `fork-whole` is `fork(2, true)` in
[extract.rs](extract.rs). The two original fixtures include the
adversarial test's shared declarations. Their byte counts include
those declarations. In the excerpts the digest lines use paths
relative to the checkout for sources and to the dump for observations.

[downstream.sh](downstream.sh) takes a checkout at the repository pin,
prints the module graph digest and a digest of the sorted source
checksums, and checks the named entry. The probe records the entry
composition separately from the ordinary verdict. Each module verdict
has a separate instance inventory. Combining its local identifiers with
the composition's would conflate different types.

### Borrowed forms and instance identity

In [the first inventory](inventory-observations.txt) and
[the reconciled positions](resolved-positions.txt), paths under
`research/` are relative to the checkout. Paths under `carry/dump/`
and `dump-*/` are relative to the runner's temporary directory.

[stream.rs](stream.rs) lends the extraction one function's analysis
form and the checker's tables until that observation is complete. This
removes the original recorder's copy of the unit's inventories per
function and its separate state and derivation exercises. The calibration
still keeps two functions and rebuilds their states for replay.

[inventory.rs](inventory.rs) follows #1095's `expansion.rs` at
`31abf224faeb5b7c556e8179d79265a2cc647963`. Count resolved syntax
nodes before expansion, with the prelude, once per checked unit.
Record each function's declaration, source file and byte offset, its
ordered argument term and the symbolic or concrete analysis in which
the form is visited. Function arguments recurse into the supplied
declaration and substitution. Constants retain their type and derived
operations. Keep the region axis when present. Each term references
earlier terms by number. Source nominal declarations and their actual
arguments identify the nominal nodes of the owned graph. Compiler-owned
types outside the modeled constructors keep their unit-local identity
and appear under `opaque`. Numbers in separate dumps are unrelated.
The position comparison uses signatures from the same inventory,
including supplied callees without forms. A missing type still owes a
matching position of the same kind at that point.

The `binding` rows record a named group's declaration and member site
with the selected function term. A `use` records a generic call, a
function supplied to a signature slot, or a call through that slot.
Keep the symbolic and concrete discovery passes separate. Call rows
link the caller and callee terms to each expanded argument's slot,
term, written occurrence and supplying source. Each source location
keeps the logical file, byte offset and syntax path. Check each argument
against the ordered substitution, join group members by declaration
and member site, and report requested function keys outside the
signature snapshots. Repeated requests remain visible.

For declarations in the union of the observed root graphs, count each
instance and rank once. Check the ranks before using array positions,
and distinguish formed declarations that occur in at least one list
(including direct items), formed declarations never reached on an
eligible path, and failures of declaration formation. A list containing
the last kind cannot establish a threshold. This differs from an
unformed goal in a function, which can occur even for a fully formed
declaration.

[problems.rs](problems.rs) uses the derivation tests' quotient family
and typed values. Reusing by claim alone loses both an unrelated
contradiction and the change from 256 to 257 instances. A new batch
at the same point starts with no reusable answers. The focused command
also runs the compiler's separate two-round, ceiling, repair and named
lookup controls. They exercise those stages in isolation. The carried
range goal itself still has no answer.

### Elapsed controls

[elapsed.sh](elapsed.sh) prepares separate builds using [meter.rs](meter.rs)
and [plain.rs](plain.rs) on identical sources. A hosted smoke comparison
requires identical non-allocation observations and no elapsed samples.
Null allocation fields in the control indicate an absent instrument.
The NUC request alone sets `CARRY_ELAPSED`. For each measurement double
the metered build's batch from one invocation until it takes at least
1 ms or reaches 65,536. Replay that sequence of warmups in the plain
build. Each phase stores the batch count followed by eleven durations
in ns including disposal of results. Report the minimum, median and
maximum per invocation. A run without the same source digests, batch
sizes and answers cannot establish a cost. Compilation, source checking,
the three replays and the timing CSV's control command are outside those
intervals. The details include the generated sources, instrument digests,
run ID, toolchain pin, candidate revision and checksums of the rows.

At `0ea8d19d408c64d76aa6c1e03a911598798fa29e`, request
`firn-check-time` with `arguments=carry-pilot=calibrate`,
`publish_details=yes` and wall resolution 0.5. The dispatch belongs
only to that experiment. The [measurement](https://github.com/Ming-Research/Whitefoot/actions/runs/50562378569/job/156015672055)
used base `1dd59ab28efa25206236f4c159b104c1cec2655d`.
The [retrieval job](https://github.com/Ming-Research/Whitefoot/actions/runs/50564465329/job/156022186427)
at `2408a09a2` compared all 18 rows of [measurement.csv](nuc/measurement.csv)
with the engine's copy and checked the [slice](nuc/slice.txt), the
[file manifest](nuc/files.sha256) and the [instruments](nuc/instruments.sha256)
at the measured revision. The CSV times the separate ordinary compiler
check of `pilot.wf`. Only [meter.jsonl](nuc/meter.jsonl) and
[plain.jsonl](nuc/plain.jsonl) hold the fork samples.
The `paired nuc 0,1 elapsed` command of [graphs.py](graphs.py)
reproduces the [comparison](nuc/comparison.txt) in CI.

### Positions with no observed list

The signature inventory reads entry and exit positions, launches and
deliveries (including a bound start's matching await), constructions
and holds directly from the forms. Give each a form-local ordinal.
Count the bundle root once and partition all other syntax nodes and
file bytes by record, including the PRE-1 records. The module graph is
an input to composition and has its own size and digest.

For each reference argument independently ask the state for a unique
convertible window and the type at its path. An unavailable window or
path type leaves the signature position in the dump with that reason.
The same applies to a missing checked value type or unreachable
block. Record the signature's potential contribution separately.
Match by form, boundary role, point and original zero-based parameter
slot. The result, constructed value or held content uses slot −1.
Check the type when known. Each gap consumes no observation. A missing
signature cannot excuse an absent slot. Keep the proof instruction
and the boundary it guards separately. Check the target against the
analysis form and reconcile the full list of slots for each additional
consultation independently of the walk at the boundary.

### Independent deep requests

`CARRY_NEED_ONLY=1` keeps the unchanged two-call input and the same
source check and records. It requests only the entry function's
observations and its three replays. Use `graphs.py need-only` with
the full requested depth list. It rejects a mixed series, and the
ordinary calibration validator rejects an entry without its caller.

For the separate depth-ten retry `CARRY_PARALLEL_REPLAY=1` lets the
three comparison walks share the immutable form on three processors
after all the individual samples. Each walk has fresh state and a
thread-local probe. The depth-one control compares the entire recorded
row with the serial run. Neither option runs with elapsed sampling.

`CARRY_ISOLATED=1` measures only enumeration and one lift per item
on the owned parameter of `pass`, after the same source check. It
writes a separate `isolated.jsonl` for `graphs.py isolated`. The
completeness check rejects those rows as a substitute for either
function's walk. Match the first five positive allocation readings
against the complete observations in the same job before relying
on this control at deeper levels.

`CARRY_PROGRESS=1` prints entry to the lift at powers of two for each
consumer and point in the original walk. These messages can locate an
interruption. A message precedes the result of that invocation and
cannot establish an answer or replace a completed calibration row.
