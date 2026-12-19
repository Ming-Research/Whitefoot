# Generic expansion measurements

The [comparison and rejection criteria](../../investigations/generic-expansion/README.md)
were recorded in `d38b44bb56906d0fd625c1ee55912a8528bc30fa`. The first
pilot checks the evidence reader and whether CI can deliver its data.

## Negative controls

On 2026-12-12 the manual `firn-check-time` request with
`arguments=generic-expansion=pilot` ran the script from
`58b768300884502041892ef924dba0ed8ae4c6a3` in the base checkout
`0c6b1d3161bc3e87c86fc2b66d347f817c199a98`. Preparation in Actions run
`48990813112`, job `150684675260`, exited with status 1 before timing.
Its 17 diagnostics came from deliberately altered readings in
[negative_controls](evidence.py). The run produced no compiler measurements.

| Altered observation | Errors detected |
| --- | --- |
| Requests | Lost second site for the same instance, spurious third site |
| Origins and vectors | Unrelated eligible source, lost origin, lost vector, enlarged union |
| Decisions | Wrong B and C minima, duplicate witness vector, pending work on completion |
| Callback | Missing component edge, changed caller verdict, spurious execution edge |
| Other readings | Extra step key, duplicated shared child, missed terminal error, missing proof root field |

The self-test keeps these inputs. Each must fail at its intended comparison
and the unaltered input must pass. This checks the reader alone.

## Delivery pilot

In [pilot.wf](pilot.wf) two different call sites request the same leaf.
Expect one emitted entry each for the fork and the leaf. Count public LLVM
entries separately from any internal `.body` definitions, following
[the backend tests](../../../compiler/src/backend/tests/generics.rs).
An emitted entry cannot establish how many times a body was checked.

On 2026-12-12 the `workflow_dispatch` run `49005804254`, job
`150732978902`, passed preparation and timing on the NUC. The request
named `firn-check-time`, `arguments=generic-expansion=pilot`, candidate
`37ad8c5f1b81ef34c0af0524cc82905fa728186b` and a relative resolution of
0.2 for the short checks. The base and twin ran
`c7c0c1d5075b3a3d9275dbe7fc7c6b4de6c5bc20`. The trial script is the
candidate's `measure/firn-check-time`. All three used the candidate's
`pilot.wf` (Git blob `8f570b86e2252dcc241cf8074d80c77d0bc67433`).

The script requires the self-test, a preliminary source check and
separate LLVM emission to exit successfully before timing. Each timed
check must exit 0 with the same stdout as the preliminary base check.
The [18 rows](pilot-wall.csv) are from `measurement.csv` in artifact
`16630042560`. Only `wall` measures the stock gate-profile compiler
checking the source on one core without a program cache. The harness
also reports its enclosing invocation time as `took`.

| Side | Minimum wall (s) | Median wall (s) | Maximum wall (s) |
| --- | ---: | ---: | ---: |
| Base | 0.040210949 | 0.041777 | 0.044643970 |
| Twin | 0.040491160 | 0.042144 | 0.044236993 |
| Candidate | 0.040508925 | 0.041625 | 0.043806462 |

Across six interleaved rounds the engine's 95% interval for the median
paired change was −6.55% to +3.08% for the candidate and −8.70% to +8.24%
for the twin. Both include zero. This sample establishes a time scale
for the small check only. It measures no instrumented compiler.

The diagnostic rows from that run remain unverified. At `37ad8c5f1` the
reader appended them to the preparation step summary. The job log contains the three
preparation messages but none of the JSON rows. The
[harness](../../../ci/measure.py) prints captured output on failure only.
The [workflow](../../../.github/workflows/measure.yml) uploaded just the
timing CSV. The check run's API response had null summary and text, and
the public run page did not show the rows. This leaves the self-test
details, compiler version string, source and IR hashes, IR size and
definition counts unconfirmed. No choice of larger sample rests on
these missing observations.

### Repeating the pilot with downloadable records

Main at `a6accf207b1e555ce6c99c7f86861e3027355a54` has the
[measure workflow](../../../.github/workflows/measure.yml) with the
`publish_details` input, and `firn-check-time` in `wf-agents.toml` opens
it. Request the same measurement with the trial commit as the candidate,
the same 0.2 wall resolution and these two inputs.

| Input | Value |
| --- | --- |
| `arguments` | `generic-expansion=pilot` |
| `publish_details` | `yes` |

Without `publish_details=yes` the workflow uploads only the timing CSV.
After timing, download `measurement` and `measurement-details` from the
same run. Staging or upload may fail with a warning even when timing
passes. A missing file, failed comparison or unavailable artifact
requires repeating the pilot before increasing the sample. Keep the two
artifacts for **each** slice separate from other slices. Each side
writes `expansion-SIDE.jsonl` in the shared `details` directory. It
contains a self-test record and one preliminary check and emission
record. Both belong to preparation. After each timed check exits, the
side appends its round, exit code and the same wall seconds it sent to
the harness. This happens outside `wall` and inside the harness's
enclosing `took` interval. It adds no metric to the timing table.

The [reader](evidence.py) checks the three files in CI at the end of
preparation. To check a retained slice, place the files from both
archives in one directory and invoke
`evidence.py check-download DIR RUN BASE CANDIDATE FIRST ROUNDS [PIECE]`.
Use the run ID, full revisions, first round and round count of the
requested slice. The reader matches the source digest to the fixture
beside the script. It requires exactly one successful check for each
side, piece and round in `measurement.csv` and compares its wall
seconds exactly. Both writers preserve the same float through
[the harness's CSV conversion](../../../ci/measure.py). This catches
mixing in another slice with matching keys and different readings.
The self-test pairs the first timing table with synthetic detail rows
to exercise missing, duplicated, misnumbered, failed and altered checks.
A missing details artifact leaves the diagnostic
observations unverified even when the timing job succeeds.

On 2026-12-19 the `workflow_dispatch` run `50511185345` timed candidate
`546ea27232d45a6f9e7f64470a82eec7a042395f` against base and twin
`a6accf207b1e555ce6c99c7f86861e3027355a54` with both inputs above. The
engine's result names no detail files. A trial workflow on a commit
outside the branch downloaded both artifacts of that run with the
repository's token and printed each file with its SHA-256 and size (run
`50512207262`). The four rebuilt files match the printed digests and
sizes and are kept in [delivered/50511185345](delivered/50511185345).
`check-download` on them with the run's revisions, first round 1 and
6 rounds exits 0.

| Side | Self-test | LLVM bytes | Public entries | Median wall (s) |
| --- | --- | ---: | --- | ---: |
| Base | 17 reader controls, 18 delivery controls, 6 model tests | 26337 | fork 1, leaf 1 | 0.039046 |
| Twin | 17 reader controls, 18 delivery controls | 26337 | fork 1, leaf 1 | 0.039912 |
| Candidate | 17 reader controls, 18 delivery controls | 26337 | fork 1, leaf 1 | 0.041050 |

All three LLVM texts have the same SHA-256, which begins `0e714a67c9bf3ce3`.
The compiler of every side is the gate profile, built with
`rustc 1.102.0-nightly (e25a27c33 2026-12-10)`. Each side checked
without a cache on core 2. The engine's 95% interval for the median
paired change was −0.42% to +6.15% for the candidate and −1.13% to
+11.02% for the twin. The base's refusal record gives 3 discovered keys,
1 expanded key, 1 expansion and 1 queued pair for A, B(1) and C(1).
Run `49029089180` at `6094d579afaf372fb27cc1802e5953f52275f0fa` failed
the same model test with 1 discovered key, because the count read the
expansion cache.

### Request probe on the same input and the small fixtures

After reconciling the delivery pilot, use `arguments=generic-expansion=probe`
and `publish_details=yes` with the same measurement. Pass `expansion-probe`
after the round count when reading this piece with `check-download`. The
timed command remains the stock check on each side. The candidate's
preparation also uses [a separate build](probe.sh) of the same candidate
revision with the [observation patch](probe.patch), generated against main
at `396b3f384`. Both builds use the gate profile. Only the temporary copy
includes the observation modules.

The [written side](written.rs) reads resolved FN-6 edges and arguments
after cycle checking, before the discovery of concrete functions. It
models these request kinds.

| Kind | Written site | Compiler observation |
| --- | --- | --- |
| `call` | A direct call with written arguments | The completed substitution before the instance lookup |
| `bound` | A call through a function parameter or group member | The function argument before it is materialized |
| `supply` | A function written as an argument | Read from the parent's observed destination at the written position |
| `materialize` | Each function argument of a reached instance | The instance's own substitution before materialization |
| `binding` | A binding group's member | The member before it is materialized |

Arguments are complete terms. They include nested functions, const
values typed by their parameter, and symbolic const operations with
ordered operands. Calls to functions without parameters request no new
instance. Nominal applications, operand-directed operations, calls in
postconditions and shapes outside these terms are counted per phase in
`unmodeled` rows. A unit with such rows is unresolved coverage. The
observer does not reconstruct the requests counted there.

[The observer](expansion.rs) writes one file per checked unit, since
module verdicts run on separate threads. The first row names the unit's
source files and its outcome. Each phase compares the observed and
modeled relations in both directions and writes a `mismatch` row for
each difference. It reconstructs origins from the observed edges, the
written seeds and the lexical reset sites, independently of the model's
propagated labels. A model const error is reported with its site and
value, and the comparisons are skipped for that phase. A rejected unit
still writes its trace.

For the two calls in [pilot.wf](pilot.wf), expect two sites for one
concrete caller and two sites each for the canonical and concrete
callers in the symbolic validation view. Each pair must reach a single
leaf key. The prelude contains `ensures` clauses, so selector preflight
runs too (`check_semantics_attempt` in `compiler/src/semantic/check.rs`).
It discovers the concrete calls before checking bodies. The downloaded
trace must include the call from main to fork in all three phases, with
the three written sites and their declaration identities consistent
across phases. Only the call in main is closed by FN-6's lexical test.
The reader checks the complete edge sets against the fixture's offsets
and argument shapes, including the symbolic binder of fork and both
kinds of implicit origin. Every probe also checks that the stock
compiler alone writes no trace.

The probe then checks each input of the small input oracles below, the
callback pair and the hash map program with both compilers. The
instrumented verdict must equal the stock verdict. The raw trace of
each unit is delivered as `expansion-trace-INPUT.N.tsv`. The oracles
over them are independent of the model. They give the origins and
vectors of sources, reset, repeated and circuit, the shared Pair nodes,
the CONST-1 rejection at the call of get with value 256, and, for the
callback pair, identical caller edges with a supply of allocate in both
variants. The hash map program has no oracle yet. Its unmodeled rows
and mismatches are reported as coverage. Eight damaged copies of the
actual traces must then fail their own oracle. They remove an origin,
reset one to another source, duplicate a shared node, drop the terminal
error, merge two vectors, add a caller edge, remove a unit and add a
mismatch row.

Preparation records the oracle's result and delivers the data even when
an oracle fails. Only `check-download` on the downloaded files counts
the result as evidence. It requires the recorded result to pass and
runs the pilot oracle, the input oracles and the damage controls again
over the delivered rows.

The unit count includes the prelude. The terms count includes written
patterns and seed terms. The body count includes retries and excludes
bodyless declarations and renamings. A separate count records renamings.
Analyses and roots count fresh results in both schedule branches,
including repeated analysis. They do not measure final retained proofs
or establish a correspondence with draft proof roots.

Collect the detailed trace in its own emission. In four further invocations
alternate the order of stock and instrumented emission across two pairs.
Compare every output byte against the stock module. Keep whole process
elapsed nanoseconds separate from timers around semantic checking,
lowering and LLVM emission. The timers exclude the rewrite comparison,
dispatch layout preparation and writing LLVM to stdout. These small
preparation samples give a first view of instrumentation cost, separate
from the engine's paired check timings.

## Model controls and refusal cost

The first side builds and runs the [small graph tests](controls.rs)
once during preparation. Their inputs are hand-written projections
with known answers. They test the [traversals](model.rs) independently
of the compiler's extraction of edges. The real programs need the
additional comparison with compiler requests.

The complete traversal computes successors once for each reachable key,
then propagates origins through the resulting graph. The bounded one
starts with the written terms and applications alone. It follows each
new origin at an existing key, reusing that key's successors. Both
retain repeated call sites. Comparing their sets requires translating
term IDs by structure because discovery order can differ.

For the bounded traversal, let S count possible origins, D declarations,
R root records and H the largest number of written outgoing edges of
one declaration. Count all possible destinations of a bound call when
traversing the written graph for eligibility. There are at most S × D
visited origin and declaration pairs in that pass. The pass has no
instance vectors to expand.

A root or a written closed application gives at most one seed key per
origin. Implicit arrivals are charged even when the same key was a seed.
Before the first excess, B allows at most K × S × D distinct implicit
origin and key pairs. A takes K = 1. C allows at most K × S × D implicit
keys, each propagated for at most S origins. Thus an upper bound P on
expanded pairs is S + K × S × D for B and S + K × S² × D for C.
The walk examines at most P × H edges, including the edge that stops
it, and attempts at most R + P × H insertions. Repeat arrivals require
lookup but do not enqueue a second copy. The same bounds cover recursive
resets once the written graph satisfies FN-6.

The work counters in a refusal distinguish three quantities.
`distinct_keys` counts the union of roots and resolved destinations
through the excess edge, including its destination once even when that
key was already a seed. `expanded_keys` counts distinct keys dequeued
for expansion. `expansions` counts dequeued origin and key pairs. The
excess edge supplies a witness without enqueuing another pair. In the
first branching step with one root and two distinct destinations at
K = 1, expect three discovered keys, one expanded key, one expansion
and one still queued pair. The base self-test's `refusals` record keeps
the counters, target and number of witness vectors for A, B(1) and C(1).

Each examined direct edge visits the reachable open nodes of its written
argument pattern once, processing the links of those nodes and the
argument vector. It can add at most one node per visited pattern node.
The operands substituted at parameters are IDs. A bound call selects
one function vector and looks up its declaration in the finite written
target set. Ordered maps compare flat vectors of IDs and use logarithmic
tree searches. No comparison descends into an instantiated argument.
These are bounds on the model given its input graph. They do not bound
source extraction, compiler proofs, or emitted text.

The first excess stores the distinct vectors at that target and one
producing edge per vector. Following first-discovery parents costs at
most P + 1 sites per witness path. A later const error can remain unseen
when this happens. The test for the last error therefore also uses
limits that admit all four input pairs.

## Existing controls

Fast CI run `48991822208`, job `150687922212`, passed all 12 requested
tests at `cb4d25c1e01d0fdd0c1fa25ee672c8210ce30c8c`. The expectations
come from the [active manifest](../../../tests/conformance/manifest.jsonl)
and the [draft ledger](../../../tests/conformance/next/ledger/t4.jsonl).

| Cases | Expected result verified by the existing tests |
| --- | --- |
| `fn6-pos-closed-term-callback-cycle` | Exit 0 |
| `fn6-neg-caller-parameter-in-cycle`, `fn6-neg-permuted-cycle`, `fn6-neg-growing-function-argument` | Reject under FN-6 |
| `const1-pos-operation-value-inside-parameter-range`, `const1-neg-operation-value-outside-parameter-range` | Exit 0 and reject under CONST-1, respectively |
| `stor8-pos-uncalled-supplied-actual`, `stor8-neg-called-allocating-actual` | Accept and reject under STOR-8 in the active cases, accept and reject under MOD-17 in the ledger |
| `fn9-pos-recursive-cross-module-written` | Accept |
| [Hash map program](../../../compiler/tests/programs/containers.rs) | Owned pairs preserved in both lowering modes |

The two STOR-8 cases keep the generic function in the caller's own module.
The [cross-module control](callback/common/modules.wfg) puts it in a
separate module as in the FN-9 case. Copy `callback/common` into fresh
scratch for each variant. Install [uncalled.wf](callback/uncalled.wf) or
[called.wf](callback/called.wf) as `relay/relay.wf` in that copy.
All other files are identical. The following are independent predictions
for this pair. The 12 tests above do not check them.

| Observation | Uncalled | Called |
| --- | --- | --- |
| Caller verdict under MOD-8 | Accept | Accept |
| Component edge from main to allocate under FN-9 and draft CALL-6 | Present | Present |
| Execution path from main through forward to allocate | Absent | Present |
| Entry small under STOR-8 and draft MOD-17 | Accept | Reject at allocate |

## Small input oracles

These expectations apply to concrete instances. Keep canonical symbolic
seeds separate when comparing these projections, and include them again
in the full checking context.

- In [sources.wf](small/sources.wf), the two closed sites in main are s
  and t. The only implicit target is leaf. The two open calls from s
  forward u8 and u16. The call from t forwards u8. Changing just t to
  supply u32 raises the union size from two to three. It leaves the
  largest per-origin count at two. At K = 1 only C on the first input
  can finish. At K = 2 both B and C can finish on both inputs.
- In [reset.wf](small/reset.wf), each call replaces one position with
  u16 and forwards the other. Both edges stay open as written. From
  (u8, u8) the implicit arrivals are (u16, u8), (u8, u16) and
  (u16, u16). The last vector is reached in both orders. The three
  vectors and the original seed make four distinct reset instances.
- In [repeated.wf](small/repeated.wf), the start, middle and leaf
  functions have one concrete instance each. The two distinct Pair
  applications each store two links to one child. Fully expanding the
  leaf's argument in text would print u8 four times.

Combine [circuit.wf](small/circuit.wf) with exactly one of
[unsatisfiable.wf](small/unsatisfiable.wf) and [one-error.wf](small/one-error.wf).
The variants differ in one binder use. The truth table gives the values
delivered to terminal in source order.

| x | y | x × (1 − x) | x × (1 − y) |
| --- | --- | --- | --- |
| 0 | 0 | 0 | 0 |
| 0 | 1 | 0 | 0 |
| 1 | 1 | 0 | 0 |
| 1 | 0 | 0 | 1 |

For zero, the argument to get is 255. For one it is 256, so CONST-1
must reject that application to a u8 parameter. A traversal that stops
at a structural limit before reaching it cannot confirm this prediction.
