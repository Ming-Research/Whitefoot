# Generic expansion measurements

The [comparison](COMPARISON.md) gives the measured limits for each
program, the counterexamples, rewrite costs, phase and size tables,
retained downloads and reproduction instructions. The record below
keeps the earlier controls and the reasons for excluding failed trials.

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
The reader of that candidate accepts them with the run's revisions,
first round 1 and 6 rounds. Use that revision's reader to repeat this
comparison. The later probe also requires the family and unrelated
source rows, which the pilot did not produce.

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

### A failed comparison after the delivery pilot

Run `50517211962` measured `808558f61fe14cbc74e7fdd3f82a7dc34b8b03fa`
against `5760d17b6b77bd75fc824ed4f3878e7f199e49f5`. The timing job
`155874309937` passed. Run `50518766502`, job `155879153507`, downloaded
artifacts `17322360567` and `17321069915` and the reader exited 1.
The stored oracle reported `complete` where the unit required `accept`.
At that revision the trace reader assigned both the unit verdict and
the latest walk decision to the same variable. The regression input
pairs a unit header with a walk row and checks each field separately.

The diagnostic records also show why a directory of program files
cannot stand in for the [container test bundles](../../../compiler/tests/programs/containers.rs).
The stock check on `indexed-membership-program.wf` alone reported
TYPE-5 at line 126 on `RecordHandle`. The matching test supplies
`indexed-store.wf` first. The exploratory file sweep also separated
the slab client from its membership checks. The comparison below uses
only the two specified bundles, each once. The hash map has changed
since that run, so its source digest must travel with each reading.

One discrepancy in the hash map trace was a missing request for
`HashMapSlot` at site 15433. The site rows name both 15433 and 15435
at byte 606 in `std/collections/hash_map/hash-map.wf`. In the source of
that revision this is one construction, `HashMapSlot<K, V>::HashMapVacant()`.
[Resolution](../../../compiler/src/resolution/engine/roles.rs) records
the variant owner on its pack and the member on the call. The probe
uses the enclosing call as the application for both. No threshold for
a real program is taken from this run.

### Rejected observations from the first complete bundles

In run `50554950534`, job `155992179389`, the regression at `0ff988b92`
failed before timing because a complete walk overwrote the unit's
`accept` verdict. At `4976e99a0` run `50554939010` passed static and the
12 existing controls. Measurement `50555105409`, job `155992657858`,
completed six rounds against `9f5d3cb7c`. The downloaded ZIP digests
matched the two Actions artifact records.

| File | Artifact | SHA-256 |
| --- | --- | --- |
| measurement | 17337062460 | `7353c5ca2db2a36ce6c77a28779a5985fdd75f8c0304731ca83eaaca3ef35e4b` |
| measurement-details | 17337571433 | `f32fe491d2b6778fc0327fdecea320cd67cf96de5c6dc5b8b8c050b39224a672` |

The pilot and fixture comparisons passed. The recorded program oracle
failed on the concrete indexed-membership graph. The TSVs identify four
distinct differences. No K table uses this slice.

* The concrete check forms function-kind parameters' signatures with
  symbolic arguments before activating any executable specialization.
  The observer recorded three extra requests for `Record<T>` in
  `indexed-store.wf` at bytes 9149, 22750 and 24746.
* Selector preflight reads signature types and generic arguments at
  calls. It omits ordinary constructors in bodies, including
  `RecordStore` at byte 7021. A symbolic selector can still activate
  nominal fields, such as `SlabCell` under the signature of `slab_reserve`.
* Firn's `scripting/module.wfm` at byte 1974 requests a
  `ConcurrentHashMap` inside the signature of an interface member.
  Standalone interfaces have no function body in the FN-6 graph.
* In the hash map's symbolic view the observer found 2,387 origin and
  target pairs and the written model 2,415. A renamed instance reuses
  a canonical body's disposition. Its logical operand edges need to
  follow the observed canonical requests under that renaming even though
  the body checker makes no new request.

### Trials stopped before checkout

All four `firn-check-time` jobs below failed in the setup step that
creates the checkouts and scratch directory. Each log shows
`Failed to connect to user scope bus via local transport: No such file or directory`
followed by the [reservation guard](../../../ci/measure-lock.py) refusing
setup. Neither the research controls nor the compiler ran.
These attempts give no verdict on the changed reader, observer or size
table and contribute no samples.

| Run and job | Trial revision | Intended comparison |
| --- | --- | --- |
| [50563413193](https://github.com/Ming-Research/Whitefoot/actions/runs/50563413193/job/156018885184) | `c7a45a3d5` | Pilot with the original reader and damaged downloads |
| [50563448648](https://github.com/Ming-Research/Whitefoot/actions/runs/50563448648/job/156019009431) | `76852da19` | Probe with the original observer and a changed request kind |
| [50563491871](https://github.com/Ming-Research/Whitefoot/actions/runs/50563491871/job/156019141294) | `970cc826f` | Probe with independent kinds and per-request counts |
| [50563623703](https://github.com/Ming-Research/Whitefoot/actions/runs/50563623703/job/156019553833) | `c7a45a3d5` | Repeat of the original reader control |

After the runners' user bus was restored, the same comparisons reached
preparation on 2026-12-20. Both failing logs show the measurement lock
taken in its own user scope and released once the guard found the
recorded cgroup removed from its verified parent. `24fd8ba39` adds only
documentation to `970cc826f`.

| Run and job | Runner | Trial revision | Preparation |
| --- | --- | --- | --- |
| [50592000533](https://github.com/Ming-Research/Whitefoot/actions/runs/50592000533/job/156107754161) | nuc | `c7a45a3d5` | Base replay: the original reader accepted the lost closed nominal, zero concrete work and extra preflight work, and the size table's `window-unrelated` row was shifted; exit 1 |
| [50593676061](https://github.com/Ming-Research/Whitefoot/actions/runs/50593676061/job/156112884439) | nuc-2 | `76852da19` | Candidate: the kind control found 0 missing concrete direct calls where 3 were expected; exit 1 |
| [50592066403](https://github.com/Ming-Research/Whitefoot/actions/runs/50592066403/job/156107957360), [50612687862](https://github.com/Ming-Research/Whitefoot/actions/runs/50612687862/job/156172386090) | NUC | `24fd8ba39` | Passed, then six timed rounds in each slice |

Both failures are the results the original reader and observer were
expected to give. The [next section](#request-kinds-and-event-counts-from-the-compiler)
reads the passing slices.

### Request probe on the same input and the small fixtures

After reconciling the delivery pilot, use `arguments=generic-expansion=probe`
and `publish_details=yes` with the same measurement. Pass `expansion-probe`
after the round count when reading this piece with `check-download`. The
timed command remains the stock check on each side. The candidate's
preparation also uses [a separate build](probe.sh) of the same candidate
revision with the [observation patch](probe.patch), generated against main
at `9f5d3cb7c`. Both builds use the gate profile. Only the temporary copy
includes the observation modules.

For the version that records request kinds at the compiler entry points,
use trial `24fd8ba394b540c272078bb6dd4beafe12a6c010` against
`b3d4e3dd7ac56781697ef654236d682bb17e68c1`. Its base preparation also
[replays the original download](replay.sh). The replay rebuilds this
trial's entry from the [measurement patch](measurement.patch) and one
further hunk and checks its Git blob. The [download controls](download_controls.py)
remove a closed nominal request that shares its destination with a cached
field, change the concrete and preflight event counts independently and
compare the size table with the recorded products. Use the reader from
the trial on its new downloads. The original run in [the comparison](COMPARISON.md)
predates the per-request event counts.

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
| `nominal` | A type application or constructor | The substitution passed to the nominal inventory |
| `field` and `cached-field` | An application in a nominal field | Its first formation and reuse of an already formed field in another view |
| `selector` | A transient symbolic selector or formal signature | Parameter and result types, with separate nominal seeds for field formation |
| `operand` | A window or other operand-directed operation | Its selected substitution before the lookup |
| `cached-operand` | The same site in a renamed body | The canonical body's observed operand request with binder IDs replaced |

Arguments are complete terms. They include nested functions, const
values typed by their parameter, and symbolic const operations with
ordered operands. Named integer constants are read in dependency order.
The argument rows link each written function or binding to the application
and slot that supplied it. Calls to functions without parameters request
no new instance. Unsupported shapes remain visible as `unmodeled` rows.
A unit with such rows is unresolved coverage.

For an operand-directed row the input is the type of the place selected
in the ordinary or canonical body, before the operation projects its
parameters. The graph projects the whole type or element, then substitutes
it at each caller. Only body checking selects these operations. The
selector pass does not request them and a renamed body uses the
canonical check. The observer distinguishes the reused requests from
actual work, including when it reconstructs origin membership.

The `prefix` rows come from a bounded traversal at the first FN-6
capture, before the inventory is available. It includes the symbolic
seeds and follows every kind except the operand operations. The adapter
requires each such target to have no successors. Those operations can
therefore add at most one request per written site per reached caller.
An excess among the producers already disqualifies the limit. A
`continue` result requires checking the remaining leaves using the
ordinary and canonical place types. The comparison runs the unrestricted
compiler for those observations and to test the two walks. The bound
covers the number of distinct substitutions, including those that must
supply the place types. It gives no bound on other body-checking work.

For a separate check of rejection, `deep_source` has no operand sites.
The instrument exits with measurement status 86 from the first FN-6
capture, before discovery and before the complete traversal. An initial
two-level case must stop there before the larger cases can run.
At depths 8, 32 and 96 both orders of Box and Option must stop on the
first K + 1 paths to level floor(log2 K) + 1 for K = 1, 2, 4 and 8.
The reader checks the source offsets of every witness and requires
identical work counters for the same K. Written input size and time
can grow. No large unrestricted run supplies a count to this test.

[The observer](expansion.rs) writes one file per checked unit, since
module verdicts run on separate threads. The first row names the unit's
source files and its outcome. The compiler entry point identifies a
direct, bound or operand-directed call independently of the written
graph. Each phase compares caller, site and target within each kind in
both directions. It reports up to eight examples per kind and direction.
Any difference invalidates the comparison. A control routes direct calls
through the operand recorder while preserving sites and arguments. Each
missing call must have a matching extra operand request.

For replay, each `expected` row identifies a modeled request by kind,
site, caller and target within the phase. Its final column counts
observer events for that identity before deduplication. A binding uses
caller −1. Materialization uses the argument slot in place of a site.
A supply inferred from an argument and a reused field or operand
contribute zero events. The reader matches these rows to the distinct
`edge` and `binding` rows, checks the reuse labels and field counts,
and requires the multiplicities to sum to the phase's request count.
It reconstructs origins from the observed edges, the written seeds and
the lexical reset sites, independently of the model's propagated labels.
A model const error is reported with its site and value, and the
comparisons are skipped for that phase. A rejected unit still writes
its trace.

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

The probe then checks each input of the small input oracles below and the
callback pair with both compilers. The
instrumented verdict must equal the stock verdict. The raw trace of
each unit is delivered as `expansion-trace-INPUT.N.tsv`. The oracles
over them are independent of the model. They give the origins and
vectors of sources, reset, repeated and circuit, the shared Pair nodes,
the CONST-1 rejection at the call of get with value 256, and, for the
callback pair, identical caller edges with a supply of allocate in both
variants. The component rows read the adjacency passed to component
formation and the statement calls collected before FN-9 adds edges.
The controls remove the component edge or introduce an execution edge,
change a limit or decision, remove an instance or origin, change an
origin, duplicate a shared node, drop the terminal error, merge two
vectors, add a caller edge, remove a unit and add a mismatch row.

Preparation records the oracle's result and delivers the data even when
an oracle fails. Only `check-download` on the downloaded files counts
the result as evidence. It requires the recorded result to pass and
runs the pilot oracle, the input oracles and the damage controls again
over the delivered rows.

The real inputs are the indexed membership and hash map bundles and
the pinned Firn and Halo entries. For each, the reader compares status
and output digests of stock and traced checks. Separate invocations
emit LLVM with tracing off. The probe records the input manifest digest,
LLVM bytes, digest and number of definitions. For each accepted input it builds a stock executable and reads the
`.text` byte count with `size -A`. Containers and small programs must
exit silently with status 0. The downstream measurements only build
the pinned entries. They never start a server.

Each program archive contains the raw unit files. The reader checks the
archive digest, membership and summaries, reconstructs the per-source
sets and target unions from the observed keys and origins, and compares
the resulting thresholds with the bounded decisions. The elapsed rows
give nanoseconds per traversal. No graph with a mismatch, unmodeled row
or incomplete traversal can supply a threshold.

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
lowering and LLVM emission. The timers exclude dispatch layout
preparation and writing LLVM to stdout. These small
preparation samples give a first view of instrumentation cost, separate
from the engine's paired check timings.

### Request kinds and event counts from the compiler

Runs `50592066403` (rounds 1 to 6) and `50612687862` (rounds 7 to 12)
measured trial `24fd8ba39` against `b3d4e3dd7` with the two inputs above
and wall resolution 0.2. In both slices the base replayed the original
download with the download controls. The candidate ran its compiler
once more with `EXPANSION_MISLABEL`, which records direct calls through
the operand entry point. The comparison found 3, 3 and 5 missing direct
calls in preflight, concrete and symbolic, each matched by an extra
operand request, and no other difference.

| Run | Artifact | ID | SHA-256 |
| --- | --- | --- | --- |
| 50592066403 | measurement | 17352996785 | `f40b99d337094b0724884c766e6f4e8fa858fce20c0bde13f9d1b61b467715be` |
| 50592066403 | measurement-details | 17352613051 | `7c1e51b0c7070ebf32c951107821938429f6f39c795c7943c6523e4edb238967` |
| 50612687862 | measurement | 17361201676 | `e5217b4d7f246a695a789b31cf8944e8a1eace05cb1b93efa8af84c1e231c00f` |
| 50612687862 | measurement-details | 17361480780 | `11c4382cb989e9f0d843334746437d9e728bc657801fe28796812619277015b7` |

A trial workflow on a commit outside the branch (run `50614590940`)
downloaded the four archives with the repository's token and printed
them. The bytes kept in [delivered/50592066403](delivered/50592066403)
and [delivered/50612687862](delivered/50612687862) have the digests of
the artifact records. Read each slice with `check-download`, the two
revisions above, its first round and 6 rounds. The base, twin and
candidate wall medians over the 12 rounds were 41.227, 41.164 and
40.897 ms. The 95% intervals of the paired changes were −2.57% to
+1.76% for the twin and −3.39% to +0.55% for the candidate. No
performance conclusion follows from this short check.

On these downloads the reader compares every request of the 213 workload
phases by kind, site, requesting key and target in both directions. It
requires each phase's event count to equal the sum of the per-request
counts. This covers 130,304 modeled request identities and 124,787
events. A reused field or operand contributes no event. Six concrete
module phases of Firn and four of Halo request nothing. The fixtures add 75 phases with
975 identities. Apart from traversal times, every count in the 213
phases equals that of run `50558391115`. This includes the request totals,
the edges of each kind, origins, eligible sources, least limits and the
walk and prefix counters. Every cell of the [size table](COMPARISON.md#work-and-size)
also agrees.

The [replay](replay.sh) reads both slices again in CI. On a copy of
the first slice's hash map trace it removes a closed nominal request
whose target a reused field also names, clears the phase's event count
and relabels one direct call as an operand request. The general request
check, which every workload phase passes, must reject each change. Both
slices of the manual pilot at `87ffac54a`, runs `50615440965` and
`50615875927`, passed this replay before timing.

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
| Component edge from forward to allocate under FN-9 and draft CALL-6 | Present | Present |
| Execution path from main through forward to allocate | Absent | Present |
| Entry small under STOR-8 and draft MOD-17 | Accept | Reject at allocate |

## Small input oracles

These expectations apply to concrete instances. Keep canonical symbolic
seeds separate when comparing these projections, and include them again
in the full checking context.

- The [chain generator](evidence.py) gives start and middle one call
  with Box, two with Box, or one each with Box and Option. All three
  start at u8. Single and duplicate have three step keys each and
  respectively two and four step calls. Distinct has seven step keys
  and six step calls. Its four leaf vectors require B(4), against B(1)
  for the two controls.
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
