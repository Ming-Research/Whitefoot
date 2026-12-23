# How to decide whether this works

[Overview](DESIGN.md) · [Proof plan](PROOF.md) · [Firn](FIRN.md)

These are proposed experiments. Source readings and small deductions are
identified below. There is no performance estimate for the candidate.

## Small deductions before building anything

Fix two data decisions DA then DB. Require the corresponding log records LA
and LB to follow their own decisions. These three orders exhaust that small
model.

```text
DA LA DB LB      good
DA DB LA LB      good
DA DB LB LA      reversed log
```

The third order survives even though the data decisions do not overlap.
Attach a position to each record at the data decision and drain in order.
A reserved position also requires handling an abandoned producer. An
unfilled gap can block the drain. Likewise for a subscriber, if S makes its
write visible, E enqueues the reply and P stands for observing the write and
pushing, both S E P and S P E respect S before each. Only the former meets
the intended reply order. These are finite order arguments. They say nothing
about the probability of failure.

A second small oracle needs one outstanding read. Call the production of
bytes C, a cancellation request K and delivery of C to the consumer F.
When C precedes F, the histories C K F and C F K both retain the transfer.
If K takes effect before there is a transfer, the successful C cannot occur
under the pinned contract. Deliver cancellation with zero transfer and wait
for safe storage return. A trace checker that decides by F versus K alone
mishandles C K F.

## The smallest useful prototype

Begin with one connection table, two slots, an independent control path,
one reusable read buffer and one pending command per connection. Use a
keyed store, one bounded writer queue and an outcome slot for each admitted
request. Let a separate timer keep running. Do not require this particular
layout of a production server.

1. Give each request a stable identity while it is owed a result. Track
   responsibility at its current location in the table. A request resides
   in exactly one live phase. Publishing a result and retiring the request
   are distinct if another participant must consume it.
2. Prove a normal path by induction on submit, take, finish, cancel and
   stop. Reserve completion space on admission. For an arbitrary request,
   each transition either preserves it, advances it with capacity or
   discharges it under the protocol. Show preservation for every other
   request without enumerating the entire table. Use natural ranks for a
   writer decision, a client taking that decision and a drain awaiting the
   client. The writer's useful step must not itself need the drain.
3. Implement the same finite examples in the executable reference and a
   checked source fragment. Project actual admissions, wait reasons,
   outputs and program points independently. Compare each legal schedule
   with the oracle. A test of final state alone misses the examples above.
4. Challenge the proof by removing one premise at a time. Missing capacity,
   a stale generation or a dropped answer must fail the relevant check.
   A genuinely independent silent peer is an allowed environmental wait.
   Give a self-pipe a different test. Its producer must be modeled.
5. Only after the connection works, let an optimized worker implementation
   process disjoint commands concurrently. Keep the deliberately serial
   implementation as an oracle. Require one-worker progress and demonstrate
   that unrelated keys can actually run on different workers.

### Negative controls that decide between designs

| Change to a good implementation | Failure that must be exposed |
| --- | --- |
| Forget a branch guard on a later join, or omit the bad arrival | False post-join bound or missing coverage |
| Pass an array and its writable child as independent formals | Broken frame or rejected binding |
| Access a descriptor after resize without storage protection | Invalid access before version validation |
| Run short-circuit operands without their guard | Unproved domain |
| Check every unordered iteration only in the initial state | A later iteration violates its requirement |
| Allow a nonreturning private branch to occupy the only driver | Missed required progress |
| Let a client keep winning each transient free slot | Starvation despite continuous-readiness fairness |
| Drop the last rewrite responder at stop | Orphaned obligation masked by a live timer |
| Alternate two retry labels while both prerequisites depend on one another | False escape from a closed subset |
| Count a queued data reservation as an active user while prohibiting entry | Failure to reach the long transaction |
| Let a potentially endless writing script overtake an accepted command with no independent exit | The earlier command loses its finite route even without shutdown. |
| Publish an append failure inside a transaction whose metadata view was fixed | History inconsistent with the transaction's admission rule |
| Deliver cancellation before a produced read and reuse its old slot | Lost or misdirected bytes |
| Let a command commit but enqueue its reply separately | An observing client's push overtakes it |
| Drain records in completion order | Recovery disagrees with accepted order |
| Deliver a kill only through the data path it should interrupt | The read-only script cannot be killed on one driver |
| Use an unlimited interpreter budget or publish half of EXEC | Control starvation or loss of isolation |

A failed proof is evidence of missing justification. Confirm the proposed
bad execution in the reference or on the implementation before reporting
a product defect.

## Cost and capability

The [historical Firn comparison](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/research/investigations/write-meta/README.md#L391-L482)
studied avoiding an exclusive metadata path on ordinary writes without
logging or a queued expiry. With logging off, eight P-cores and pipeline
depth 16 on its i9-14900K, the recorded medians in thousands of requests
per second were SET 1225 (base), 1209 (same-base control) and 21397
(changed build). For GET they were 21595, 21622 and 21486. The record
reports six interleaved passes and considerable spread in the contended
baseline. This motivates measuring global coordination. Those historical
builds do not measure the current server or this proposal.

Use Firn's [comparison harness](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/research/experiments/redis-bench/redis-bench.sh)
and the same pinned workloads and host setup for all arms. First compare
the existing implementation with itself for noise. Separately compare
a single physical executor, the proposed direct keyed execution and the
strongest existing keyed implementation under identical semantics. Vary one
coordination choice at a time with the same source input when assigning
cause. Compare release settings, compiler versions, resource limits and
input/output histories. Report changes in behavior separately from speed.
Do not claim a win when a benchmark was client-limited or when intervals
overlap the noise of the control.

| Workload | What it distinguishes | Evidence to keep |
| --- | --- | --- |
| GET, SET, INCR, one hot key and dispersed keys | Intrinsic contention versus a hidden central turn | Throughput, CPU per operation, latency distribution, successful claims, retries, cache-line contention |
| Equal-key and opposite-direction LMOVE, MSET, lookups during growth | Deduplication, cross-shard order, resize protection | Result histories, pauses, reprobes, copies, whole-table fallbacks |
| Ordinary and subscribed pipelines, slow readers and a saturated output queue | Independent send progress and capacity | Queue delay, retained bytes, wakeups, response order, cancellation time |
| Logging disabled, enabled, failed, under rewrite and at restart | Mandatory sequencing and recovery pressure | Accepted prefixes, replayed state, pending bytes, admission refusals, sync errors |
| Short scripts, disjoint scripts, undeclared keys and an endless read-only script in EXEC | Admission overhead, isolation and control access | Attempts, retention, control delay, time to drain active users, intermediate observations |
| Snowghost scatter, repeated-key histograms and checked arithmetic | Lost parallelism and proof data | Generated loops, allocation, proof terms and checking time |

Sweep one worker and larger core counts, and pipeline depths 1 and 16 on
the applicable workloads. Include tail latency, memory, driver load and
contention under sustained arrivals. Keep a record of compilation and
proof-checking cost apart from runtime. Give an agent a module interface
without the implementation. Ask it to write a new operation. Distinguish
expressibility, successful authorship with diagnostics, composition with
a separately written caller and runtime cost.

### Conditions for changing course

- If the shortest ordinary SET needs a central exclusive operation even
  without a logical global effect, first inspect inferred paths and the
  map implementation. If the boundary itself forces it, try a direct
  verified concurrent store with one composite operation per decision.
- If every finite handler needs hand-authored continuation machinery,
  compare a compiler transformation of ordinary calls to finite steps.
  Keep the same admission, cancellation and lifetime tests.
- If a wait proof merely shifts arbitrary obligations into opaque code,
  shrink the service interface and require reserved completion paths.
  Do not advertise service-wide deadlock freedom.
- If storage validity for copied descriptors requires a lookup in a hot
  inner loop that cannot be removed, compare an explicitly bounded view
  and a restricted owner transfer on that same workload.
- If a faster safe design wins reliably on a required workload, reconsider
  the simplification. Language surface size cannot decide that comparison.

The next decision should rest on a connected proof and actual Firn
histories and measurements. Retain the current implementation as a baseline
until the replacement meets all three tests.
