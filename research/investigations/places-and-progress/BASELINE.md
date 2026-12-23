# What would break if we removed a construct?

[Study](DESIGN.md) · [Bindings](PLACES.md) · [Trials](TRIALS.md)

**Research assessment.** Keep automatic overlap optional. Keep a way to
start a call whose caller must continue before the call finishes. Make
the point where the caller must wait easy to see. Keep a way to say which
shared changes take effect together. Test changes to these choices separately.

This reads Whitefoot at `fc02e246da112feb0686d8a7eaa121cb5a0d9f27` and
[Firn](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/whitefoot.pin) on its pinned compiler
`fdb30312b4ce58362454e8f72cf9c5b684a221af`. The [active rules](../../../spec/kernel-spec.md)
and [draft](../../../spec/next/kernel-spec.md) are distinct. The source
examples and deductions below use the active rules unless marked otherwise.
No replacement has been built or timed here.

## What one worker has to do

Give one producer and one consumer an empty queue with one slot. The producer
puts two values in order. The consumer takes two. The result is fixed.
Running the producer to completion first stops at the second put. Running the
consumer first stops at the first take. A single worker can put, take, put,
take. Both loops are finite. The program requires interleaving even with
private input, no host I/O and no choice of final answer.

The [existing program](../../../tests/programs/shared_objects.wf) uses eight
slots, four producers and four consumers. The [original investigation](../io-model/CONCURRENCY-MODEL.md#2-why-compute-parallelism-is-sequentially-equivalent-and-io-is-not)
also gives a different case. A read in a second context can see the old
shared value before a writer takes effect. Automatically starting a call
can change a result even when every call returns.

| Question | Active answer | What a replacement owes |
| --- | --- | --- |
| May the implementation speed up computation? | PAR-1 and PAR-2 allow overlap after the required checks. A missing permission leaves sequential code. A waiting call excludes the containing member. | A proof of permitted overlap. Ordinary acceptance and the sequential path must survive a missed optimization. |
| Can this call wait? | WAIT-1 puts `waits` in the signature. An ordinary call stays in its caller's context. | A way to suspend without stranding unrelated work. |
| Can the caller continue before this call returns? | WAIT-3 starts another context with value arguments. The starter continues and must join at a specified point. | An independent lifetime for the arguments and a defined join on each exit. |
| Who can reach the same state? | SHARE-1 gives several handles to one object. The last handle's end governs its state. | Identity, access authority and release, even if the caller no longer holds a handle. |
| Which changes must others see together? | SHARE-2 and SHARE-3 give all target-state accesses of an atomic statement one effect point. A guard must hold there. | No half-visible update. A waiter must be able to let its enabler run. A decision cell has its own separate effect point. |

WAIT-2 makes progress conditional. Each context must keep reaching a wait
or completion after finitely many steps. A pure loop that never waits falls
outside this premise. The usual stdout write, `write_once`, itself waits.
The [backend test](../../../compiler/src/backend/tests/parallel.rs) named
`a_waiting_helper_is_never_handed_out` excludes it from compute handouts.
Neither bare sequential code nor adding a start promises that an unrelated
print will get past a CPU loop that never yields. Freedom from local
deadlock remains a [separate goal](PROGRESS.md).

An alternative would make independent progress the default for every pair
of disjoint accesses. Two calls on connections selected by indices show
the cost. If they must progress independently whenever the indices differ,
a missed proof can no longer justify serializing the calls. The implementation
needs another way to tell them apart or the checker must refuse the program.
Keep this as a separate proposal. The queue example only calls for explicit
concurrency where one activity depends on another's progress.

## Where a name changes progress

In [this deadlock case](../../../tests/programs/deadlock_loop_join.wf) the
producer result is unused. Its binding still makes the loop join the producer
at the end of the iteration. The queue fills. The consumer after the loop
cannot start. The [test](../../../compiler/tests/programs/contexts.rs)
`a_deadlock_report_names_the_guard_and_the_implicit_loop_join` expects the
runtime to report both waits.

Removing just `let producer =` would let the starter reach the consumer.
This is a deduction from WAIT-3. A bare start joins on leaving the function
activation. A bound start joins before the first later statement of its
block that names the result or contains an edge leaving the block, or at
block end. See the [join planner at the revision studied](https://github.com/Ming-Research/Whitefoot/blob/fc02e246da112feb0686d8a7eaa121cb5a0d9f27/compiler/src/semantic/permission.rs#L963).
The [echo server](../../../tests/programs/tcp_contexts.wf) depends on the
bare form across successive accepts. Firn [fires cancellation before using
a bound result](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/server/promoted.wf#L83-L92).
A uniform early join breaks one use. A uniform late join must still account
for result use and cleanup. The question worth reopening is how a reader
sees the join point.

## Keep the measured execution paths in view

Firn's [regular build](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/Makefile#L107-L144)
and [LTO build](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/Makefile#L269-L274) omit `--par`.
The network test builds enable it. The compiler
[defaults to overlap off](https://github.com/Ming-Research/Whitefoot/blob/fdb30312b4ce58362454e8f72cf9c5b684a221af/compiler/src/bin/whitefootc.rs#L2306-L2327).
Firn [accepts connections](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/server/server.wf#L1235-L1272).
Each [serve call](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/server/server.wf#L526-L710)
receives and processes requests on its connection. Any ready-set design
should first reproduce that path without a central request dispatcher.

- The [compute runtime](../../../compiler/src/backend/sched/core.c) can
  execute another task on the current native stack while joining. The
  [emitter](../../../compiler/src/backend/emitter/parallel.rs) can run a
  refused offer inline. A nested wait here could leave a completed read
  below another read that never completes. The [stack example](../io-model/PARK-ON-MISS.md#0-the-schedule-that-motivates-this)
  shows how.
- A [start](../../../compiler/src/backend/emitter/contexts.rs) has no such
  refusal path. The [driver](../../../compiler/src/backend/completion/bridge.c)
  puts a context with resumable frames on its local queue. An idle driver
  can take ready contexts. The worker that resumes a frame supplies the
  native stack for the work it runs.
- The [echo experiment](../io-model/WAITS.md#experiment-3-the-resumable-frame-server)
  compared two implementations of the same source on one driver.
  At 19,000 idle connections, `linux-net-bench.sh memory` recorded 38,036
  mappings with per-context stacks and 37 with frames. Resident memory per
  connection rose from 68.00 to 70.01 KiB. Both versions used concurrent
  contexts. These results cannot price a language without starts.

## What a simpler atomic statement has to cover

Firn's [SET](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/commands/strings.wf#L482-L523)
declares `reads(store)` and changes a key. The row describes the caller's
handle storage. The shared state has its own synchronization rules. Two
handles can designate the same object. SHARE-2 requires the checker to
account for that possibility. The statement itself waits, so ordinary
PAR permission cannot use the handle reads to run two such calls together.
The [map runtime](../../../compiler/src/backend/concurrent_map.c) uses
compare-and-exchange in `try_entry` to acquire a cell. That operation alone
does not commit a command and its log update.

The draft's [checker](../../../compiler/src/semantic/check/control/atomic.rs)
refuses both a second target and an index on the target. The block can
select keys through one state. The [earlier port](../shared-state/DESIGN.md#firn-under-one-object)
combined the keys and metadata and took the whole map for key sets.
The draft permits finer locking if outcomes are preserved. The earlier
port shows why disjoint key sets need a performance check.

Firn's production sources contain 11 bare starts and 2 bound starts.
The following counts classify all 234 atomic headers at the pinned source
revision. Each header fits on one line. The two multi-target cells and the single
keyed cell give 103 headers that cannot carry over literally under those two draft checks.
The count says nothing about how often they execute.

| Targets | Whole handles only | Includes a key or key set |
| --- | ---: | ---: |
| One | 131 | 23 |
| Several | 27 | 53 |

Run in Firn to reproduce the counts in row order after the two start counts.

```sh
git grep -hE '^[[:space:]]*(atomic |(let [a-zA-Z0-9_]+ = )?spawn )' 4ae418e0d61dde1d6069189796a4b3193045abf3 -- 'firn/*.wf' |
awk '
  /spawn / { if (/let /) bound++; else bare++; next }
  {
    sub(/ when .*/, "")
    many = split($0, a, / = &/) > 2
    keyed = index($0, "[") > 0
    n[many, keyed]++
  }
  END { print bare, bound, n[0,0], n[0,1], n[1,0], n[1,1] }
'
```

Test three different obligations before choosing the simpler form.

1. Compare SET above with [MSET](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/commands/strings.wf#L837-L909)
   on disjoint keys, hot keys and disjoint key sets with logging on and off.
   Check that other clients can never observe only part of a batch.
2. [Subscribed INFO](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/commands/info.wf#L575-L597)
   holds keys, metadata, the event hub, the script registry and server state.
   Check the snapshot and reply order against concurrent updates and publications.
3. [Receive cancellation](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/server/promoted.wf#L26-L36)
   waits on any of four sources in an empty block. A change must still wake
   on any source, including completion of the receive itself.

## Two independent checks before removing moves and references

Ordinary calls can bind caller storage in the [candidate](PLACES.md).
Two other uses need their own demonstrations.

- [Owned cursors](../../../tests/programs/owned_link_cursors.wf) rebind a
  local name on every step through a list or tree. Reproduce iterative
  traversal and edits with their validity checks. Parameter binding alone
  does not describe the changing local target.
- [Tickets in a queue](../../../tests/conformance/cases/share1-pos-linear-state-queue-hands-tickets-to-a-running-context.wf)
  leave one context, live in a queue, then enter another. The last close
  recovers the remaining tickets. Show where each ticket lives and why it
  is redeemed exactly once. Firn's [accepted socket](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/server/server.wf#L1263-L1272)
  must likewise outlive the iteration that accepted it.

A search of Whitefoot, Firn, Snowghost and Halo for use sites only locates
these questions. A migration needs a checked translation of valid cases
and corresponding refusals of invalid cases, including lifetime, cleanup,
alias and proof failures. A search cannot establish that coverage.

## Fix the comparison before proving it

Active PAR-2 explicitly limits its noncompletion statement to state-place
observations and sends host effects to HOST-1. Draft EXEC-7 includes the
external history in observable behavior. Draft PAR-2 says there are no
more observables after the point an iteration fails to continue. HOST-1
still permits independent host effects there. The [Lean statements](../../../proof/Whitefoot/Concurrency.lean)
`HostEffectsFollowSharedState` and `NonCompletingIteration` allow additional
host events from later members and restrict what state they compare.
The [proof ledger](../../../proof/Whitefoot/theorems.txt) lists both as open.

Choose which external histories are allowed, including for a nonreturning
member. State that relation in the draft and use it as the proof target.
As a small test, compare which events a later independent, nonwaiting clock
read can produce with and without overlap. A waiting stdout write cannot
serve as that test.

## When a caller should use spawn

A direct call to a function declared `waits` stays in the caller's context.
It cannot overlap its neighbor through PAR-1. A legal `spawn` of that call
lets the caller continue to the join even if the callee is still waiting.
A call without that declaration can qualify for automatic overlap, and
[spawning it fails](../../../tests/conformance/cases/wait3-neg-callee-does-not-wait.wf).
These tests use the signature. The [tick example](../../../tests/programs/context_starts.wf)
declares `waits` and simply returns its argument. Declaring a function this
way adds no suspension point to an infinite compute loop.

### Can an optimization change which call succeeds?

For this proposed test assume a process with no active stop listener, enough
handle credits, no other callers and a host that accepts the first request.
In abbreviated source, create the second factory before the two calls.
Keep the first result live through the second call and close every successful
listener afterwards.

```text
other = factory_share(&factory)
a = stop_listen(&factory, &stops)
b = stop_listen(&other, &stops)
```

The [host interfaces](../../../spec/next/kernel-appendix.md) give each
`stop_listen` a write to its factory and a read of the same stop source.
Neither call declares `waits`. The shared read does not conflict and the
two factory places differ. Yet [the runtime](../../../compiler/src/backend/completion/stop_signals.c)
admits only one listener in `wf__stop_listen_begin`. In order, a succeeds
and b gets `ResourceBusy`. If b takes effect first, the winner changes.
The [existing lifecycle case](../../../tests/conformance/cases/sysstop-run-lifecycle.wf)
uses one factory and exercises the busy outcome. The two-factory variant
is a source-level question. No build or run established that a backend
actually reordered these calls. EFF-3 also requires justification for
reordering an observable write.

The [proof plan](../spec-redesign/LEAN-L12.md#two-readings) describes the
model's interpretation. In [Concurrency.lean](../../../proof/Whitefoot/Concurrency.lean),
`MemberReordering` preserves the outcomes attached to origins while it
allows changes to event order. After putting a first again, retaining
`a = ResourceBusy` and `b = Ok` cannot describe this host under the stated
conditions. A proof comparing abstract inputs must also show that the
matching history is legal for the host in question.

**Proposed criterion.** Keep every explicit start and join. Turn off only
automatic overlap in the reference semantics. Each finite observable prefix
of an optimized run must be possible there under the same external conditions.
Check termination and progress separately. For this example, making listener
registration a write to the common stop source would rule out the overlap
using ordinary path checks. A separate test must still exclude moving an
observable operation before an unrelated call that never returns.
