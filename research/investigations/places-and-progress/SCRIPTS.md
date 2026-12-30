# The hardest Firn case is a script inside a transaction

[Overview](DESIGN.md) · [Firn](FIRN.md) · [Wait proof](PROGRESS.md)

This is a proposed stress test. It deliberately exceeds the inspected
implementation. [Firn's investigation](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/research/investigations/script-engines/README.md#L118-L157)
records the desired witness. Some
[network cases](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/tests/network.rs#L5472-L5543) distinguish the direct
path from the unimplemented transaction path.

```text
A                                 B                    C
MULTI
SET before 1
EVAL_RO "while true do end" 0
SET after 1
EXEC
                                  SCRIPT KILL          observe the pair
```

The target has B successfully stop the read-only script. A finishes the
transaction with the two SET replies around a script error. An ordinary
observation of the pair cannot see the intermediate dataset. The first SET
in the outer transaction is not the first write of the script. A single
flag for the whole transaction gives the wrong answer. Run this with one
driver as well as many.

## Why three attractive answers fail

1. Run EXEC to completion in a finite reaction. It cannot return to service
   the kill in the example.
2. Treat each script command as an independent ordinary database reaction.
   An intervening read can observe a partial EXEC.
3. Run on another thread and discard the losing computation. An effect may
   already have occurred. The other worker can still touch live storage or
   have the only access to a held resource. A single driver still needs a
   valid execution.

The inspected [whole-map path](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/scripting/entry.wf#L510-L538)
and [declared-key path](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/scripting/entry.wf#L578-L616) can resume
after a write with the maximum unsigned 64-bit budget. The
[pinned Halo VM](https://github.com/Ming-Research/Halo-wf/blob/4a03a89002baf9090aec4e773626bea92b50a895/lib/halo/vm/module.wfm#L103-L107) names that value
`unlimited`. Its [budget check](https://github.com/Ming-Research/Halo-wf/blob/4a03a89002baf9090aec4e773626bea92b50a895/lib/halo/vm/state.wf#L752-L763)
skips decrementing it. Even [saturating retry growth](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/scripting/entry.wf#L686-L701)
cannot serve as a proof of finite slices. The
[current kill path](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/scripting/entry.wf#L743-L759) counts kills
while scripts are running. These observations are from reading source.
They do not establish the stronger arbitration behavior below.

## Back up one step. What must stay together?

The data history of the outer operation must remain isolated. The control
history has to stay accessible while that operation is in progress.
Represent both in the service's ordinary state. As an initial, deliberately
conservative path, admit one long operation on the whole dataset. This
is a choice for the rare hard case. It must not force all ordinary commands
through one exclusive admission point.

```text
Data     = Open(store) | Busy(store, invocation, continuation)
Control  = Idle | Running(invocation, script, phase)
phase    = BeforeWrite | KillAccepted | WriteAccepted
```

1. In the reference execution a step changes which code can use the store.
   The same store becomes part of Busy. It need not move in memory. Continue
   to take control events, including disconnection, shutdown and relevant
   I/O completions. Do not wait for a client to leave while that client
   needs the pending operation to finish.
2. Keep the outer operation's working state out of ordinary data observations
   until the decision. Busy can denote an exclusively selected store updated
   in place, with a separate log of the protocol's pending outputs. It need
   not copy the dataset. Reads used by expiry, snapshots, eviction, scripts
   and diagnostics also need an explicit permitted view. A control handler
   cannot call back into data that needs the control event to progress.
3. Execute a finite slice of the interpreter and retain its continuation as
   data. Use a genuinely finite budget with no unlimited sentinel, account
   for all unbounded control-flow paths and every called native operation.
   A budget over bytecode alone cannot bound an uncooperative host function.
   A compiler can fuse short steps if control still gets the promised service.
   On a single driver even a loop with no I/O must return to dispatch.
4. Order the **script's** first accepted WRITE and a kill of that invocation
   through the same control state. Validate invocation identity before
   changing it. Couple write admission, the phase decision and permission
   for the first write. No gap may allow both a successful kill and that
   write. A short finite step can implement the decision. A single-word
   claim is possible only if the other conditions are stable or protected.
5. After a successful kill, produce the script error and resume the outer
   command sequence. Preserve the effects the protocol requires. Finish
   the outer operation, place its recovery records and ordered reply,
   expose the result, then admit other data work. Keep the original
   request's obligations until its own terminal condition.

| First decision for the same live script | Required consequence in this experiment |
| --- | --- |
| Kill before first accepted WRITE | Record the kill, eventually stop the killable invocation, never accept its first WRITE. |
| WRITE accepted before kill | Refuse that kill as unkillable, even if the accepted command changed no data. |
| Script finishes first | A stale kill cannot affect the next invocation. |
| An internal retry or change of footprint | Keep the same externally observed control decision. No replay of a published effect. |

A script's accepted WRITE, actual mutation and an earlier write by its outer
transaction are three different facts. A no-op `DEL missing` and a lazy
expiry during a read pull them apart. [Firn's control study](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/research/investigations/script-meta-free/README.md#L647-L668)
also identifies the separate question of pooled invocations. The table covers
one identified invocation. It does not establish an all-or-none kill of a
group. Keep one long-operation slot for the initial oracle or prove group
arbitration separately. A naive loop over independent claims can partially
succeed. The exact wire responses and allowed behavior while busy still need
reference checks.

### Do not merely rename a lock

Busy is logically an exclusion interval. Returning to dispatch releases
processor time. It does not release exclusive use of the affected dataset.
The difference is testable. Control must have its own available admission,
parsing, scheduling, result storage and delivery path without data admission
or capacity held by the blocked work. It must never need to acquire the
very state that it is trying to interrupt. On a full command queue, reserve
a way to process already admissible control requests or state the admission
limit. A control request behind a blocked command on the same FIFO connection
cannot be assumed to jump ahead. The witness uses another connection.

**Closing access belongs to the parallel implementation.** Before changing
the store's use, close new data entry and drain the finite work already using
it. Try reusing the map's existing whole-table coordination. See
[`enter_keyed` and `wf_cmap_hold`](../../../compiler/src/backend/concurrent_map.c)
for local activity publication and the gate. Under that coordination, publish
the changed mode, then release the physical protection. Every entrant must
observe the mode under the same protocol. Prove the entry race, release,
memory ordering, resize and all paths through metadata and the event hub.
Never hold a spinning gate across slices. If one worker must run a current
user before closing can finish, allow that worker to do so.

Memory admission, reservation of a queued Apply and active access are
different events. Suppose a Head turn admitted a command but Apply is still
queued. Counting that command as active while forbidding it to start would
prevent Busy forever. Yet merely passing over this command fails too.

**Entry invariant.** Consider an accepted X with Apply pending. A script
overtakes X, accepts a write and then runs forever. Control is available
but cannot end the script. X has lost its only route without a shutdown
ever occurring. Before making the data unavailable, stop new admissions
that would create such waits. Let existing requests that still need this
data finish their finite data work while entry remains possible, or prove
a legal independent route for each one, such as a permitted busy response.
Include other obligations such as a pending rewrite decision. Only then
close physical entry and drain the users already inside. Require a finite
path out independent of the closer. Recheck the invariant at the switch.
Preserve or recheck any earlier admission evidence as the protocol demands.

If an older operation can neither finish independently nor be refused, the
long operation cannot enter this mode under the proposed wait guarantee.
Also check the closer's own route to a decision. Blindly delaying the
closer can move the same problem to a different client. A practical policy
might reserve this mode or refuse the new operation before acceptance if
the application allows that outcome. Whether that preserves Firn's required
observations is an open compatibility test.

**Control visibility is selective.** Suppose an append failure arrives after
the first SET but before the last. [EXEC's health check](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/commands/transaction.wf#L349-L362)
runs under a common metadata hold, while
[script admission](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/commands/script.wf#L2317-L2341) distinguishes the
first accepted WRITE. Collecting an outcome cannot silently change the
metadata observed halfway through a previously indivisible decision. Retain
the outcome in protected completion storage and publish it at a position
allowed by that protocol. Reserve room for doing so and keep the control
path independent of the data path. If the contract requires earlier
publication, the application must define the allowed interruption and its
effect on recovery. Include that interleaving in the oracle.

If ordinary data requests wait on Busy, include the dependency in the wait
proof. A running but nonterminating script supplies no finite release route.
Where the protocol permits it, reply busy after the specified condition with
an independently deliverable indication. Otherwise withhold admission or
expose the weaker progress promise. Silently relabeling blocked clients as
external waits would invalidate the proof.

## Recover parallelism only where it pays

Start with the whole-store path for a dynamic script or EXEC. Ordinary
short keyed operations still need the [direct path](SERVICE.md). Then
compare two refinements.

- Acquire a conservative declared selection. On discovering an undeclared
  key, finish a provably invisible attempt and retry under the larger
  selection. [Existing rollback](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/scripting/entry.wf#L644-L671)
  restores entries, stamps, reply offset, random state and VM configuration.
  Also check delayed publications, script control state, expiry, memory
  sampling and log sequence. A retry after an externally accepted first
  WRITE cannot clear that decision. A retry that could produce an
  incompatible script history is forbidden. Choose the broad path from
  the start if the proof is unavailable.
- Run on a protected snapshot, stage private changes and validate all reads
  including absence and scans. Bound retention and conflict retries. On
  conflict switch fairly to the broad path *before* any irreversible
  decision. Killing or retrying must not duplicate a push or log record.
  Account for memory and pressure from a retained old version.

Making every script global sacrifices concurrency on disjoint keys.
Making every operation speculative can sacrifice memory and tail latency.
The direct path, the fallback and their coordination need one comparison.

## One unavoidable choice

Suppose a script accepts a write and then computes forever. Require that it
cannot be killed, that no partial operation becomes visible, and that normal
shutdown must finish only after this operation has completed. These
conditions cannot all hold with guaranteed finite shutdown. More workers,
preemption and a different lock cannot finish that computation.

A conservative candidate preserves isolation and the specified kill policy,
keeps control service live, and makes graceful drain conditional on the
completion of such work. A forced process stop is a separate outcome with
a recovery contract. Alternatives are an explicit bounded-script policy
with specified effects at exhaustion, or a different rollback contract.
Neither is silently compatible. This is an open product decision. If the
required B theorem demands a finite release for a waiter on such a script,
no program relying on that waiter qualifies without a genuine refusal or
escape path. The example is a reason to test the scope of B before adopting
the design.
