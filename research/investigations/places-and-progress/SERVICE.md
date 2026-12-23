# A sequential account of a concurrent server

[Overview](DESIGN.md) · [Waiting](PROGRESS.md) · [Firn cases](FIRN.md)

This is a new candidate. It describes an abstract machine, one possible
library interface and possible lowerings. It has no implementation or speed
result. Examples are pseudocode.

## Start with the point where events meet

The program owns a database, a set of connections, a log and work records.
It sometimes has a choice among independent sources of work. A command from
one connection may come before or after a command from another. Each client
can still require its own command order. The writer can specify **what is
eligible next** without assigning work to threads.

Start with a single physical worker. A blocking read on connection A at the
front of a list can prevent B's ready command from running. Iterating a
permutation of the entire list has the same problem. Split *undertaking*
a request from *handling its outcome*. Leave the buffer in storage that
remains valid. The worker can handle another outcome while A has none.
Return to a connection after an event makes useful work possible.

```text
fn serve(server, driver)
    while live(server, driver)
        event = take_ready(server.ready, driver)
        react(server, event)                   // finite, ordinary bindings

fn react(server, event)
    match event
        received(id, outcome)  => finish_read(server, id, outcome)
        command(id, request)   => run_command(server, id, request)
        writable(id, outcome)  => advance_send(server, id, outcome)
        due(key, deadline)     => expire_if_current(server, key, deadline)
        log_done(id, outcome)  => advance_log(server, id, outcome)
        stop                   => begin_drain(server)
```

In the sketch, `take_ready` and the following call together take one
abstract step. The event is detached data, with stable identifiers and any
input the step has acquired. There is no second writable binding into server.
If detaching is expensive, pass a slot index and operate through server.
A handler can call ordinary functions. It can make many internal updates.
It must restore every published invariant and return to the loop. It can
leave records for subsequent work, including output requests. It cannot
wait inside that step for other work or perform an irreversible operation
that an implementation might have to retract.

### Check finite return across the call boundary

Consider two implementations with the same empty input requirements,
output-only write set and postcondition `n == 0`.

```text
fn a(out n) { n = 0 }
fn b(out n) { loop {} }
```

Both meet a contract about **normal returns**. Only the first can be used
directly as a returning handler. For each dispatch entry condition require
a separate checked summary showing finite return in the function's own
steps, no dependency on another turn or external outcome, and no irreversible
effect outside its decision. A counted loop with a proved bound, recursion
on a decreasing measure and a call to a certified finite function can
compose. Indirect dispatch needs the property from every possible callee.
An imported implementation needs an explicit provider guarantee with the
same scope. A fixed checker may require a supplied, checked termination
argument. An unknown result precludes this use. Ordinary code can still
call b. A resumable algorithm can expose a finite step while the algorithm
as a whole continues indefinitely. This proof promises no latency bound.

### Narrow the interface to work that is ready

The first version asked a scheduler to find any enabled reaction in the
server. It could require a scan of every connection. More importantly, a
client can be enabled each time one free slot appears and lose it to another
client every time. The proposed replacement uses a collection of **stable
ready occurrences**. It is unordered across independent sources. The
program enqueues a command when its predecessor commits. A capacity provider
assigns a released credit to the oldest compatible waiter and enqueues its
work in the same decision. If resource classes overlap, that policy needs
a starvation proof across classes. An armed device supplies a retained
outcome. The collection can be distributed.

Taking an occurrence guarantees a turn to handle it. Mutable conditions
are read afresh in that turn. A stale deadline may do nothing, a refusal
may settle the request, or a transition can register a new wait with a
proved enabler. An immediate requeue on an unchanged false guard proves
nothing. Cancellation must remove a matching occurrence with a documented
outcome or leave a tombstone to be handled. A pointer read from an old
queue entry cannot authorize touching a recycled connection.

### What the choice means

- State includes ordinary data, enabled local work, requests awaiting their
  outcomes, output obligations and the relation specifying predecessors.
  A ready item denotes one occurrence, even if its payload equals another.
  Its identity lasts until completion or an explicit permitted withdrawal.
- A step chooses **one eligible occurrence**, checks its enabling condition
  in that state, consumes it once and applies its transition. A stale timer
  can have a specified no-op transition. If two commands from one socket
  are parsed already, the successor is ineligible until the required earlier
  decision. Independent receive and send work can have separate predecessors.
- The environment may supply outcomes in permitted orders. Submitting a
  request, its effect becoming irreversible and collecting its result may be
  different events. The host contract identifies each point. A step creating
  an output record does not itself send a byte. Under the contract the driver
  must eventually attend to enabled submissions and available outcomes.
- If no internal work is ready, park only on registered sources with no gap
  between checking and arming. New events can wait in an inbox during a
  finite step. Stop and end-of-stream have their own protocol. No rule drops
  unresolved work merely because a queue is empty. The loop may exit normally
  only after every service obligation has been settled, withdrawn under its
  contract or transferred to a live owner able to serve it. Closing admission
  does not make `live` false while a failure reply is still owed. External
  termination has its own outcome.
- A continuously eligible occurrence eventually gets service, including
  driver work when the compute queue is never empty. An implementation must
  also arbitrate contention fairly. A transient readiness signal needs
  retention or its own stronger rule. This promises no time bound.
  See [the additional wait proof](PROGRESS.md).

A logical selection has no separate observable dequeue. A worker may reserve
work early. It must validate that the same occurrence is still eligible
where it takes effect. A FIFO cutoff, a clock read, a consumed message, a
sequence assignment or an externally visible decision at reservation would
already constrain that position. Model it as a separate earlier step when
needed. In particular a stop may disallow a new command between reservation
and use. A cancelled reservation cannot consume the command silently.

This permits a sequential reference interpreter. `serve` can first be a
library traversal with a specified choice and progress contract. The compiler
may recognize this traversal and specialize the handler. Guessing that an
arbitrary `while` loop has those semantics is unsafe. A required new ability
is to describe admitted choices and service of outstanding operations, even
if the spelling is only an ordinary library call. An opaque event loop built
entirely outside the proof would leave the difficult part unchecked.

## What is left of atomicity?

A transfer must have one point in the observable history. An unchecked
interleaving of debiting and crediting allows an observer to see money
disappear. Some boundary is indispensable. The proposal takes the whole
reaction of one selected event as that boundary. All ordinary calls it makes
still mean what they mean sequentially. There is no operation to obtain two
writable handles, enter nested critical sections, or wait on a predicate
while keeping access. There is also no automatic transaction around every
function. The dispatch interface chooses the boundary.

```text
fn transfer(accounts, from, to, amount, out result)
    requires from < accounts.len and to < accounts.len
{
    if from == to                     { result = SameAccount; return }
    if accounts[from] < amount        { result = Insufficient; return }
    if amount > MAX - accounts[to]    { result = Full; return }
    accounts[from] -= amount
    accounts[to]   += amount
    result = Paid
}
```

Amounts and balances are unsigned. This example chooses to refuse self
transfers. A reaction uses one writable array binding, two checked indices
and a result slot. It records the response alongside the transfer. On the
next release of state, either both balances and the response agree or the
refusal has changed neither balance. Splitting the two updates into separate
reactions would change the program.

**The cost of this choice is real.** It moves responsibility for dividing a
long interaction into finite steps to the library and application. If every
call becomes a message, or a handler must reserve the whole server to look up
one key, this design fails the intended cost test. If the proposed interface
merely surrounds every shared mutation with a writer-selected region and
allows waiting through aliases, it has recreated the earlier design. Compare
with the [existing shared-state proposal](../shared-state/DESIGN.md).

### A separate claim on each word is insufficient

Initially x and y are zero. Two handlers have no external effects.

```text
on A     if y == 0 then x = 1
on B     if x == 0 then y = 1
```

Both can read zero and then each can successfully claim its own destination
word. No serial order gives (1,1). Even making every individual access
atomic leaves this execution possible. Protect the predicate reads until
the common decision, or use a validation protocol that prevents both
commits. Two independent checks immediately before two independent stores
still leave a gap. This is also why the implementation proof must construct
one legal order across all affected objects. A separate order for each
object can have a cycle when combined.

## Keep the common path local

The implementation target is a direct call on the driver that already has
the request. Use a per-connection cursor or activation and local ready queues.
One abstract order is a **witness for a proof**. It does not imply a global
counter, a dispatcher thread, a barrier after a batch, a message between
every pair of calls or a heap allocation per event.

1. Parse and prepare using private connection data. Resolve selectors that
   depend only on that data. Reuse the handler's inferred summaries. Specialize
   on a known command and stable modes. A mutable mode read, queue space,
   an absent key, a guard, the connection generation and anything that affects
   legality or output must still be accounted for.
2. When separation is static, schedule disjoint parts directly. For runtime
   keys, translate the bounded logical footprint to storage under the
   container's contract. Overapproximation is safe for exclusion. It may be
   too expensive. Acquire overlapping units in a common order or give them
   back before waiting. Revalidate the mapping, eligibility, mode and
   preconditions before using the binding. Never grow a held set by waiting
   for another unit out of order.
3. Execute a finite body exactly once in place after validation. Preserve
   isolation until the full reaction can be ordered, including any pending
   reply, capacity charge and log relation. Keep readers out of partial
   updates. Release, then perform the eligible I/O. Allocation, resize, queue
   pressure or a fallible last step needs preparation, a specified partial
   outcome or private staging. A later failure cannot erase a published prefix.
4. For a single word with a pure transition and no other shared effect, lower
   to one suitable read-modify-write or a compare-and-exchange loop. Check
   the successful old value and all returned data. Recompute private
   candidates on failure. An unsuccessful attempt must leave no visible
   effect. A counter tied to an ordered log and a reply in someone else's
   queue does not generally meet this test. A lock-free loop may still need
   a contention path that makes progress for this request.
5. A single-key operation may claim its bucket and update in place. Two
   independent transfers need no static sharding. Resolve each actual set,
   deduplicate keys and physical lock units separately, acquire in order
   across shards and keep the data until the decision is complete. Equal
   hashes do not imply equal keys. A resize may force release and reprobe.
   If keys are discovered by inspecting mutable data, protect a conservative
   superset first or prepare a private attempt and validate it. The slow path
   must coordinate with **every** fast path, including readers and resizers.

Even the first speculative read must be protected. A worker that reads
`child = root.child`, lets a resize free child, then reads `child.key`
before checking a version has already failed. Obtain immutable input, use
a correctly protected read or hold the mapping from before that first read.
Revalidation determines whether the attempt may take effect. It supplies
no retrospective memory safety.

On one worker, a pending attempt cannot spin on an owner queued on that same
worker. Finish a bounded holder or back off and run its enabler. Do not leave
a paused lock holder that only a blocked scheduler can resume. Under sustained
conflict provide fair handoff or a compatible fallback with eventual admission.
Fallback cannot require allocating a new worker, or a queue slot that the
stalled work holds. These are implementation obligations.

### Can the compiler see enough through the interface?

A candidate inferred summary for a call specialized to an ordinary SET
on connection c with key k, stable logging off, no expiry work, no
subscriber and no memory limit might look like this.

```text
read       configuration version, input[c], permission[c]
update     map.entry(k), connection[c].command, connection[c].output
account    allocator allocation and retirement under its own contract
schedule   retire this occurrence, activate the successor of c if any
```

The summary is a goal, conditional on the actual body and its callees.
A nonlocal counter, index of missing keys, mutable mode or rewrite snapshot
that can affect the result has to appear. A callee with an erased key
relation may widen the effect to the whole table. Infer symbolic paths
with parameters, and specialize after the branch deciding the command or
mode, keeping the dependency on the observation that authorized the branch.
On a real configuration with logging, also prove the write belongs at the
correct place in the log. With strict shared quotas, account for reservations.
Allocator traffic, an exact global size or a global ready queue can still
serialize distinct keys. A derivation of `writes(server)` can be sound and
fail this experiment. No writer-supplied smaller row can override it.

### Where arrays stop helping

`map[k]` is a logical projection. The physical probe sequence, free list,
growth, size and destruction can overlap even for unequal keys. An absent
lookup can conflict with insertion, and a scan with any insertion into its
range. The container needs a representation proof that concurrent operations
refine the projection, with publication and reclamation in the target memory
model. If that proof is missing, serialize the affected container or retain
its existing verified interface and explicitly name the trusted implementation.
Calling a plain hash table an array does not supply the proof.

For example, a reader saves head A and successor B of a free list. Another
worker takes A and B and puts A back with successor C. A compare of the head
alone can succeed and publish B while B is in use. The same address is
insufficient evidence of the same abstract transition. In the current
[map implementation](../../../compiler/src/backend/concurrent_map.c), see
`try_entry` and `lock_set` for real examples of checking migration after
claiming a cell and giving back a set. This is evidence for the problem.
No verification of that implementation is claimed.

## Try the competing paths on the same work

| Path | What it buys | Where it breaks or costs more | When to return to it |
| --- | --- | --- | --- |
| Ordered loop over whole client calls | Minimal semantics | Idle A blocks ready B | Finite offline batches |
| One physical owner for the database | Simple correctness oracle | All keys queue behind one owner | Baseline and truly global operations |
| Static shard owners | Good locality for stable partitions | Cross-shard transfer needs a common decision and progress protocol | Measured locality with rare cross-shard work |
| Per-connection sequential tasks plus verified concurrent objects | Direct style, independent I/O, existing fast algorithms | Two individually correct map calls cannot combine keys, log and reply order | If finite dispatch cannot be compiled cheaply, try one composite store operation |
| Private snapshots and validate | Readers retain old data, dynamic read sets | Memory, conflicts, retries, irreversible work and starvation | Long dynamic scripts with a bounded retry path |
| Shared handles plus explicit guarded regions and starts | Writer controls conflict and waiting boundaries | Aliases, hidden joins, cancellation and guards need global reasoning | Keep as baseline if the replacement loses necessary capability or speed |
| Ready work plus finite reactions | Single-step reference, dynamic overlap inside the implementation | Requires proof of bounded return or termination and useful partitions | First experiment, contingent on the Firn cases |

A plain finite loop with an explicitly supplied order already covers a finite
batch. An ongoing server needs independent arrivals. Putting all currently
ready jobs into a batch and waiting for them can exclude exactly the later
event that would complete an earlier job. The candidate therefore treats
another eligible transition as possible after **each** step. A physical batch
has to refine that behavior, including its progress guarantees.
