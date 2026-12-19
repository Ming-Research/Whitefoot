# Apply the model to Firn

[Overview](DESIGN.md) · [Service](SERVICE.md) · [Scripts](SCRIPTS.md) · [Experiments](TRIALS.md)

This is a source audit and design exercise. The links pin the inspected
[Firn tree](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/README.md) and its
[compiler release](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/whitefoot.pin). The release differs from the
[Whitefoot draft](../../../spec/next/README.md). A behavior found in this
source, a missing feature and a proposed implementation are different kinds
of evidence. No server was run for this investigation.

## Derive the steps from observations

A whole connection cannot be one step. A slow receive would stop everyone.
A whole command is sometimes too large too. Memory admission, the database
decision, sending the reply and making a file durable happen at different
times. Conversely, making each field write a step would expose an intermediate
database. Start from the observations that must agree.

| Interaction | What must be decided together | Work that can follow |
| --- | --- | --- |
| Same connection, pipelined commands | Eligibility of each command after its predecessor, reply order | Parse ahead in private storage under a byte bound. |
| Single-key update | Key including absence, applicable checks, result and required records | Encode private output and send when permitted. |
| Two-key move | Source, destination, capacity, outcome and associated records | Send the saved reply. |
| Subscribed command | Database observation or change and relative position of the reply and pushes | Transmit immutable frames. |
| Persistence | Mutation and its place in the required recovery history | Append, sync, report failure, rotate and recover under the selected policy. |
| Receive with cancellation | Unique terminal result for the request and ownership of its bytes | Rearm under the current settings or finish the connection. |
| Long transaction | Isolation across multiple finite steps, ordered control decisions | Publish allowed effects and settle the original request. |

### One complete ordinary path

```text
on ReadDone(c, generation, bytes)
    account for this operation's bytes once
    if this connection is current
        parse complete commands into its bounded input
        make its head eligible if idle

on Head(c, n)
    check this is still the head and allowed to run
    perform the admission step if required
    retain the inputs and enqueue Apply(c, n, admission)

on Apply(c, n, admission)
    recheck the live conditions required at the decision
    run the command on its data
    record any required persistence effects and ordered response
    retire this head and make its successor eligible

on SendDone(c, frame, outcome)
    settle the operation and advance the saved offset or close
    if more bytes can go, make the next send eligible
```

These are logical steps. A failed check has a defined reply, an already
settled occurrence, or a registered continuation. No path loses a request.
An ordinary connection can fuse parsing, admission, execution and preparing a
send if the history and progress proofs allow it. The worker need not
enqueue a heap object at each line. The command head and the bytes accepted
by the socket are two different cursors. Backpressure can stop admitting the
next command before consuming the space required to finish the current one.

## 1. Random keys and arbitrary aliases

[SET](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/commands/strings.wf#L482-L523) prepares a value and selects
a key. Its shared statement also names metadata and has a conditional path
for logging or a deadline. The candidate must show which dependencies remain
in the *executed* mode. The mere presence of an if or a key selector proves
neither a global bottleneck nor the absence of one. An unseen configuration
change can invalidate the fast path.

For [LMOVE](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/commands/lists.wf#L1358-L1384),
[key preparation](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/commands/keys.wf#L1020-L1029) maps equal keys
to one entry. The [body](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/commands/lists.wf#L2097-L2171) can operate
through one binding.

```text
indices, src, dst = unique_keys_preserving_positions(a, b)
with_one_selection(store, indices, client, src, dst)

fn move_selected(entries, src, dst, client)
    if source absent or empty     => record nil
    else if src == dst            => rotate in place and record the element
    else if destination invalid   => record error before removing anything
    else                          => take, insert, remove empty source, record reply
```

The selection here describes a call on the affected entries within one
reaction. A simple implementation passes the map once and indexes through
it. Its proof must account for expiry, type errors, wrong lengths, reply
space and any log effects. Keys and positions are private values. The
compiler can obtain an exclusive selection in stable physical order, then
present entries in **logical argument order**. An absent destination is a
protected observation too. Two opposite moves need no fixed static shards.
A map that moves nodes on growth still needs the [storage proof](SERVICE.md).
A reply cannot retain a borrowed pointer into a value that another command
can [grow](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/commands/strings.wf#L1193-L1215). Copy the bytes or
retain an immutable backing store until the send settles.

An [expiry job](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/store/store.wf#L150-L178) checks the key's current
deadline before removal and checks stopping. A newer deadline defeats an
old job. If equality of the deadline is all that matters, key and deadline
suffice. If a protocol distinguishes incarnations with equal deadlines it
needs more. This is exactly the distinction between safe storage and the
meaning of the record.

## 2. Admission can precede the decision

Assume no eviction, no releasable reserve and memory just at the configured
limit. Two writes to distinct keys each take it above the limit. If one
reaction tested the limit and performed the write, either serial order
would refuse the second. If each admission occurred before either update,
both could pass. These are different programs. The
[existing eviction path](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/commands/eviction.wf#L318-L355) explicitly
defines admission points and avoids holding a global command turn. Preserve
the permitted gap with two steps, or change the specified policy. A hard
cap would require a sufficient reservation and release on every exit.

A measured heap is itself observable. Pinning a private attempt or copying a
snapshot may change the reading. Define what the meter counts and when it can
vary before claiming an optimization invisible. The
[pinned meter contract](https://github.com/Ming-Research/Whitefoot/blob/fdb30312b4ce58362454e8f72cf9c5b684a221af/spec/kernel-spec.md#L2802) already makes
concurrent allocations relevant. Do not treat memory admission as final
authority to write through a later log failure. Firn
[rechecks file health](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/commands/admission.wf#L42-L50) at mutation.

## 3. A reply belongs to the database history

A subscribed client A writes x. B observes the write, then publishes to A.
If A's reply is queued only after releasing x, B's push can overtake the
reply. Reserving a reply arbitrarily early fails in the opposite direction.
Let B first publish to A and then, on B's same connection, SET x to a fresh
value that no other client writes. A's GET returns that very value. Program
order and the observed value force the publication before the SET before
the GET. Reserving A's reply ahead of the publication would violate that
history. This sharpens the two placement concerns in the
[connection decision](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/design/decisions/pubsub/connections.md#L8-L12).

The [dispatcher](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/commands/dispatch.wf#L1418-L1440) joins the data,
log and output decision. The [frame code](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/connection_events/frames.wf#L117-L141)
queues the reply before that command's staged publications. Keep that
ordering inside one reaction. If an output limit is hit, settle membership,
charges, accepted effects and any permitted disconnection there. Do not
block the transaction waiting for the recipient to read.

The [sender](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/server/promoted.wf#L151-L202) keeps an offset and
accounts for a complete frame. A partial send of a prefix followed by a
retry must continue at the remaining suffix. A slow recipient must not
force an unrelated connection to wait. A frozen body sent to many recipients
can use one immutable store, with lifetime tracked until all uses settle.
Each recipient still owes its own capacity charge. A global copy per
recipient and a global reference-count update per byte are both poor
starting points.

## 4. Multiple wake sources and one receive

The [promoted receiver](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/server/promoted.wf#L20-L35) uses a helper
to combine several cancellation sources. It even
[fires and joins the helper after an ordinary read](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/server/promoted.wf#L83-L98).
A proposed replacement records interests directly on the outstanding
operation. It works for a change to a program object as well as for a host
completion. Multiple subscriptions can wake it. The result is settled once.

```text
arm(read_id, connection_generation, buffer_slot, settings_generation)
    retain buffer_slot and keep it unavailable to writers
    register the read and interests in stop, membership and settings
    recheck the observed generations without a lost-wake gap

on SettingsChanged(old) or Stop
    request withdrawal of each affected outstanding read
    keep its storage until the producer hands it back

on Settled(read_id, outcome)
    match the outstanding record and consume its terminal result once
    account for any transferred prefix, then retire the registrations
    release the slot only after no producer can use it
    if live, apply current policy and consider another read
```

An in-flight receive writes its buffer. Program reads of that range must
also wait until the documented ownership return. A send permits stable
reads but no modification or reclamation of its source. One implementation
places buffers in typed protocol slots and checks their states. Early
completion and submission failure must also yield exactly one accounted
outcome. A broadcast change can publish a new generation and wake old
registrations in finite groups. Firn already
[replaces the generation](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/commands/server.wf#L1227-L1235) before
[firing the old one](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/commands/server.wf#L1271-L1278).

The [pinned operation contract](https://github.com/Ming-Research/Whitefoot/blob/fdb30312b4ce58362454e8f72cf9c5b684a221af/spec/kernel-spec.md#L2800-L2801)
gives an already produced result priority over withdrawal. Cancelled and
deadline outcomes transfer nothing for that invocation. A successful
transfer followed by cancellation still has bytes to account for. A wake
that arrives first at the scheduler cannot decide that question. A late
completion for connection generation g may settle g's storage but must
never deliver bytes into a reused slot of g+1. The provider must prevent
recycling of the operation identity until all delayed notifications are
accounted for. If the provider can communicate completion before it stops
accessing memory, distinguish these two events.

A [queue consumer](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/connection_events/owners.wf#L179-L222) also
has several wake reasons. An ordinary end may drain earlier frames, while
cancellation can discard work according to policy. Neither requires a
racing pair of arbitrary functions. A useful additional test is a genuinely
blocking command. The [inspected XREAD path](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/commands/streams.wf#L2288-L2302)
reports an error for an unserved standalone BLOCK request. Treat that case
as a proposed capability. Register the waiter in the same decision as
the final empty check. Data, expiry of the wait and disconnect compete to
settle the same request. A losing data delivery must leave the item available
if the operation would otherwise have consumed it.

## 5. Logging, failure and shutdown

A client writes `SET x 1`, then `INCR x` returns 2. Sending two unconstrained
log jobs can record the increment before the SET. Recovery can then yield 1.
The data decision must therefore constrain the recovery history. A simple
baseline serializes the required log records at that decision. A faster
variant must prove its merged order, handle gaps from abandoned reservations
and specify the recovery prefix at every crash boundary.

- [Sequence commitment](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/store/sequence.wf#L109-L127) includes
  captured changes and rewrite accounting. [EXEC](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/commands/transaction.wf#L337-L380)
  checks admission and runs a queue under one common decision. Effects
  before a command error can matter. A program-level error does not imply
  a transaction-wide rollback.
- [Append](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/persistence/persistence.wf#L26-L56) can report both
  a prefix and an error. Track the accepted prefix, retained suffix,
  published error and any recovery action. Queueing, host acceptance,
  synchronization, recovery after restart and network acknowledgement
  have separate conditions. An every-second policy cannot be replaced
  with a claim that every reply proves durable storage.
- [Rewrite installation](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/persistence/rewrite.wf#L1044-L1060)
  exposes an interval while file work proceeds. Keep the selected generation,
  the journal cut and the ability to recover the old or new generation
  according to the file protocol. Test failures before and after rename and
  directory sync. Neither the dispatch rule nor a memory proof establishes
  crash consistency.
- [BGREWRITEAOF](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/commands/aof-rewrite.wf#L19-L37) waits for a
  start decision. [Shutdown](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/server/server.wf#L1320-L1335) waits
  for clients and later for installation. The
  [writer](https://github.com/Ming-Research/Firn-wf/blob/4ae418e0d61dde1d6069189796a4b3193045abf3/firn/persistence/persistence.wf#L81-L98) can answer failure
  when a requested rewrite is cancelled. Dropping the writer first can
  leave a client waiting forever while shutdown waits for it. Retain
  the answer obligation, including a slot for failure on the stop path.

A proposed drain stops new admission, settles or explicitly rejects all
outstanding start decisions while their producers are alive, lets clients
retire, waits on the required installation outcomes, and runs the final
writer protocol. Stopping a receive and draining previously accepted output
are separate decisions. A stalled filesystem is an external assumption to
name. An internal queue holding the writer's last completion credit is a
[wait the program must justify](PROGRESS.md).

The [script case](SCRIPTS.md) is the strongest test of where this model
needs more than one reaction for one indivisible user operation.
