# Prove the absence of a closed wait

[Overview](DESIGN.md) · [Service contract](SERVICE.md) · [Firn cases](FIRN.md)

The [wait restoration probe](WAIT-RESTORATION.md) checks the proposed rule's
first-loop reachability premise against the new checker.

The target chosen in discussion is local deadlock freedom, called B below.
An independent timer or a third client doing useful work must not hide two
participants waiting only on one another. The proof design here is a proposal.
It distinguishes what the language can cover by construction from what a
program must expose to the checker.

## Decide what counts

| Situation | Classification | Evidence needed |
| --- | --- | --- |
| An outer server loop runs indefinitely | Allowed | Each promised dispatch gets service under the stated conditions. |
| A computation runs forever with no blocked peers | Divergence | No unconditional termination theorem. |
| A free worker never runs an eligible client | Starvation | Scheduler fairness, including under contention. |
| A and B both wait for the other's answer while C works | Local deadlock | Exclude every such closed set. |
| A registered receive waits for an independent remote peer | Environmental wait | State what can happen if the peer stays silent. |
| A task waits for a send from this same program | Internal dependence | Include the sender, even through a pipe or local socket. |
| Each failed check queues an identical check of the same condition | Possible livelock | A recheck alone gives no evidence that the condition can change. |
| A request was accepted and its only responder was discarded | Orphaned wait | A missing producer is an empty set of alternatives. |
| The OS refuses an ordinary request with a specified error | Defined outcome | Account for failure, cleanup and pending obligations. |

The [draft, SAFE-1, WAIT-2 and EXEC-8](../../../spec/next/kernel-spec.md)
classifies certain waits as legal. Two individually legal waits can block
each other. Its fairness premise also mentions all strands reaching completion
or a legal wait in finitely many steps. B adds a property. The proposal must
not assume the property by calling all waits legal or by excluding a mixed
execution because one unrelated computation loops.

## First attempt and counterexample

Give every event a finite handler. No handler waits. A client asks a writer
to start a rewrite and returns to dispatch. The writer is then discarded
at shutdown. The client awaits the answer. Shutdown waits for that client.
Timers keep running. A proof over the stack of currently executing functions
would see no blocked call. The same failure can be written with two pending
bits, with no suspended frames at all.

The missing object of the proof is an **outstanding obligation**. For example,
once this request is accepted, the service owes its client a decision, unless a
specified cancellation or disconnection protocol discharges that obligation.
It is a predicate over ordinary state. It can migrate from an inbox through a
handler to a reply slot. A retry, a new queue index and the replacement of
an internal producer do not end it. The compiler cannot infer all such meaning
from arbitrary bytes. A reference implementation can encode the predicate
directly over tables and use inductive invariants. It needs no run-time graph
for each command.

### An outstanding request can still be computing

Account for every admitted request until a terminal outcome. At each
reachable state, prove which case applies to each live responsibility.

- It is doing its own computation, possibly through a continuation that
  remains ready. This case may continue for ever. Each invocation of the
  service handler must still return in finite work.
- It is blocked on a specified prerequisite, including capacity and the
  result of another computation. Record the wait even if the code runs a
  polling loop or changes the record's name.
- It depends on a stated external event under a justified boundary contract.
  Retain the dependence when reporting any conditional guarantee.

When a request splits into work and a waiting continuation, track both.
Receiving a turn to run is a scheduling question. The rank argument below
applies to the waits. An infinite script can keep computing without violating
B by itself. If a different request needs that script to finish, the
script's next instruction is no evidence of a finite way out for the waiter.
A checker can conservatively reject that dependency even if this particular
run would finish. It must not accept a user label claiming that a loop
retesting somebody else's flag is independent computation. The protocol
must expose the relation, with coverage checked against the operations it
uses. General recognition of such loops is outside this proposal.

## A candidate sufficient proof

At a reachable state, describe every pending internal wait and the
alternatives with a finite path to releasing that same obligation. A step
toward release can count only with proof of the remaining path, for example
a decreasing phase number. A timer alternating Retry1 and Retry2 forever
does not supply a path. An alternative lists *all* prerequisite obligations for that
route. Model a wait for both as one alternative with both prerequisites.
Model a wait for either as two alternatives. Account for reserved capacity,
locks, child joins, completion delivery and cleanup, including those of an
implementation. The next useful step of a particular obligation must be
named. A different enabled action on the same object need not help it.

A **closed set** is a nonempty subset of unresolved waits such that for
each member every valid escape route still needs at least one member of the
set. A wait with no route is closed by itself. An independent route needs no
member. A registration or timer counts only if its promised outcome actually
enables the specified transition. A bare possibility of a new producer
being written later gives no route.

For a finite snapshot use the following proof rule.

1. Start with no justified waits. Admit a root when a finite, enabled,
   independently serviceable action can release the wait, or a specific
   independent environment contract supplies that route. Keep the latter
   assumption on the conclusion. A ready action needs the resources to
   finish. A file operation with no eventual-response assumption can be
   identified as an external boundary, but cannot prove eventual service.
2. Admit a wait if one of its valid routes has all prerequisites already
   justified and the step from their outcomes to release is established.
   Repeat to a fixed point. Equivalently, give a natural rank to each
   obligation and exhibit one such route to strictly lower ranks. The rank
   can depend on the state and the phase of a request.
3. Check that all waits are justified in **every** reachable state. The
   initial state and each transition must preserve completeness of the
   obligations, validity of the routes and capacity accounting. If a route
   disappears, the same transition must discharge the wait or establish
   another route. Check this on shutdown, failure and withdrawal too.

Suppose a closed set remained after every wait had a rank.
Pick a least-ranked member of that set. Its exhibited route
requires no member of the set, a contradiction. Conversely, with a complete
finite route relation, the remainder after saturation is closed because no
remaining member has a route entirely inside the justified set. With
conservative, incomplete proof search the remainder may only indicate missing
evidence. Never turn a failed certificate into a claim of an actual deadlock.

### What a route must prove

A route is stronger than an arrow to some code that could set a flag. Its
preconditions must be attainable together. If two actions each destroy the
other's prerequisite, treating them as independent witnesses for an AND is
unsound. Establish that prerequisites persist until consumption, reserve the
required resources, or prove a joint protocol that delivers the required
state. For a queue credit, for example, attach the freed credit to the
waiting request or prove fair transfer and account for every competing
consumer. Do not justify two exclusive grants with one free slot. A wake that
can be lost during registration supplies no route.

The rank argument proves absence of a closed dependency in the modeled
snapshot. To promise **eventual** discharge across changing snapshots, also
show that useful work stays eligible until performed, or that an interfering
step advances a well-founded measure for the *same* obligation. Bound retries
or provide fair handoff. Include the service of completions and cancellations.
An endless sequence of freshly ranked requests can starve an old one.
Weak fairness alone cannot schedule a condition that is only briefly true.

| Routes for the same pending A and B | Result of the rule |
| --- | --- |
| A needs B. B needs A. Independent C ticks. | C does not help. A and B remain. |
| A needs B or an independently armed timeout that ends A. B needs A. | The timeout justifies A, then A justifies B if its timeout outcome enables B. |
| A needs B and the timeout. B needs A. | No route out. |
| A needs B or a timer that only retests B. B needs A. | No route out. |
| A needs B. B has been deleted without answering. | B's obligation has no producer. Reject the deletion. |

The proof can use static phase numbers and library lemmas on groups of jobs.
The fixed point above is an explanation of the criterion. It need not run on
the hot path. A general solver deciding liveness of arbitrary user code is
outside this proposal.

## Work one protocol all the way through

Take the start decision for a background job. Stop at delivery into a local
reply slot. Physical network delivery and completion of the background job
are separate obligations. This is a small proposed protocol, not a claim
about the existing writer.

- A finite set of client slots each holds Idle, Queued or Answered. An
  accepted request has already reserved its answer space. The FIFO holds
  exactly the Queued slots, each once. A slot may hold one live request.
  Reject before acceptance if admission is closed or there is no room.
- A nonempty FIFO makes the writer's next decision continuously ready.
  In one finite turn it removes the head and sets that slot to Answered
  with success or a permitted failure. For this example a start decision
  requires no device outcome. On stop it can always answer failure.
  Scheduling this turn needs no free application queue slot.
- Answered enables a finite local handoff. That turn makes the slot Idle
  after delivering to preallocated local storage or settling a disconnected
  recipient under its contract. A disconnect of a queued client marks it
  for this terminal path. It neither deletes the request nor recycles the
  slot prematurely. The same service handles that path after stop.
- Stop closes admission. The writer remains available until the FIFO is
  empty. The service remains available until the handoffs finish.

Initially every slot is Idle. Appending one Idle slot and changing its tag
together preserves the FIFO correspondence. Taking the head and changing its
tag removes exactly that occurrence. Handoff starts only on Answered and
touches no queued slot. Stop and disconnect change no queue membership.
These cases preserve both correspondence and unique use of the reserved
answer. Two transitions racing on a slot must have one such serial order.

For an accepted request with h earlier FIFO entries, assign remaining
distance h + 2. A later append cannot increase h. Every writer turn either
removes a predecessor or puts this request in Answered, with distance 1.
Handoff leaves distance 0. While queued, a writer turn is continuously
enabled. While answered, this particular handoff is continuously enabled.
With fair service, induction on distance gives eventual local settlement.
After stop the finite set therefore drains. No timer, extra worker or
assumption about a socket was used. A blocked file operation inside the
writer turn, a handoff that must enqueue into a full output queue or a
writer discarded on stop defeats a stated premise. The real protocol must
separate those cases and prove their routes. This proof sketch illustrates
what a reusable library could establish once.

## Try a cheaper restriction

Require every short request to complete now, receive a defined refusal, or
become a reserved job with a finite handler and a guaranteed return path.
A full queue can exert backpressure **before** admission. A handler cannot
hold the last available capacity while waiting to enqueue its own enabler.
For cycles in a bounded pipeline, require sufficient reserved credit, an
independent drain or a valid rejection protocol. Keep completion and control
capacity available even when application queues fill. A shutdown that must
enqueue a stop message into the same full queue can deadlock.

This suffices for some libraries. It rules out useful protocols in which a
request waits for future work by design. A blocking list operation needs data,
a valid timeout, closure or cancellation. Registration must be ordered with
the final empty check. If the only permitted producer sits behind this blocked
command on one connection, that route is internal and blocked. Availability
of some unrelated network traffic proves nothing. A service that explicitly
accepts waiting indefinitely for a different client must state that external
assumption. A local pipe with a known peer cannot be classified this way.

## Where the guarantee ends

There are three distinct targets.

1. **Mechanism.** Source waits exposed through the service and the driver's
   own queues, workers, locks and joins have no closed internal wait.
   Require evidence for every such wait. One worker must suffice under the
   assumed asynchronous device support. A new thread can be an optimization.
2. **Service protocol.** Every accepted command and internal obligation in
   the verified Firn model is accounted for through all transitions. A project
   claiming B for the service must show the coverage link from actual
   admissions and pending states. Its author cannot evade the obligation by
   forgetting to put a pending bit on a list. A generic library can derive the
   correspondence for its own interfaces. A manually encoded protocol needs
   its own proof, or is outside this stronger claim.
3. **Eventual answer.** This further needs assumptions about external peers,
   termination of the work that determines an answer and starvation. A
   program can encode an arbitrary computation and answer only if it halts.
   A universal decision procedure for this property would decide halting.

The first target alone falls short of the owner's goal if users can express
important waits only in plain records. The second is a required experiment.
Try to derive the obligations from the request and response interface, and
use ordinary invariants for the rest. If a writer must describe the entire
application twice, reconsider the interface. An automatic theorem covering
all implicit meanings of arbitrary records is **open**, and no such theorem
is assumed here.

## Resource boundary

The [draft, SCOPE-3 and ERR-4](../../../spec/next/kernel-spec.md) places
exhaustion outside its outcome model and treats declared expected failures
as values. Keep available memory, stack, worker startup and host quotas open
as policy questions. Test one viable split. A supported configuration starts
with a minimum driver and resources to drain or reject admitted work. Failure
to add optional compute workers reduces overlap. A promised fallible request
has a visible refusal path. A target that requires another agent for a
blocking host operation must reserve it, offer a truly asynchronous operation
or decline that configuration. No progress theorem may simply assume a fresh
thread per blocked request. Specify catastrophic exhaustion separately and
never use it to excuse a reachable cyclic quota wait, a dropped completion
or an unproved memory access.
