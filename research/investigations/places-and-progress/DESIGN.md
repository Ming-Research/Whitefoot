# Proving Whitefoot's concurrency rules and exploring alternatives

**Start with [the existing execution model](BASELINE.md).** It explains
why some finite programs need interleaving, what Firn relies on and which
claims still need checking. The [proof plan](PROOF.md#how-to-run-the-first-experiment)
keeps the existing language features and tries the draft's single-object
atomic rule. [The schedules record](SCHEDULES.md) runs its first program on
the draft's interpreter, [the independent prediction](PREDICTION.md)
states what the draft alone says the program does, and
[FIRST-CASE.md](FIRST-CASE.md) states it in Lean with the premises that
statement rests on. [OVERLAP-CASE.md](OVERLAP-CASE.md) is the research for
the first case of automatic overlap, and [SECOND-CASE.md](SECOND-CASE.md)
for the second whole program, one strand that tries ownership's and the
state table's interfaces. [WAIT-RESTORATION.md](WAIT-RESTORATION.md) holds
the compiler evidence for the wait restoration prototype, and
[WAIT-RESTORATION-LEAN.md](WAIT-RESTORATION-LEAN.md) states the candidate
all-wait exclusion in Lean and compares three existing Lean programs against
its premises. Use failed proofs and counterexamples
to improve the draft.
The other designs below remain alternatives.

**Alternative experiment.** Keep ordinary code
sequential, let a service choose one ready occurrence at a time, and prove
when the implementation may execute several such choices together. Try
the hard cases on Firn before deciding which language constructs to keep.

The most useful simplification is to let the program say **which work is
ready**. With two independent clients the order can be open. On one
connection the next command can become ready only after its predecessor's
decision. Issuing a read leaves a record with its buffer, so other work can
continue. A single worker can implement this meaning. A fast implementation
would use many workers, existing hardware operations and direct calls on
disjoint data.

This still needs a point at which a transfer becomes visible, a way to
schedule future work, and proof of who may use storage until an operation
ends. The open question is whether library operations and ordinary program
state can carry these requirements cheaply enough to dispense with general
shared handles, writer-defined atomic regions and spawned task lifetimes.

This record changes no specification, implementation, proof, policy or work
assignment. The [active specification](../../../spec/kernel-spec.md)
continues to govern. Its [replacement](../../../spec/next/README.md) is a
draft. All code below and in the linked studies of this proposal is
pseudocode unless a link identifies existing source. Nothing here is a
performance result for a new implementation.

## What the discussion established

These are working conclusions for the investigation. They can be challenged
individually. They do not grant permission to switch the language.

- Start with named storage and ask what a new feature buys. Separate safe
  access, what a call can change, which order is observable and who must
  make progress. They can share information without sharing one restriction.
- Protect a currently valid typed storage position. Preserve an object's
  business identity when its protocol requires it. An index into a live slot
  alone promises no such identity.
- In the binding alternative a function binds caller places, including outputs. The callee can create
  locals and explicitly copy values. Keep writable parts of each binding
  apart from every other binding. Allow read sharing. Infer reads and writes.
  The need for independently authored interface bounds remains empirical.
- A checker description must include every real arrival. Old symbolic values
  may help describe current data. Keep the relations that matter. A full
  execution history has no intrinsic value to an erased proof.
- Ordinary automatic parallelism preserves the specified observable behavior.
  Extra freedom over visible order must be expressible by the writer. Missing
  a possible optimization can be an acceptable price for a tractable proof.
  A domain obligation still has to be proved.
- Deliberate nontermination is legal. A stronger proposed guarantee would
  exclude a closed internally waiting subset even if other work continues.
  The current draft allows such waits. Resource exhaustion and OS quotas
  need an explicit scope in any stronger claim.
- Begin the Lean effort with the concrete end claims and their connecting
  statements. A local theorem, a coverage entry, an execution probe and a
  proof about every accepted program answer different questions.

## What this investigation adds

The table records the branches worth remembering. A row can be taken back
without discarding the others. The last column links to the reasoning,
including the failure cases of the preferred direction.

| Starting question | First attempt and what breaks | Candidate to try |
| --- | --- | --- |
| Does passing a variable need a move or reference? | Copy everything and updates no longer reach the caller. Arbitrary aliasing invalidates modular proofs. | [Bind the selected position once](PLACES.md). |
| Does copying a vector descriptor break safety? | Its private length is stale after reallocation. | [Bind the pool separately and prove the current path](PLACES.md). Compare a narrower ownership rule if this costs too much. |
| Can two independent statements overlap? | Disjoint writes miss nontermination and external order. | [Keep a sequential observable history](COMPUTE.md) and prove specific transformations. |
| Does arbitrary order give progress? | A nonreturning first choice can hide a finite success. | [Interleave finite search steps](COMPUTE.md). Defer a general racing primitive. |
| Is a ready set sufficient? | A fleeting free slot can be lost forever. A single dispatcher can serialize every key. | [Retain stable work and make actual conflicts local](SERVICE.md). |
| Can a finite handler prevent all deadlocks? | A discarded writer can leave a client and shutdown waiting for ever. | [Prove the routes out of pending waits](PROGRESS.md). |
| What has to appear together? | Releasing a key before placing a reply lets a later publication overtake it. | [Bind data, ordered records and reply position to one decision](FIRN.md). |
| Can one event equal one command? | Admission can precede mutation. EXEC may contain a script that never returns. | [Separate control from the isolated data operation](SCRIPTS.md). |
| Can a green proof certify the design? | A missed arrival can make the wrong claim true. | [Start with a concrete execution and independently defined observations](PROOF.md). |
| What would rule this design out? | A correct serial interpreter says nothing about throughput or proof effort. | [Compare histories, proof effort and cost on the same workloads](TRIALS.md). |

## One example to read through the documents

A client asks to move the front of list a to the back of list b and receive
the value. A second client updates another key.

1. Parse the first command using the connection's input. Resolve equal keys
   to one logical position. If a equals b the command rotates a single list.
   Both names can be data without becoming two writable formals.
2. When the command reaches the front, make the database decision. On
   distinct keys verify both positions, prepare space, take the element,
   update the destination, remove an empty source if required, and retain
   the response. Establish its ordering with the log and any subscriber
   output that must observe the same decision.
3. A different client's update may overlap if the *whole* decisions fit a
   serial history. Identifying two distinct keys is only the start. Metadata,
   lifetime, a global limit or a log may still couple them. A physical
   implementation can coordinate the actual key set at run time.
4. Submit output when permitted. A partial send retains a suffix. The key
   can be used again while the reply is in flight. The bytes cannot be
   recycled until the sender is done. A disconnect must settle the output
   obligation and protect committed database effects.
5. A second worker is optional. A way to serve other clients despite one
   blocked socket is required. Closing the service must leave no unanswered
   internal request without an allowed outcome.

The new idea is modest. Use an ordinary sequential state transition to
define the unit of choice. It gives the implementation a reference for
parallel execution. It also exposes where work cannot be combined into
one transition. In particular, [the script case](SCRIPTS.md) requires an
isolation interval even when each dispatch step is finite.

## What would justify adopting it?

First require a small concrete proof with real arrivals and both good and
bad examples. Then require one driver to pass the cancellation, full-queue
and long-script cases. Finally require parallel execution of real disjoint
keys and compare it with Firn's keyed path. Include the cost of checking
and composing independently written modules. Keep the existing capabilities
available while these questions remain unresolved.

The largest risks are a global dependency hidden in an inferred summary,
an incomplete notion of pending work, and the cost of exposing finite
steps in general programs. The [experiment plan](TRIALS.md) gives a
different fallback for each. There is no basis yet to claim the design can
replace every use of the existing concurrency model.
