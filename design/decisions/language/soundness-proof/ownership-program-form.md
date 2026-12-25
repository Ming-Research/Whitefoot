# Ownership program form

What part L4 asks of a program's graph and takes as premises that the code realizes it.

### decision l4-atomic-backedges-reach-labelled-heads
In an L4 body with an atomic begin or end, every backedge from a node labelled by the forward pass reaches a labelled head whose input equals the source's output.
- rejected: an agent proposed propagating atomic labels over all edges to a fixed point; the architect rejected it for the owner, because keeping more irregular graphs would require another propagation procedure, a termination proof and changes to the proofs that use the labels.

### decision l4-realization-judges-each-access-in-the-store-before-it
L4's realization judges each access of a step in the store the step's earlier accesses leave, a reference parameter's root naming the target the step started with.
- rejected: an agent proposed a program-form premise excluding nodes whose accesses read a binding or measure an earlier event of the node writes; the architect rejected it for the owner, because the theorems would leave such nodes out, and a construct row making them would bring the gap back.

### decision l4-event-places-include-source-operands-in-order
L4 lists source uses in order by one operation for initialization, assignment, return and share, checking slot bases and storage tags on every listed path and using offsets within selected ranges.
- rejected: an agent proposed combining all events' value operands with their other places; the architect rejected it for the owner, because this would reconstruct the interleaving of value and reference arguments and require rechecking the order for other events.

### decision l4-formation-roots-are-judged-as-slot-path-roots
Part L4's shared realization premise `evTyped` judges a reference formation's root as a slot path's (`slotRootTyped`), so a direct entry target needs a parameter the row reaches.
- rejected: an agent proposed it as a program premise of `RowHeldFit` and `RowEventsAgree` only, as release takes its premises; the architect rejected it for the owner, because main's handle count and release proofs read `RowEventsAgree` and would take and pass on the premise.

### decision l4-separates-entry-state-from-local-statements
At both ends of a realized row, no atomic binding of this activation names the whole state of an object any of its reference parameters' input target or range base names.
- rejected: an agent proposed requiring an empty holding list at every begin; the architect rejected it for the owner, because using it at later nodes needs a proof relating saved references and stored bindings to continuous holding across calls, transfers and scope exits.

### decision l4-only-tail-call-nodes-leave-prepared-references
L4's node form lets only scope exits follow a self-tail call, and realization checks after each step of a node making none, and while waiting, that the frame holds no prepared reference.
- replaced: the check at suspension alone, the node's shape after a self-tail call only a release premise, was on main; the architect changed it for the owner, because `RowEntriesTyped` is false after a write that follows a self-tail call's preparation, in its node or a node between.
- rejected: an agent proposed only a premise of `RowEntriesTyped` that each self-tail call is followed by its transfer; the architect rejected it for the owner, because it would pass through `RowEventsAgree` to the statements reading it, and an induction over runs by step kind is still needed.
- rejected: an agent proposed moving the whole of `tailCallsTransfer` into the shared program form, with no check of the references a step leaves; the architect rejected it for the owner, because it still needs that induction over runs, and the release block's reading of the rule would change.
- rejected: an agent proposed requiring the full transfer order in all run proofs; the architect rejected it for the owner, because other proofs would change and the waiting proofs would still need to locate the prepared references in the transferring frame.
- rejected: an agent proposed protecting each prepared reference across intervening calls; the architect rejected it for the owner, because protecting targets and range bases at each change of writes would serve calls outside the specified handoff order.

### decision l4-attempts-are-compared-in-a-premise-of-their-own
Beside `RealizesProgram`, `RowsAttemptTheirNode` says that each access a row attempts, completed or stuck, is its node's next, and never that the access is defined.
- rejected: an agent proposed the comparison of stuck rows alone; the architect rejected it for the owner, because one too strict for correct code would show only in the construct table's proof, and later proofs would treat completed and stuck rows apart.
- rejected: an agent proposed putting the comparison into the realization relation; the architect rejected it for the owner, because every theorem and instance using the relation would be rechecked and parallel proofs changed, most of which do not need it.

### decision l4-structural-writes-lie-under-structural-entries
Part L4's premise `rowsCover` asks that a written path of a non-primitive declared type lie, wherever it resolves, under a `writes` entry of a non-primitive type.
- rejected: an agent proposed checking only the layout of a call's written paths and proving that a reference's targets have its declared type; the architect rejected it for the owner, because that needs a new induction of unknown size, delaying every proof of the waiting frames.

### decision l4-program-form-closes-scopes-and-lands-results-on-empty-places
Part L4's program form says scopes agree where edges meet, results land on places owning nothing or primitive, a transfer, join, atomic begin or end stands alone, rows name only reference parameters.
- rejected: an agent proposed allowing other operations before a transfer in its node and checking the old parameter targets just before handoff; the architect rejected it for the owner, because this adds an intermediate store check and a preservation proof that the modeled transfers do not need.
- rejected: an agent proposed having the checker reject such graphs, extending the draft's rule that liveness agrees at a join; the owner rejected it, because it changes the specification and the checker while no real source program can write these graphs.
- rejected: an agent proposed moving the release statement's tail-call premise here in place of the transfer's clause; the architect rejected it for the owner, because it admits a function with no parameter releasing a value in its transfer's node, and the release block would move its premise.

### decision l4-self-transfers-record-reference-bindings
Part L4's self-tail call captures each reference argument and hands it to its parameter with ordinary writes that record both bindings, allowing claims at unrelated places.
- rejected: an agent proposed checking the trace for matching new bindings after each transfer; the architect rejected it for the owner, because ordinary writes already record them and a separate check would need its own proof relating the trace to writes and validity.

### decision l4-atomic-entry-excludes-live-state-references
L4 excludes an atomic begin while any frame of its strand holds a typed reference into state, and a begin or local state access when any reference parameter names state.
- rejected: an agent proposed tracking each handle's origin and state type through the run; the architect rejected it for the owner, because that must cover moves, aggregates and calls and still permits nested statements with matching declarations.
- rejected: an agent proposed checking only the frame that begins and giving the statement that waiting frames keep agreement its own premise; the architect rejected it for the owner, because that statement is false under the shared premises and every proof reading it would pass the premise on.

### decision l4-atomic-entry-requires-a-binding-record
Part L4 checks that every atomic begin records the binding of its state reference, even on reentry with the same target.
- rejected: an agent proposed forbidding claims at the atomic binding and deriving the record from the write; the architect rejected it for the owner, because the proof would also have to trace the write to its destination and show that it records a binding.

### decision l4-shared-state-evidence-is-a-realization-premise
L4 takes agreement with the creation at begin and state fit at guard evaluation and row exit as premises, allowing a consumed update destination only until its result arrives.
- rejected: an agent proposed proving preservation through creation, calls, moves, edits and handback before the binding proofs; the architect rejected it for the owner, because those proofs can proceed with explicit premises that each instance checks while the general derivation remains separate.

### decision l4-event-typing-types-written-values
L4's event typing types what an initialization, assignment or share writes; realization checks that every write leaves the value its event gives it, by one table that lists every event.
- rejected: an agent proposed that realization check live bindings' and reached entry targets' fit at each event boundary, as at the row's end; the architect rejected it for the owner, because the fact would await the derivation from translation, and merged instances would face a new check.
- rejected: an agent proposed dropping the event typing and having realization check that each such write fits its destination's declared type; the architect rejected it for the owner, because the fact would await the derivation from translation and merged instances would face a new check.
- rejected: an agent proposed dropping the event typing and taking as a premise that the code writes values of the declared types, for translation to prove; the architect rejected it for the owner, because every ownership theorem would carry one more trusted assumption until then.
- rejected: an agent proposed leaving values other events write unchecked and taking as a premise of the event-by-event shape that each write fits its destination; the architect rejected it for the owner, because every theorem using it would carry a premise someone still has to prove.
- rejected: an agent proposed realization check the shape at every event boundary once exchanges, takes and destructurings were found unchecked; the architect rejected it for the owner, because the conclusion would become an assumption and the evidence weaker.

### decision l4-checks-primitive-destinations-before-overwrite
Where the graph relies on a primitive type to allow overwriting a pending destination, L4 checks that any value still present there at the end of the row fits that type.
- rejected: an agent proposed checking the shape of every intermediate write in the row; the architect rejected it for the owner, because every write would need type information and the machine records and their proofs would change more widely.

### decision l4-program-form-limits-referent-steps-at-bindings
L4's program form requires projections from a reference variable to start with a referent step and allows no other referent step in a path binding a reference.
- rejected: an agent proposed checking every resolved local target of a write to existing storage for ownership and liveness; the architect rejected it for the owner, because that adds a graph premise and misses malformed projections never used for writes.
- rejected: an agent proposed requiring the location witnessing frame agreement to have no referent step in its known path; the architect rejected it for the owner, because that changes the shared invariant and requires checking again which runs meet its premises.

### decision l4-cell-lawfulness-is-a-realization-premise
L4 requires distinct parameters and L3's `LawfulCells`: slot maps bounded and injective below capacity, ordered fixed extents, unsegmented windows, primitive words, no primitive handle.
- rejected: an agent proposed excluding segment steps in cover suffixes; the architect rejected it for the owner, because this also excludes a call whose segment stays fixed across both writes (data: `research/investigations/spec-redesign/LEAN-L4.md`).
- rejected: an agent proposed checking the slot bound in the fit of each stored value; the architect rejected it for the owner, because that traverses the logical offsets of every window again and changes every proof of fit.
- rejected: an agent proposed keeping both the type table's proof and the check on each value; the architect rejected it for the owner, because the extra traversal repeats the bound that calls and reads already share.
- rejected: an agent proposed a premise on each statement that reads the cells: the step, call and transfer obligations, the frame invariant and the theorem joining them; the owner rejected it, because about ten statements and a proved theorem would change, and each block writing beside them.
- rejected: an agent proposed requiring distinct parameter bindings and disjoint primitive and handle types only for release and counting; the architect rejected it for the owner, because the shared premises let all proofs use both facts and the declaration and type tables establish each once.
- rejected: an agent proposed assuming distinct segment extents in the call proof alone until composition; the architect rejected it for the owner, because other blocks would still admit overlapping segments and composition would require changing and checking the call proof's interface again.
- rejected: an agent proposed recording segment boundaries in the Lean model so that increasing boundaries keep segments apart; the architect rejected it for the owner, because that rewrites the shared segment description and other blocks' proofs and fixtures, and delays the call proofs.
