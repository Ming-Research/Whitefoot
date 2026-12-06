# Kernel Specification

## 1. Scope, trusted base and safety statement

This chapter owns the trusted base, the scope of the language this document defines, and the safety statement: three theorems that follow from the rules of the other chapters taken together, and that reject nothing of their own.

[SCOPE-1] This document defines the complete writer-facing kernel: values and functions have only the ordinary declaration, type, ownership, effect and contract judgments defined here, and an implementation language or a linkage adds no source-language category or permission.
Rejection: none.

[SCOPE-2] A program is accepted exactly when it parses under the canonical grammar and satisfies every judgment of this document.
Every obligation of a partial operation is proved by the deterministic checker before lowering; a writer supplies a missing fact with executed control flow, a checked loop-header or local invariant [REL-1], a certificate [PRF-1], or a verified contract across a function boundary [REL-1].
An obligation that is not proved rejects the program by the rule that owns it: no operation receives a runtime fallback and no writer statement can request one.
There is no writer-emittable unchecked state, and nothing a writer states is trusted without the checker's derivation; the sources of facts are [STATE-2]'s.
Rejection: none.

[SCOPE-3] The safety statement [SAFE-1, SAFE-2, SAFE-3] holds on the condition that the trusted base is correct, and the trusted base is exactly: the compiler and the checker; each definition the build supplies for a declaration [HOST-2]; the runtime; the allocator of the one heap [STOR-8]; the operating system and the target machine; and the host, whose execution histories meet appendix B.
A definition the build supplies implements its ordinary declaration with the value, ownership, effect, contract and call-lifetime meaning a body of the language would give it, and its implementation language and build binding change no acceptance and no permission.
The availability of resources is outside the source outcome model: exhaustion of the heap, of a stack, of an operating-system quota or of a resource the runtime needs to start may stop an execution [EXEC-8] with no value, status or release of the language.
That placement defers no obligation: each obligation of layout, stride, address, target domain or parallel independence is proved before the operation it governs is emitted.
Exhaustion establishes no fact, grants no fallback path and turns no unproved operation into an accepted one.
Rejection: none.

[SAFE-1] No execution of an accepted program reaches a stuck state: for every accepted program, every input of an execution [EXEC-7] and every host whose histories meet appendix B, each strand that has not completed and takes no further step waits legally, has met resource exhaustion, or belongs to an execution that has ended [EXEC-8].
This theorem follows from the rules of chapters 2 to 13 taken together, on the condition of [SCOPE-3]; it adds no judgment of its own.
Rejection: none.

[SAFE-2] Every fact the checker records at a program point of an accepted program holds at every arrival of an execution at that point: for every input of the execution and every host whose histories meet appendix B, each fact whose condition holds is true under the valuation [STATE-1] gives that arrival.
This theorem follows from the rules of chapters 2 to 13 taken together, on the condition of [SCOPE-3]; it adds no judgment of its own.
Rejection: none.

[SAFE-3] No execution of an accepted program has a race [EXEC-4], for every input of the execution and every host whose histories meet appendix B.
The order in which atomic statements take effect is an input of the execution [EXEC-7], so this theorem excludes data races and no other race condition.
This theorem follows from the rules of chapters 2 to 13 taken together, on the condition of [SCOPE-3]; it adds no judgment of its own.
Rejection: none.

[CAP-1] The kernel defines no writer-visible capability category and no concurrency permission beyond those its other rules give: the overlap relation [OWN-7] and the effect row [EFF-1] decide interference, the start of a context [WAIT-3] is its one concurrency construct, and the overlap permissions are [PAR-1, PAR-2]'s.
A shared object [SHARE-1] adds no overlap permission.
Rejection: none.

[ERR-4] An expected failure of the environment or of an input that an operation's contract represents is a value the operation delivers, and every other obligation attached to source execution, of a function, an operation's domain, a bound, a layout, an address, a target domain, a reference's validity [REF-2] or a separation at a call [EFF-5], is a source obligation whose failure is a rejection.
An operation's classification is fixed by its row of the operation table [OP-17] and the obligations attached to it, never by a call site.
Rejection: none.

[EFF-4] An execution ends by its own source only at the return of its entry [PROG-3] or at a context's end event [HOST-2], and neither is taken because a proof or a check failed: accepted source has no writer-reachable abort, exception, unwinding edge or runtime proof fallback.
Rejection: none.

[META-2] No rule's meaning depends on the context around what it judges, and no rule supplies a default.
Rejection: none.

## 2. Execution model

This chapter owns the machine the rest of the document judges programs against: values and their equality, storage identity, handles and the objects they name, places and the store; what one step does for each row of the construct table; release; strands and their interleaving; the inputs of an execution and its external history; the four ways the machine stops, which are stuck, a legal wait, resource exhaustion and the end of the execution, and its progress; and the five definitions of root, place, access, strand and race. The machine holds concrete values only, and no fact or proof.

[EXEC-1] A value is the result of one evaluation, and it never changes.
Two values are equal exactly when their contents are equal, and one row of the operation table applied to equal operand values gives equal result values [OP-17].
An aggregate value is a tree of the parts it owns and holds no reference [TYPE-8], so no reference hides in a stored or generic part, a value moves by copying its bytes, no judgment of this document depends on where a value is stored, and no execution observes an address.
Rejection: none.

[EXEC-2] A place is a root and a path, and a root is one of four kinds, each admitting the accesses [EXEC-3] that a step of a construct table row makes through a path into it: a binding of one activation admits reads, writes and consumptions; the state of a shared object admits them only within an atomic statement on that object [SHARE-2]; an immutable root, a constant or the value of a frozen object, admits reads only; and the word of a one-word cell admits only its reads and claims, each a shared effect [SHARE-3].
A root's storage identity is not a value: a binding has new storage in each activation of its function, an allocation is new storage each time it runs, and an object is new each time it is created.
The store maps each place to the value it holds or to no value; a place exists while every proper prefix of its path holds a value, and the places under a place are those its path is a proper prefix of.
The value of a reference variable is a path [REF-1], and in one execution a reference selects one target.
A handle is a value that names one object: a shared object, whose root is its state; a frozen object, whose root is its value; or a one-word cell.
The creation of an object is a step of its own: it makes an object distinct from every object that exists, moves the value it receives into the object's root, and gives one handle to the object; a share gives a further handle to the object its argument names.
A handle ends when it is consumed, by a close or by its release [EXEC-6]. An atomic statement on an object counts as one handle of it from the step that begins the statement until the step that completes it, and its completion ends that handle. The handles of one object end in one total order, an input of the execution [EXEC-7].
The end of the last handle of an object is followed by the object's end of life, a step of its own: when that last end is a close of a shared object, the close receives the state, which then belongs to its caller; otherwise the object's state or value is released once [EXEC-6].
The admitted accesses govern the steps of construct table rows only; the creation and the end of life of an object are steps of this rule.
Rejection: none.

[EXEC-3] An access is a read, a write or a consumption of one place: a read gives the value the place holds, a write gives the place a new value, and a consumption takes the value the place holds and leaves the place, and every place under it, holding no value, which counts as a write of each of them.
The release of a value and the end of a handle are consumptions of the place that holds it.
Two accesses overlap when their places overlap [OWN-7].
A construct table row [GRAM-13] gives the accesses of its step, and the declared effect [EFF-2], the interference of a call's arguments [EFF-5] and the parallel footprint [PAR-1] each take an access by its kind and its root.
Rejection: none.

[EXEC-4] Two accesses race when different strands [WAIT-2] make them, their places overlap [EXEC-3], at least one of them is a write or a consumption, and neither happens before the other.
Happens-before is the transitive closure of five orders: the order of the steps of one strand; each step a strand makes before it starts another strand happens before every step of the started strand; every step of a strand happens before the join that waits for it; the one total order of shared effects [SHARE-3]; and the end of each handle of an object happens before the object's end of life [EXEC-2].
Rejection: none.

[WAIT-2] A strand is a sequence of steps that executes one step at a time, in the order its constructs define: each context is a strand, the entry [PROG-3] executing in the root context and each start [WAIT-3] beginning one further context, which executes the started call; and each member of a run of statements, or of the iterations of a counted loop, that an implementation overlaps under [PAR-1, PAR-2] is a strand, the members starting together after the step before the run and joined before the step after it.
A call that does not start a context executes in its caller's strand, in order, and the steps of different strands interleave.
A strand waits legally at a host call until the host has produced its outcome [HOST-2], at an atomic statement until the statement takes effect [SHARE-3], and at a join until the strand it joins has completed.
An overlapped member accesses, for each cell it accumulates [PAR-4], a copy of its own, a binding new to that member: for an operation accumulation the copy starts at the row's accumulation identity [OP-17] and the join combines the members' copies into the cell in member order; for a mark the copy records whether the member marked the cell, starting unmarked, and the join writes the mark to each cell some member marked and to no other.
While every strand, from every point of its execution, reaches in finitely many steps its completion or a legal wait, each strand that does not wait, or waits for a host outcome that has been produced or for a strand that has completed, eventually takes its next step, and each atomic statement that has begun, and that has no guard or whose guard is true in its object's state and in the one-word cells it reads [SHARE-3] at every point from some point on, eventually takes effect.
No overlapped strand contains a waiting call [PAR-1, PAR-2], so an overlapped strand never waits for the host.
Rejection: none.

[EXEC-5] A step executes one row of the construct table [GRAM-13]: it reads the row's operands, makes the row's accesses in their order, computes the row's value or creates its identity, and moves control as the row states, and the value an operation computes is the result value of its row of the operation table [OP-17].
A step is defined exactly when the domain of its operation table row holds in the store before the step and each access the row makes has a place that exists [EXEC-2], that holds a value when the access is a read or a consumption, and whose root's kind admits that access [EXEC-2].
A release [EXEC-6] is defined exactly when the place it consumes holds a value, and the creation and the end of life of an object [EXEC-2] are defined whenever the step that causes them is.
Rejection: none.

[EXEC-6] A release of the value a place holds is a step that consumes the place [EXEC-3]: it releases each part the value owns, in the order of [PROV-6]'s walk, frees each allocation the value owns, and ends each handle the value is [EXEC-2]; a value whose type's release cell does no work [TYPE-12] is consumed with no other effect.
Where a program's releases are and on which edges they execute is [STOR-3] and [LIV-1]'s, and no release executes code a program wrote.
Rejection: none.

[EXEC-7] The inputs of an execution are exactly: the outcome the host produces for each host call [HOST-2]; which of several outstanding host operations has its outcome produced first, and how the host effects of different strands interleave; the one total order of shared effects [SHARE-3]; the order in which the handles of each object end [EXEC-2]; which of several ends of the execution executes first [EXEC-8]; and each value a row of the operation table or a declaration of appendix A or B states to be an input of the execution.
The interleaving of steps that are neither host effects nor shared effects is not an input, and where a strand executes, and whether two strands execute at the same time, are not observable.
The observable behavior of an execution is its external history of host execution events [HOST-2] and the way it ends [EXEC-8], and two executions that receive the same inputs in the same order execute every context identically.
Rejection: none.

[EXEC-8] A strand that has not completed and takes no further step is in exactly one of four stops: it waits legally [WAIT-2]; it has met resource exhaustion [SCOPE-3]; its execution has ended; or it is stuck, which is every other case, its next step not being defined [EXEC-5].
An execution ends at the return of its entry [PROG-3], at a context's end event or at the host's termination of it [HOST-2], with the status the end carries, which the build reports as it reports a status the entry returns: no strand takes a step after it, so no join, release or other scope exit executes, every host operation whose outcome was produced keeps the effect it took, and an outstanding host operation has taken effect wholly, in part or not at all. When several contexts end the execution, the first end to execute ends it.
An execution in which every strand that has not completed waits for an atomic statement whose guard is false or for another strand, and no host operation is outstanding, takes no further step and does not complete; an implementation may stop it with a report, which is not a program outcome [SCOPE-3].
Rejection: none.

[STOR-8] There is one heap, which the trusted base provides and synchronizes internally [SCOPE-3].
Allocation is total in the source: no allocation fails or traps, and no allocating operation delivers a failure.
Exhaustion of the heap ends the program from the trusted base [EXEC-8], so no value is handed back and no place holds a value whose owner has vanished.
The arithmetic that computes the size of an allocation never wraps, each size being computed as [OP-9] states.
Addresses are not observable [EXEC-1], so the allocator's concurrency does not change what an execution does.
Allocation and release add no entry to an effect row [EFF-1] and never keep two statements from overlapping [PAR-1].
Rejection: none.

## 3. Lexical structure and canonical form

This chapter owns the lexical structure of source text and the one spelling of each construct.

## 4. Grammar and the construct table

This chapter owns the grammar, whose productions of relations belong to chapter 10, and the construct table: one row for each kind of statement and expression, stating what the construct reads, the value it computes or the identity it creates, its accesses and what each contributes to the declared effect, to the interference of a call's arguments and to the footprint of parallel overlap, where control goes and the obligations it owes.

### Construct table

| Construct | Operands read | Value computed or identity created | Accesses (one or more; each a read, write or consumption with its place) | Declared effect | Call interference | Parallel footprint | Control | Obligations | Owning rule |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |

## 5. Modules, packages and programs

This chapter owns the module graph, packages, and the entry of a program.

## 6. Types and type properties

This chapter owns types, the type property table, name resolution, generics and constants.

[TYPE-12] Every type form has one row of the type property table, and a rule names a type only through a property in that row.

| Type form | Copy | Drop | `==` | Placement | Subscript (slot map injective; contiguous) | Measures | Release does work | Changes by itself | Shared access (shared handle; one-word cell; host handle) | Layout ceiling | Reference origin |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |

Rejection: none.

## 7. Places, ownership and references

This chapter owns the one overlap relation on places [OWN-7], liveness, the derivation of releases, and the validity of references.

## 8. Operations

This chapter owns the operation table, the interval of a value, the domain predicate of each row of the table, and the window operations, each defined as a transformation of the store.

### Operation table

| Operation | Operand types | Result type | Domain (proved in the state before the step) | Result value | Result facts (published once the domain is proved) | Domain predicate | Accumulation identity |
| --- | --- | --- | --- | --- | --- | --- | --- |

## 9. Functions, calls and effects

This chapter owns the callable boundary, effect rows, `propagate`, recursion and tail calls, and host execution events: a context starts a host call, the host produces its outcome, the context resumes with that outcome, a context ends the execution, or the host terminates it. Each event names its source, its context, the outstanding call it concerns and its change of state.

## 10. Relations and contracts

This chapter owns the one relation language and the five places it is written: `requires`, `ensures`, type invariants, loop and local `invariant`s, and range clauses; the domain atom; and, for each read in a relation, its binding environment, its domain, the version it reads, at entry or at exit, and who proves that domain.

[REL-1] A relation is a Boolean combination of atoms. An atom is a comparison between two affine integer expressions, or a domain atom: the domain predicate of one row of the operation table, the row's selected type arguments in order, the identities of its operand values in order, and a polarity. A range clause adds one bounded `forall` outside such a combination. Every place that states a relation uses this one language.
Rejection: none.

## 11. Proof

This chapter owns the state and its meaning, a valuation for each arrival at a point; the entry content of a reference parameter's referent, which is known only on the paths its effect row and contracts read; facts and the conditions under which they hold; the sources of facts; joins and loop headers; the one derivation, its structural ceilings, and a required obligation over a ceiling, which rejects naming that ceiling; certificates; invariants; and the redundancy rules.

[STATE-1] The state at a program point maps places to symbolic values and holds facts about those values, each with the condition, over the branches taken, under which it holds; along one path facts are only added. For each concrete arrival at the point there is a valuation of the symbolic values consistent with that arrival's activation, the current iteration of each enclosing loop and the edges its activation took, under which every place holds the content the state gives and every fact whose condition holds is true. Two distinct symbols show neither that their values differ nor that the objects they name are distinct, and the state holds no fact about object identity.
Rejection: none.

[DER-1] An obligation is a relation that must be derived at one program point, and one derivation, fixed and terminating, derives every obligation. A harder proof is written as the steps of a `use` certificate and checked by the same derivation.
Rejection: none.

## 12. Concurrency and overlap permission

This chapter owns strands; shared objects, of which a map may be a field; atomic statements, each of which touches one shared object; the order of host effects; and the permission to overlap, judged by accesses and by values, where an author's `apart` over a ceiling is a certificate that fails and rejects, and a permission the implementation tries over a ceiling is only not granted.

### Overlap permission

The machine executes each strand's steps one at a time in the order they define [WAIT-2]. An overlap permission is a licence an implementation may take within one strand, never an obligation: it may execute two members of that strand overlapped, each then a strand of its own [WAIT-2], a member being one statement of a block or one iteration of a counted loop. Taking a permission changes no observable of the execution.

[PAR-1] Two members of one strand may be executed overlapped when each pair of their accesses of which at least one writes is either disjoint or a pair of accumulating accesses of one cell.
A member's accesses are the accesses its construct-table rows give in their parallel-footprint column [GRAM-13], its own operand evaluations included, and the accesses each of its calls makes through the callee's declared effect row with the actual paths substituted [EFF-5]; a consumption is a write [EXEC-3]. An access whose place is not resolved overlaps every place.
Two accesses are disjoint when the one derivation [DER-1] proves, in the state before the first member, that their places do not overlap [OWN-7]. Read and read never conflict.
Two accesses are a pair of accumulating accesses of one cell when each is a write that accumulates that cell by values or a read whose value reaches only such writes as their old value [PAR-4].
A member has no permission when it may wait [WAIT-1]; when the declared boundary of a call in it reaches a type whose shared-access cell is one-word cell [TYPE-12], through its parameter and result types, its function-kind parameters and their boundaries, and the boundaries of interface members, judged at the call's concrete substitution, each type and boundary visited once and no implementation body read; or when a construct-table row in it has, in its control column, an edge that leaves the member other than by its normal continuation [GRAM-13].
Two adjacent statements of one block are members this rule judges; a run of adjacent statements may be executed overlapped when every ordered pair of its members may.
An obligation of this rule over a ceiling of the one derivation [DER-2] is not proved, so its permission is not granted and no verdict changes.
Under a permission every place holds, at the end of the overlapped members, the value it holds when they execute in order, and their host effects follow [HOST-1].
Whether, where and how far an implementation overlaps members is not observable, and an implementation that overlaps nothing conforms. The resources an implementation spends on overlapping are outside the source execution [SCOPE-3].
Rejection: none.

[PAR-2] The iterations of a counted loop may be executed overlapped when, for any two distinct values i and j of its binder within its range, the iteration at i and the iteration at j are members that [PAR-1] permits to overlap.
Both iterations are judged in the loop's state after its endpoints are evaluated, the binder holding i in the one and j in the other; storage that an iteration creates is its own.
Every endpoint is still evaluated once, before any iteration, and the binder still takes each value of the range once; a permission changes only the order in which iterations execute and how each accumulated cell's contributions are combined [PAR-4].
A counted loop inside an iteration is judged by this rule on its own; no rule joins two ranges into one iteration space.
When one iteration does not reach its continuation, the overlapped execution has the observables the in-order execution has before that point and none after it.
For this permission, a write through a call accumulates by values when the callee's body accumulates it under [PAR-4]'s judgment through calls.
Rejection: none.

[PAR-3] A counted loop that carries a separation certificate owes, as a required obligation that holds or rejects, that for any two distinct values of its binder within its range each pair of accesses of the two iterations of which at least one writes is disjoint or a pair of accumulating accesses of one cell [PAR-1].
In that obligation, every access of a call is the callee's declared effect row with the actual paths substituted [EFF-5], and a pair of accesses counts as accumulating under [PAR-1] only when the reads and writes of its accumulation lie in the loop body itself, so no other function's body bears on the verdict.
The certificate's proof steps are written steps of that obligation, checked by the one derivation [DER-1] as every certificate's steps are [PRF-2].
The certificate holds when the obligation is proved with its steps; one that does not hold, one over a ceiling [DER-2] included, rejects.
A certificate that has steps is redundant when the same obligation is proved without them [PRF-1]; a certificate without steps is the request that the one derivation prove the obligation, and is never redundant.
A holding certificate establishes only the disjointness [PAR-2] asks for; a permission refused for another of [PAR-1]'s conditions is not granted, as for every loop. Like every proof form it is erased before lowering.
Rejection: [PAR-3] at the certificate, payload the first pair of accesses left overlapping.

[PAR-4] A write of a cell accumulates by values when the value it writes is fixed by the cell's previous value through one row of the operation table that has an accumulation identity, or is one value that every write of that cell writes.
A cell is a place that members accumulate, by an operation accumulation or by a mark. An operation accumulation uses a row that takes the cell's type as both operands and result [OP-17].
An operation accumulation writes the result of a row whose accumulation-identity cell is filled, applied, in either operand order, to the value read from the cell with no write of that cell between that read and this write, and to a value whose definition reads no cell the members accumulate; which values are equal is decided by value equality [EXEC-1], with no proof.
A mark writes one value, which reads no storage, at every write of that cell in every member.
Each cell has one row, or one marked value, across the members; a cell written by an operation accumulation and by a mark accumulates by neither.
Every other access of a member to an accumulated cell is a read whose value reaches only that member's accumulating writes of the cell, as their old value.
Every row with an accumulation identity is total on its type, has no domain obligation, and is associative and commutative with that identity on both sides; so the in-order value of each cell is the row applied over any tree whose leaves are the cell's value before the members and each member's contributions, each once, with any number of identity leaves; and the in-order value of a marked cell is its mark when any member wrote it and its previous value otherwise. So the members' private copies of each accumulated cell, combined at the join [WAIT-2], give every such cell its in-order value.
Through a call, a write of a cell through a reference argument accumulates by values when the callee's body, read with that parameter's referent in place of the cell's root, writes that referent only by such accumulations with the same row, or the same mark, and reads it only as their old values, the chain of such calls being acyclic. This judgment reads the callee's body and serves only a permission the implementation tries [PAR-2], never an obligation that can reject [PAR-3].
Rejection: none.

### Host effects, strands and shared objects

[HOST-1] Host effects are ordered through shared state and in no other way.
Of two host operations that execute in one strand, the earlier takes effect on the host before the later exactly when their accesses [PAR-1] overlap with at least one write [OWN-7]; an order between two host operations exists only through state both reach.
Operations with disjoint accesses have no host order: an overlapped member [PAR-1] and another strand [WAIT-2] may produce host effects interleaved in any way with an independent member, including while an earlier independent member has not completed or never completes.
A program that needs two host operations ordered passes both through one owner whose state both reach [EFF-5].
Rejection: none.

[WAIT-3] A starting call starts a strand that executes the call, and its starter joins that strand at a fixed point.
A starting call is a call whose construct-table row starts a strand in its control column [GRAM-13]. It stands as a whole statement or as the whole right-hand side of a binding statement; its callee may wait [WAIT-1]; every parameter of its callee is a value parameter; and, as a whole statement, its callee's result type has the drop property [TYPE-12].
Executing it evaluates its arguments in the starting strand, moving or copying each into the call, starts a strand that executes the call, and continues the starting strand with the next statement.
The started strand's accesses are the storage its arguments moved or copied into it and, for a binding statement, the binding, so no member of the starting strand overlaps it, and its host effects follow [HOST-1].
The starting strand joins the started one, waiting there until it has completed or the execution has ended [HOST-2]: for a whole statement, when the activation that executed the call leaves by any edge, the started strand having released the call's result; for a binding statement, at the beginning of the first later statement of the binding statement's block that names the binding or contains an edge leaving that block, and otherwise at that block's end, the binding holding the call's result from the join on.
A join is a wait [WAIT-2]. Once the execution has ended no strand takes a further step, so no join completes and no activation leaves; that end is a host execution event, not an abort [EFF-4].
Rejection: [WAIT-3] at the call, payload the failed condition and its repair.

[SHARE-1] The state of a shared object and the value of a frozen object [EXEC-2] are each a value of any type that has the properties this rule states.
A read-only share gives a further handle to the shared object its argument names, through which the state is only read [SHARE-2]; no step turns a read-only handle into a handle that writes.
A handle to a state of a linear type is linear [PROV-6], so each of its handles ends in a close [EXEC-2]. A part of a type is, at any depth, a field, a payload field, an element, an entry of a keyed collection, or owned content. A linear state type has no part that is a handle to a state of that type, the parts of the state a handle names counting here as parts of the handle, since such a handle would keep the object's last close from being reached; it is judged at a generic function's symbolic instance under the classes its type parameters have there, and again at each concrete instance.
Where a value of each type may stand is its placement cell [TYPE-12]. The state is storage of no binding and belongs to no strand [WAIT-2]; paths into it start at it [REF-1], and the binding of an atomic statement [SHARE-2] is the only form that forms one.
A frozen value's type has no part whose shared-access cell is filled [TYPE-12], so nothing it holds changes. A path through its handle's read-only projection is read-only [TYPE-2] and is never moved or consumed [OWN-1]; reading it needs no atomic statement and is admitted wherever a read of the handle is, an atomic statement's guard and block included.
Rejection: [SHARE-1] at the type argument or place, payload the failed condition and its repair.

[SHARE-2] An atomic statement names one handle and gives its guard and block one binding, a reference to the whole state of the object that handle names.
The binding's path is the state [REF-1], so every place the guard and the block reach in that state, the entries of a keyed collection in it among them, is a path from that one root, told apart from the others by [OWN-7].
Every path formed through the binding of a statement whose handle is read-only is read-only, its root and every selected descendant included; reads, and calls whose substituted rows only read those paths, are admitted, while writing, whole-value replacement, exchange and consumption through them are refused. This authority follows reference aliases, projections and call substitution [EFF-5].
The statement reads its handle when it begins, before it holds the state, so the handle forms no path through the binding. The object stays live until the statement completes, whatever the block does with the handle's place [EXEC-2]. The binding is in scope in the guard and the block, and its root leaves scope when the block ends by any edge [REF-2].
An atomic statement is a waiting step [WAIT-1]. Its guard and block contain no call that may wait and no atomic statement.
The guard has the condition judgment of a branch, writes no path, and reaches no path whose type, or a part of whose type [SHARE-1], has a changes-by-itself cell that holds [TYPE-12]. The guard and the block may read one-word cells, each read taking effect on its own [SHARE-3].
The guard and the block together name the binding.
The statement's accesses are its handle, read, and the accesses of its guard and block from which every path that starts at its state is removed.
Rejection: [SHARE-2] at the statement, handle, guard or place, payload the failed condition and its repair.

[SHARE-3] An atomic statement takes effect at one point after it begins and before it completes.
Its guard and block execute with exclusive access to the state of its object, and every read and write they make of that state takes effect at that point. When the statement has a guard, the guard is true at that point, with that state and with each one-word cell it reads as that read observed it.
The shared effects are atomic statements, closes [EXEC-2], and the reads and claims of one-word cells [EXEC-2]. They take effect in one total order across strands [WAIT-2], respecting the order of members that are not overlapped in each strand and the order of effects whose calls have returned before another begins.
Each read or claim of a one-word cell takes effect at its own point, separate from the point of an atomic statement that contains it; the value read is the cell's value immediately after that point. Two reads of one cell in one statement may therefore observe different values. A one-word cell publishes no contents of any state.
A statement whose guard is false at every point after it begins does not complete, as a waiting host operation whose outcome never arrives does not complete [WAIT-2]; a statement that has begun and has not taken effect waits while its guard is false, and [WAIT-2] states when it takes effect.
A guard writes nothing and reaches no state that changes by itself [SHARE-2], and its strand executes nothing else while it waits, so its value changes only when an atomic statement changes its object's state or a claim changes a one-word cell it reads; such a claim wakes it. How many times an implementation evaluates a guard is not observable.
An implementation may hold less than a statement's state, or hold it together with other statements, wherever the program's outcomes are those it has when every statement's guard and block execute with exclusive access to the whole state; a part of the state that a fact of the statement's checking names counts as accessed by the statement, whether or not its code reads it.
Rejection: none.

## 13. Rejections, diagnostics and checked compilation

This chapter owns the common model of a rejection, the order across rules, the command that deletes redundant source mechanically, the authority of lowering, which comes from the analysis phase of the program's one IR together with its proof record, and the target-stage obligations of storage layout, discharged once a target is selected [STOR-6].
