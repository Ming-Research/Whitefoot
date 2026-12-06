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

[SCOPE-3] The safety statement [SAFE-1, SAFE-2, SAFE-3] holds on the condition that the trusted base is correct, and the trusted base is exactly: the compiler and the checker; each definition the build supplies for a declaration [HOST-3]; the runtime; the allocator of the one heap [STOR-8]; the operating system and the target machine; and the host, whose execution histories meet appendix B.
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
A handle ends when it is consumed, by a close or by its release [EXEC-6]. An atomic statement on an object counts as one handle of it from the step that begins the statement until the step that completes it, once however many of its targets name the object, and its completion ends that handle. The handles of one object end in one total order, an input of the execution [EXEC-7].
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
A member of an overlapped reduction [PAR-2] accesses, for each cell of each family it may touch, a copy of its own, a binding new to that member: for a family with an operation the copy starts at the operation's identity and the join combines the members' copies into the cell in member order; for a family with a constant mark the copy records whether the member marked the cell, starting unmarked, and the join writes the constant to each cell some member marked and to no other.
While every strand, from every point of its execution, reaches in finitely many steps its completion or a legal wait, each strand that does not wait, or waits for a host outcome that has been produced or for a strand that has completed, eventually takes its next step, and each atomic statement that has begun, and that has no guard or whose guard is true in its targets' states at every point from some point on, eventually takes effect. A cancellation-state update has the same progress guarantee as an atomic statement with no guard, and a firing that makes a guard true from some point on is covered by the guarantee for guarded statements.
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

| Type form | Copy | Drop | `==` | Placement | Subscript (slot map injective; contiguous) | Measures | Release does work | Changes by itself | Layout ceiling | Reference origin |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |

Rejection: none.

## 7. Places, ownership and references

This chapter owns the one overlap relation on places [OWN-7], liveness, the derivation of releases, and the validity of references.

## 8. Operations

This chapter owns the operation table, the interval of a value, the domain predicate of each row of the table, and the window operations, each defined as a transformation of the store.

### Operation table

| Operation | Operand types | Result type | Domain (proved in the state before the step) | Result value | Result facts (published once the domain is proved) | Domain predicate |
| --- | --- | --- | --- | --- | --- | --- |

## 9. Functions, calls and effects

This chapter owns the callable boundary and function completion, effect rows and their exactness, the interference of a call's arguments, recursion and guaranteed self-tail calls, waiting functions, failures as values with match coverage and the forwarding of a failure, the host call model, and host execution events: a context starts a host call, the host produces its outcome, the context resumes with that outcome, a context ends the execution, or the host terminates it. Each event names its source, its context, the outstanding call it concerns and its change of state.

[FN-1] A function's callable boundary is everything a caller reads of it: its parameters' modes and types, its ordered results' modes and types, its effect row [EFF-1], whether it waits [WAIT-1], and its ordered requirements and ordered postconditions [REL-1].
Every caller, a recursive one included, reads the callee's boundary and never its definition, so a call is checked through the boundary and never by unfolding a body.
A function returns owned values only [GRAM-3, REF-3]; a position found by a search is returned as an index with its bounds relation as a postcondition.
A function writes one result or a list of two or more [GRAM-2]. Each result is one result ordinal, numbered from zero in written order, and the binder spellings of a list are distinct [TYPE-6]; every result judgment applies to each ordinal on its own. A binder's spelling is required, takes no part in the equality of callable signatures, and denotes no runtime storage.
A list's ordinals are handed back together, and a caller names them only through a destructuring binding [GRAM-4]; no expression position produces a result list.
The requirements and postconditions are interface propositions: a Whitefoot definition proves its postconditions [REL-1], and a definition the build supplies satisfies its boundary [SCOPE-3].
The row states which state supplied through reference parameters the function observes or changes, and it is checked both ways against what the body exhibits [EFF-2].
Strengthening a requirement or a postcondition changes the interface every caller sees.
A generic function carries the same boundary over its written type, const and function parameters, and each concrete instance substitutes them before its calls and its body are checked again [FN-2].
A function parameter's signature carries the same parts; its formation and an actual's refinement of it are checked at the binding [FN-4], and the selected actual satisfies its own boundary.
The visibility of a function's signature is the [TYPE-6] table.
A return statement writes one expression for each declared result, and expression i produces exactly result ordinal i's mode and type, with no conversion [TYPE-4].
A use of a reference binding where its referent's value is required is [TYPE-7]'s judgment, and a returned reference is [REF-3]'s, so neither forms a return candidate here.
A function that declares a postcondition takes the stricter result and return-expression shape of [REL-1]; one that declares none keeps every return form this rule admits.
Rejection: [FN-1] at the return statement, or at the extent of its expression whose mode or type differs, payload the declared result list, the written one, and which of count, mode or type differs.

[FN-11] A function completes only by an edge to its return sink: on one structural normal-control graph over its resolved body, every statement is reachable from the body's entry and the body's normal exit is unreachable.
The graph's edges are those the Control cells of the construct table give [GRAM-13]. A statement's normal successor is the entry of its next sibling statement in its block when one exists, and otherwise that block's normal exit; a block's entry reaches its first statement, or its normal exit when it holds none.
The body's normal exit has no successor. The edges are structural: no constant evaluation, proof or backend reachability removes one.
A call with a normal result edge keeps that edge, so it never proves divergence and never stands for a return, even though whether an outside resource is available lies outside the guarantee [SCOPE-3].
Every function completes by a written return whatever its result type; there is no implicit return.
Of several unreachable statements, the one reported follows the deterministic traversal of [DIAG-1]; a statement after a value delivery in the same block is [GIVE-1]'s judgment and adds no rejection here.
The graph, its reachability, and every call and invariant identity of the source are kept for audit even when one concrete instance is proved uninhabited [REL-1]; that proof changes only the instance's checked disposition and lowering authority, and never erases a source node or narrows the written row.
Rejection: [FN-11] at the extent of the unreachable statement's production, or at the function declaration with the extent of its body's closing brace, payload which of the two conditions fails.

[FN-7] A program's entry is an ordinary function, which the build selects and calls with ordinary arguments [PROG-3].
Its name, signature, results, contracts and source callers follow the rules of every function, with no rule of their own for an entry, and the language reserves no entry name. A module program names its entries in its graph [MOD-9].
Selecting the entry, building and binding its arguments, and reading its normal result belong to the build invocation and select no source verdict.
Rejection: none.

[FN-10] A call marked as a guaranteed self-tail transfer [GRAM-5] transfers to the enclosing function without keeping the current activation or growing the stack for the transfer, and it is admitted exactly when these three conditions hold:

1. It is the sole expression of a return statement, and its callee resolves directly to the enclosing source function at that function's own generic arguments [FN-6]; a call to another function, a mutual-recursion edge and a call through a function parameter each fail this condition.
2. After the actual arguments are evaluated in their declared order, every path in every reference argument's path set [REF-1] is rooted at a reference parameter of the current function, never at storage the current activation owns.
3. Every still-live owned binding, the parameters included, admits its ordinary scope release [PROV-6], and no live valid reference binding has a path rooted at a binding whose release is nonempty, since that release runs before the transfer. A release is nonempty when its type's release graph [STOR-3] can perform an action, a type parameter read at its written bound [FN-2].

Every ordinary call and return judgment still applies, contracts, effects, ownership and reference validity included; the marker supplies no proof and changes no result shape [FN-1].
The checked program represents every remaining release [DIAG-2]. After all actual values are captured, those releases run in their ordinary order, then every parameter receives its captured argument, all together, and execution restarts at the function's entry; no caller continuation, result copy or release remains after the transfer.
The transfer leaves the current activation, so before it the activation joins every context its spawns started and has not yet joined [WAIT-3]; a started context holds only the values moved or copied into it, so no reference reaches the replaced activation.
An unmarked call carries no transfer guarantee. The guarantee bounds only the stack the marked transfer keeps, not the stack or heap that argument evaluation, release or the rest of the program uses, and it does not prove termination.
Rejection: [FN-10] at the marked call, payload the failed condition and the offending argument or owner.

[WAIT-1] A function that declares that it waits [GRAM-2] is a waiting function, and a waiting call is admitted only in the body of a waiting function.
The declaration is part of the callable boundary [FN-1] and is not an effect entry [EFF-1].
A call is a waiting call when its callee resolves to a waiting function, directly, through a named interface member, or through a function parameter whose signature waits [FN-3, FN-5].
A waiting function is an ordinary function in every other judgment: its parameters, results, row, contracts, ownership and proofs are checked as any other function's, and a waiting call executes as an ordinary call in its caller's context unless it is spawned [WAIT-3].
The entry [FN-7] may be a waiting function, and a waiting entry runs in the root context [WAIT-2].
Rejection: [WAIT-1] at the waiting call in a function that does not wait, payload the callee and a repair [DIAG-1].

[EFF-1] An effect row is written by the productions of the fence below, and each of its entries names one path rooted at a reference parameter of the same callable, appears once in its category, and is covered by no other entry of the row.

```wf-ebnf EFF-1
effects := "pure" | effect ("," effect)*
effect := "reads" "(" effect_path ")"
        | "writes" "(" effect_path ")"
effect_path := epbase epsuffix*
epbase := IDENT
epsuffix := "." IDENT | "." TYPEID "." IDENT | "[" IDENT erange? "]"
erange := ".." IDENT
```

A row lists read entries and write entries, each naming exactly one path, which is the one spelling of an entry [FORM-1]. A category may appear more than once in a row, and the canonical order is every read entry before every write entry, each in written argument order. The empty row has the one spelling the first production gives it.
A path's root names the storage its reference parameter refers to, so a path never dereferences [FORM-1].
Frame residency is not an allocation, and allocation and release carry no effect entry [STOR-8].
The spellings `external`, `blocks`, `memory`, `world` and `capability` are not grammar atoms, effects or reserved words; they are identifiers wherever any other lowercase identifier is.
A path continues from its root through field selections, enum payload steps, measure and window-part names [TYPE-10, WIN-2], page selections [REF-4], and whole-index or range positions supplied as arguments. A by-value parameter has no entry: the call records the consumption or the read of its argument [EFF-5]. A signature holds no index expression; an index enters a path only through a name that resolves to a value parameter of the same callable, evaluated once at the call. A bare parameter names the whole state that parameter supplies, and a field path only that substate.
For a parameter of either range-reference kind [TYPE-8], the bare root names its element storage, its length measure the captured length, and subscript and range suffixes select within that run [REF-4]; neither kind supplies a capacity, a head, window parts or pages. A measure path names the descriptor word that supports it [OP-15].
The row describes observations and changes of ordinary Whitefoot state. It does not tell memory from outside state, describes no scheduling mechanism and carries no capability category; every type follows the same path, exactness, substitution and ownership rules.
A read entry states every observation at its path and below it. A write entry states that the operation writes, replaces, moves out of or frees the storage at its path and below it, so it states every access there.
An entry is covered by another entry of the row when it is a read entry and the other is a write entry whose path followed by zero or more suffixes is its path, or when both have one category and the other's path followed by one or more suffixes is its path.
Rejection: [EFF-1] at the entry, payload which condition fails: a root that is no reference parameter of the callable, a path repeated in its category, or an entry another entry covers, with the first covering entry in written order.

[EFF-2] A function declaration's effect row is exact: every declared entry is exhibited by its body, and every access its body exhibits lies under a declared entry.
A concrete function declaration exhibits the union of what its body's constructs contribute by the Declared effect cells of the construct table [GRAM-13], attributed and projected as below.
The contribution is syntactic over the whole body. Erased definitions, contracts and proofs contribute nothing, and neither do a counted loop's compiler-owned captures, comparison and update. The separation of a callee's contract reads at a call is [EFF-5]'s.
Every source occurrence contributes, even in an uninhabited instance [REL-1]. No path condition, constant evaluation, proof, optimizer result or backend reachability narrows the structural graph [FN-11].
At a call through a function parameter or a named member [FN-5], the instantiated formal's written row is the boundary; its paths take the same projection as an ordinary callee's, and the selected actual's narrower row never stands in for it. Generic checking keeps formal-rooted contributions under the written bounds, an owned parameter that later has a copy instance included. Concrete checking verifies the containing declaration's row under the same formal interface and checks each actual on its own against [FN-4] and its own row. No adapter, dummy read, widened runtime access or law supplies an exhibited path.
Every access is attributed after ordinary place resolution [REF-1]. A reference parameter's path names the path the reference names, not the reference variable. An access rooted in a formal contributes the most precise static path [EFF-1] admits for its resolved place; a dynamic element or range maps to its nearest statically nameable enclosing path.
An unknown descendant cover maps to its nearest statically nameable containing prefix by the same rule, so no row writes a wildcard. Substitution keeps the actual's captured target and the declared finite suffix for [OWN-7], and does not treat the actual as equal to its anchor.
After a transfer into a local binding or an aggregate field, later accesses are attributed to that destination's resolved storage. A whole-place replacement changes the value at a place without changing its effect root, and no effect root follows an owned value through moves, results or replacements.
A constant root contributes no read, reached directly or through an immutable constant reference. An access rooted only in local storage contributes no enclosing formal-rooted path, also through a local reference; the checked access and its ordinary footprint remain.
A write is admitted only where ordinary ownership admits it [SET-1]; an effect path grants no permission.
At a call, each declared path selects its root formal's actual argument and appends its suffix to the actual's path [EFF-5], and that read or write footprint stays at the call. A projection rooted in a current formal contributes that formal's corresponding path; one rooted only in local storage contributes none.
The actuals' call data are captured after argument evaluation and before the call, and [CALL-6] instantiates entry terms from them and exit terms from each actual's resolved return place. This substitution reads no callee body and keeps no owned-result or exclusive-referent ancestry.
Framing an action out of an enclosing row removes no checked action and no ordinary footprint; optimization is governed by [EFF-3] and by the source's value, ownership and control semantics.
A write entry is exhibited by a write at or below its path, and a read entry by a read or a write at or below its path.
A declaration that exhibits nothing writes the empty row [EFF-1], whether or not it carries erased contracts.
Rejection: [EFF-2] at the exhibited access no entry covers, or at the declared entry no access exhibits, payload which of the two directions fails and the path.

[EFF-3] A call licenses deduplication with, and reordering past, an equal call with equal arguments when its row is empty, it is not a waiting call [WAIT-1], no parameter or result type of its boundary in its concrete instance [FN-2] changes by itself [TYPE-12], the same holds of each callable boundary among its function parameters and named interface members [FN-3, FN-5], and it creates no new storage identity, neither an allocation nor an object [EXEC-2].
The ground is that the heap a call takes from is finite and a duplicated take is a different program [STOR-8], that two creations give two objects, each with storage of its own that a write to it or its release reaches apart from the other [SHARE-1], and that a waiting call's changes to shared objects take effect in the execution's order and appear in no row [SHARE-3].
Eliminating an unused licensed call also needs a proof of termination, and the language has no termination checker, so an unused call is not eliminated.
The empty row excludes state reads and state writes and does not promise termination.
A call that exhibits a write may remain observable when its result is unused, and a call on fresh local state keeps that instantiated effect even though it frames out of the enclosing row. No optimization erases, duplicates, speculates or reorders either call unless ordinary effect-path overlap, closed-state, escape, ownership, control, result, release and surviving-observer proofs establish that exact transformation.
Rejection: none.

[EFF-5] At a call, the callee's row with the actual arguments substituted is compared in pairs, and every compared pair of overlapping paths of which at least one is a write is proved disjoint.
A call's accesses are exactly its substituted row's reads and writes and each by-value argument's consumption or read; its definition, a Whitefoot body or one the build supplies, adds none and is never inspected.
Each path rooted at reference parameter i takes actual argument i's path, and each index or range endpoint name takes the value its own argument supplies, evaluated once at the call.
The substituted effects are compared in pairs: every two that different arguments supply, and every two that one reference argument supplies whose declared paths do not overlap at every position.
The callee's contract-read footprint is every place read through a reference parameter by the requirements and postconditions the call is checked against [REL-1]. After definitions expand it includes range clauses with their binder bounds, guards and conclusions, entry-state reads [MSR-3], measures, and the type invariants its parameters take.
A subscript or range position on a footprint path is either kept, standing for its value at the call, or widened, standing for the whole run at that position. A position is kept when it depends on neither a clause-bound variable nor the result and either lies in a requirement or is formed by arithmetic from literals, named constants, const generics and whole by-value parameters; every other position is widened, a postcondition reading the state its return leaves. So a footprint path through element k of a field, with k bound by the clause, contributes the whole field.
Each footprint path rooted at reference parameter i takes actual argument i's path and joins the comparison as a read supplied by argument i, compared only with effects other arguments supply. The footprint serves only this comparison; the declared row and its exactness [EFF-2], reference invalidation, the caller's facts and scheduling use the call's accesses above.
Two declared paths rooted at one parameter overlap at every position when one is the other followed by zero or more suffixes, or when the first pair of steps at which they differ is one that [OWN-7] and [WIN-2] fix as overlapping whatever values the positions take: two payload steps naming different variants, an index, range or page position and a window's last or filled part, a page position and an element index or range position, a window's next and free parts, or its last and filled parts. Steps compare as written, so two positions of one index, range or page kind are one step exactly when they name the same value parameters. A read of element i and a write of element j of one parameter are therefore compared, and so are a read of a range and a write of an element, while a read of the whole parameter and a write of one of its elements are not, nor are a read of one variant's payload field and a write of another variant's.
Two effects one argument supplies whose declared paths overlap at every position reach that storage through that one parameter, and the callee's body is checked against both [EFF-2]; their writes still act on the caller's facts and invalidate references under clause 3.

1. Two compared effects on overlapping paths [OWN-7], at least one a write, are proved disjoint: by different roots, by index and range positions proved apart, by page positions proved distinct, or by an index, range or page position proved apart from a window's next or free part [WIN-2]. Read/read overlap is admitted. The built-in swap [OP-11] is the one operation whose two arguments may name the same place.
2. A by-value argument contributes a consumption of its place for a move or a read of it for a copy, and a read of every place its offset atoms read, to this same comparison.
3. Every live reference, an actual argument included, receives the invalidations of every substituted write under [REF-2]. A content write at or below its captured target preserves it; being an argument does not protect it from another actual's destructive ancestor write.

A function body is checked against its own row: every statement's effect and every callee's substituted row are exactly covered by the declared row [EFF-2]. A call through a function parameter uses the formal's row, each instance is a direct call, and a supplied function may refine the formal signature [FN-4].
Rejection: [EFF-5] at the call, payload both substituted paths and a repair [DIAG-1].

[ERR-1] A recoverable failure is an ordinary value of one of the two prelude enums that carry a failure or an absence [PRE-1], dispatched by a match [GRAM-12]; there is no exception, unwinding or panic value.
Rejection: none.

[ERR-2] A match is exhaustive: after [GRAM-12]'s arm judgments, each value of its scrutinee's type is selected by exactly one arm.
A labeled arm selects the values its label names [GRAM-12]. An else arm, at most one and the last, selects every value no labeled arm names, and it selects at least one value.
The values of an integer type are its decoded values, max(T) - min(T) + 1 of them counted as a mathematical integer, so a match without an else arm over an 8-bit type names 256 values and one over a 64-bit type names 18446744073709551616.
For a type parameter, coverage holds for every concrete type its bound permits [FN-2].
Rejection: [ERR-2] at the match, payload the values no arm selects, the value two arms select, or the else arm that selects nothing, with a repair [DIAG-1], and every other match the same check reaches that leaves a variant unselected, each with the variants it misses.

[ERR-3] The forwarding construct [GRAM-4] is admitted when its operand is an owned value of the prelude's success-or-failure enum [PRE-1] and the enclosing function's result is an owned value of the same enum with the same failure type, with no conversion [TYPE-4]; the binding it introduces is the owned success payload [TYPE-5].
Operand evaluation follows [OWN-1]: an owned place takes that rule's copy or explicit-move spelling, and an operand that is not a place supplies its owned temporary.
A place reached through a reference, a reference binding used without dereference, a dead root, and an outer affine root consumed inside a loop keep their [REF-2], [TYPE-7], [OWN-1] and [OWN-11] judgments; forwarding grants no read-through, move through a reference, revival, copy or loop escape.
The operand is evaluated once before its variant is dispatched. On success the payload is bound and control goes on; on failure the function returns the failure, and the checked program attaches a derived context record, the function and the node path, to that edge, with nothing written at the site.
That failure return takes the selected-return judgment of [REL-1].
Forwarding is not an exception construct or a scope in which an exception may be thrown.
Rejection: [ERR-3] at the forwarding construct, payload the operand's type and the enclosing function's result type.

[HOST-2] An execution's external history is the sequence of its host execution events, and appendix B gives the histories each host module permits; each event has a source, a context, the outstanding call it concerns and a change of state:

| Event | Source | Change of state |
| --- | --- | --- |
| call | a context | the context's host call becomes outstanding |
| produce | the host | the outstanding call's outcome is fixed; a deadline or a cancellation produces an outcome only while none has been produced, and an outcome once produced does not change |
| resume | a context | the context takes the produced outcome and goes on: a waiting host call completes once its outcome is produced |
| context end | a context | the entry's return [PROG-3], or a waiting host call whose permitted histories end with it, ends the whole execution with a status [EXEC-8] |
| host termination | the host | ends the whole execution [EXEC-8], also at a point where no host call is outstanding |

A host call that does not wait completes without waiting for an outstanding outcome.
A host call that ends the execution does not complete; what holds after either end, the status reported and the first of several ends included, is [EXEC-8]'s.
Only a waiting host call ends the execution by a call, so no overlapped strand holds one [WAIT-2] and overlapped execution never moves one before an earlier statement.
Rejection: none.

[HOST-3] A host function, one an appendix B module declares, is called by the ordinary call rules through its declared boundary alone, its type parameters included [FN-1, FN-2], and no call inspects or classifies the definition the build supplies for it [SCOPE-3].
It reads and writes only through its arguments, within its declared effect row [EFF-5].
Its outcome and what it writes through its arguments are inputs of the execution, constrained only by its contract [REL-1] and by the histories appendix B permits [HOST-2], and it promises no type invariant.
A handle it returns is an ordinary owned value [OWN-1], and a handle that must be closed has a linear type [PROV-6].
Rejection: none.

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

## 13. Rejections, diagnostics and checked compilation

This chapter owns the common model of a rejection, the order across rules, the command that deletes redundant source mechanically, the authority of lowering, which comes from the analysis phase of the program's one IR together with its proof record, and the target-stage obligations of storage layout, discharged once a target is selected [STOR-6].
