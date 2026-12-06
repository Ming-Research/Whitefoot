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

### Owned parts

[OWN-15] The owned parts of the value at a place are that value and, at any depth, the value each place under that place holds [EXEC-2, EXEC-3]; the owned parts of a type are that type and the types the steps below a place of that type select.
A step that reaches a root of its own [EXEC-2], as the state of a shared object and the value of a frozen object are, selects no owned part, so no handle owns the value its object holds. A reference variable holds no storage [REF-1], so no place is under it.
The owned parts of a value or a type other than itself are its proper owned parts.
Every rule that follows a value or a type through what it holds, at any depth, follows its owned parts.
Rejection: none.

### Places and overlap

[OWN-7] Two resolved places overlap exactly when no position of their two paths separates them by the judgment below, and every access, effect, validity, fact and permission judgment that asks whether two places overlap asks this one.
A resolved place is a root and the ordered steps below it: field steps, payload steps, index steps, range steps and page steps, with each `^` step through a reference variable replaced by the path that variable names [REF-1]. Two resolved places whose roots are the states of two targets of one atomic statement have one root or two as [SHARE-2] states them.
Two steps are identical when they are of one kind and select by the same field, the same variant and field, or captured offsets and endpoints that are the same values. Captured offsets and endpoints are immutable values fixed at formation [REF-1], so a later write of a binding that supplied one changes no existing place and retargets no proof about it.
The two paths are compared position by position from the root. A position is transparent when its two steps are identical, or when both are index steps on bases whose subscript is injective [TYPE-12]. Below a sequence of transparent positions the two places either select one storage, when every pair of index offsets in it is equal, or already select disjoint storages.
Two places are disjoint when, at a position all of whose predecessors are transparent, the two steps provably select different storages: two field steps of different fields; two payload steps of one variant that select different fields of its payload; two index steps on bases whose subscript is injective [TYPE-12], or two page steps, whose offsets the one derivation proves distinct [DER-1]; two range steps proved disjoint; or an index step and a range step proved apart.
Two range steps are disjoint when the state proves one of `left.end <= right.start`, `right.end <= left.start`, `left.end <= left.start` and `right.end <= right.start`; either empty range suffices because formation already proved each start no greater than its end [REF-4]. An index step and a range step are apart when the state proves one of `index < range.start`, `range.end <= index` and `range.end <= range.start`.
Two payload steps that name different variants of one enum [TYPE-2] select the same storage and overlap.
Every step below a range step is relative to its range, and every step below a page step is relative to its page, so steps below two range steps, or two page steps, are compared only past an identical pair, while a proved separation of two containing ranges, of an index from a containing range, or of two pages separates all their descendants.
A page step of p [REF-4] is contained in `p.filled`, overlaps `p.last`, and is separated from `p.next` and `p.free` while its captured extent stays filled [OP-10]. A page step and an element index or range step at one paged origin overlap, together with every descendant, since no fact relates an element offset or range endpoint to a page index. A window part is judged by [WIN-2]'s fixed answers.
The relation is over complete paths: with `k < l` proved, `rows^[a][k]` and `rows^[b][l]` are disjoint whatever `a` and `b` are, since the first index position is transparent and the second separates them; with only `k <= l` proved they overlap; and `grid[k]` and `grid[i][j]` are decided at `k` against `i`.
Two places are equal or disjoint when they have one length and every position of their paths is transparent, as `&rows^[i].b` and `&rows^[j].b` are; the exchange [OP-11] reads this judgment.
For [REF-1]'s unknown-depth descriptions, a cover `R.**` overlaps R, every ancestor and every descendant. Two covers, or a cover and an ordinary path, are disjoint only when their known prefixes separate before the unknown tail. When both accesses share a captured current-target identity, their finite relative suffixes are compared by the judgment above. Different suffix fields below unrelated targets in one cover separate nothing. Equal place, possible overlap and possible proper ancestry are distinct judgments, and an unknown tail cannot prove the absence of a destructive prefix.
A pair this rule does not separate overlaps. A call's substituted effect paths are compared with one another in the pairs [EFF-5] selects, and with every live reference's path [REF-2], by this relation; a write removes from the state exactly the places that overlap it [STATE-1]; and overlap permission compares footprints by it [PAR-1].
Rejection: none.

[WIN-1] A window is the value of a type whose row in [TYPE-12] gives the measures `len` and `cap`: a run of `cap` logical slots whose initialized storage is exactly the `len` slots beginning at `head` modulo `cap`, every other slot holding nothing, where `head` is zero for a type whose row gives no `head` measure.
A type whose row gives the measure `len` and no `cap` has no window: each of its `len` slots always holds a value.
No slot carries a tag, an occupancy bitmap or a runtime discriminant; the window is the complete typestate, and no program point can observe a slot inside the window as empty.
`len` is a runtime number stored with the window's storage and is changed only by the operations of [OP-10] and [OP-13].
A subscript `r[i]` selects the element at logical offset `i` and carries [OP-4]'s obligation `i < r.len`, stated against `len` and never against `cap` or `head`; the slot that offset selects is given by the subscript cell of the type's row [TYPE-12].
Rejection: none.

[WIN-2] Besides its slots, a window has four named parts that paths and effect rows may name, each read at call entry: `r.next` is the append slot at index `r.len`, `r.last` is the last filled slot at index `r.len - 1`, `r.filled` is every slot below `r.len`, and `r.free` is every slot from `r.len` up.
Their overlap is fixed data for [OWN-7], read in the state where the two places are compared: an `r[i]` live there, `i < r.len` being proved there, never overlaps `r.next` or `r.free`; any other `r[i]` overlaps both; a range `r[lo..hi]` does not overlap `r.next` or `r.free` when `hi <= r.len` or `hi <= lo` is proved there, and overlaps both otherwise; every `r[i]` and every range overlap `r.last` and `r.filled`, because a row's `r.last` stands for every slot its callee's successive removals from the end reach, one write of `r.last` covering them all [EFF-2]; `r.filled` and `r.free` do not overlap; `r.next` is contained in `r.free`; `r.last` is contained in `r.filled`; and the measure `r.len` is a word of the window's descriptor storage, which an effect row may write [EFF-1] and which overlaps no slot.
A subscript formed in that state is live there by its discharged [OP-4] obligation, a range formed there ends at or below `r.len` there by its discharged [REF-4] obligation, and a reference into a window stays valid only while that bound holds [OP-10]; the place of a fact a write may remove [STATE-1], and an index or range position an effect row takes from other arguments [EFF-5], is live, or ends at or below `r.len`, exactly where the one derivation proves that bound in the state before that write or call [DER-1].
Page references within the filled window use [OWN-7]'s page-step answers.
Parts are vocabulary for effect rows and the overlap judgment only: no program forms a reference to a part, reads one or writes one [TYPE-10], and the append slot is written only by the window operations that append or insert [OP-10].
This vocabulary is ordinary: a user function may declare the same rows a built-in operation declares.
Rejection: none.

### Ownership and liveness

[OWN-1] Every value has exactly one owner, and a place of an affine or linear type rooted in an own-mode binding is consumed exactly once, by an explicit consumption.
A type has two capabilities, copy and drop, given by its row [TYPE-12], and its class is read from them: a type with both is *copy*, a type with drop alone is *affine*, and a type with neither is *linear*; no type has copy without drop.
A consumption [EXEC-3] ends the consumed place and its owned parts [OWN-15]. An own-place selection [OWN-13], a propagation operand [ERR-3] and a destructuring consume [OWN-13] each consume their operand.
Resolving and evaluating the target of an assignment [SET-1] does not by itself read, copy or consume the selected value or its owner.
An exchange [OP-11] is not a consumption: it exchanges the values its two places hold, leaves both roots live, and leaves each root the sole owner of the value the other held.
A consumption of a place rooted in no own-mode binding, such as a place reached through a reference [TYPE-7], is the rejection; whether an own-mode root is still live is judged by [OWN-17] alone.
Rejection: [OWN-1] at the complete consumed `place`, payload the place and the kind of its root, with a repair.

[OWN-16] A use of an owned place is written as a consumption exactly when the place's type lacks copy.
A bare place used as an owned value of an affine or linear type, and a consumption written on a value of a copy type, are each the rejection: a copy value is used bare, one spelling for one meaning [FORM-1].
The spelling is judged once per written body: at a concrete instance of a generic template it is not judged again, and a consumption of a value whose type parameter was bounded by the drop capability or left unbounded denotes a copy there [FN-2].
Rejection: [OWN-16] at the complete `place`, payload the place's type and the spelling its class needs, with a repair.

[OWN-17] A binding is live from its initialization until a consumption of a place rooted in it, and dead from then until an assignment of the complete binding reinitializes it [SET-1].
Any consumption of a place rooted in a binding, of a proper part of it included, kills the whole binding [WIN-3]. Nothing but a reinitializing assignment revives a dead binding, and that assignment's target is judged after its right-hand side, under the liveness [LIV-1] gives at that point.
A use of a dead binding, consuming or not, and a write of a place projected, dereferenced or subscripted from a dead root, are each the rejection.
Rejection: [OWN-17] at the later use or the target `place`, payload the dead binding.

[OWN-13] A selection whose scrutinee is not a place takes an owned temporary, and a selection's binder modes are derived by this rule, stated once and never written.
An integer selection copies its integer value and introduces no payload binder [GRAM-12]; the payload and reference-mode judgments below apply to enum scrutinees.
An own-place scrutinee follows [OWN-1] and [OWN-16]: a copy place is copied and any other place is consumed; binders receive owned payloads, a payload field the arm's final `..` covers takes its derived release [STOR-3] or, lacking drop, refuses the arm by [PROV-7], and a consumed root dies [OWN-17]. A selection through a reference leaves the scrutinee live and binds each payload as a reference naming the scrutinee's path extended by that payload step [REF-1]; its selected place follows [REF-2], while a newly written payload selection needs the state's current variant [STATE-2].
Sibling binders are judged by [OWN-7].
A value selection binds its value from what its arms deliver [GIVE-1]; scrutinee treatment and binder modes are unchanged, and each delivering arm delivers a value of the binding's derived mode and type [TYPE-5], so on the taken arm an owned result is consumed exactly once.
A struct destructuring [GRAM-4] is the struct form of the same destructuring: its operand is a place of a source struct type, and it binds declared fields of that type in declaration order to fresh names, its field names judged exactly as [GRAM-10] judges an arm's. Its binders are ordinary binders of the enclosing block, fresh under [TYPE-6], each receiving its field's declared type and owned mode [TYPE-5].
For a copy operand each bound field is copied, and the source stays live and keeps the fields it does not bind. For an affine or linear operand the destructuring is the destructuring consume: one consumption of the operand [OWN-1], with no surviving residual and no derived release of the consumed value's own storage [STOR-3]; a field its final `..` covers is judged as an arm's covered payload field is.
Rejection: none.

[OWN-11] The body of an ordinary or counted loop is an ordinary block whose own bindings begin and end with one iteration, and a binding declared outside the body has the same liveness on its backedge as on its entering edge.
A binding declared outside the body may be consumed inside it, and the per-iteration judgment is [LIV-1]'s agreement read at this loop's head: a body that consumes such a binding and reinitializes it before the backedge [SET-1] agrees, and a body that leaves it dead does not.
Every edge that continues the loop owes this agreement on the state it delivers to the loop's head, after the scope-exit reference invalidations of [REF-2].
The backedge read here is the structural one [FN-1]: it carries the state the body reached whether or not the body's own fallthrough is executable, so a body that consumes such a binding and then leaves the loop is judged on that state exactly as a body that falls through is.
A counted binder may be copied and may have a reference formed to it [REF-1], but it may not be consumed and may not be passed to a callee whose row declares a write of it [EFF-1]; source writes of it are refused by [SET-1].
These restrictions are checked for each enclosing loop, so nesting never grants an outer binding to an inner body.
A binding declared outside the body whose liveness on the backedge differs from its liveness on the entering edge is the rejection, since one iteration would start in a state the previous one did not leave.
Rejection: [OWN-11] at the loop, payload the binding and its liveness on each edge.

[LIV-1] A binding's liveness is a property of a program point, not of a path: at every join of the conservative structural normal-control graph [FN-1], every predecessor agrees on the liveness of every binding in scope.
The loop-head instance is [OWN-11]'s judgment, which owns its violation and reads the structural backedge; every other join is judged here and takes the predecessors that reach it.
This agreement is judged before any capability limit of a conforming checker reports an unsupported join, so a disagreeing pair of predecessors is a source rejection and never a stop.
Because liveness agrees at every join, whether a derived release runs on an edge leaving a scope is not runtime state: on every edge that leaves a scope [FN-1], every binding of that scope live on that edge takes its derived release there unconditionally, and a dead binding takes none [STOR-3]. Which release runs inside a live value may still be selected by that value's own discriminant.
This rule states the liveness premise that [SET-1] judges at target evaluation, after a right-hand side, and that [OWN-11] reads at a backedge; it adds no scope-exit action and removes none.
A join at which two predecessors disagree on a binding's liveness is the rejection.
Rejection: [LIV-1] at the join, payload the binding and the two disagreeing predecessors.

### Values that cannot be dropped

[PROV-6] A value whose type lacks drop leaves a scope by exactly two routes: consumed whole, or destructured whole [OWN-13].
Lacking drop is a property of the type, given by its row [TYPE-12], and never of a scope; a value whose type has drop keeps exactly the disposition [OWN-1] and [STOR-3] give it.
An affine value has those two routes and also the one derived release [STOR-3] carried on every edge that leaves its scope [LIV-1]; an affine value is released early by consuming it into a function that consumes its parameter and ends, which the prelude supplies.
No operation releases an element whose type lacks drop: a window [WIN-1] of such elements lacks drop itself, and the program takes every element out and consumes it, and then, with the window's length proved zero, consumes the empty window by the operation that consumes an empty window [OP-14]. A window whose row places it only as the content of its owner [TYPE-12] is consumed by that operation together with its owner, which frees it.
A binding whose value's type lacks drop and that is live on an edge leaving its scope is the rejection.
Rejection: [PROV-6] at that edge's statement, payload the binding and the declaration that removes drop or the written bound that withholds it, with a repair offering exactly the routes that remain.

[PROV-7] A consumption that leaves owned parts of a value behind is admitted exactly when none of the parts it leaves lacks drop. A consumption of a proper owned part [OWN-15] of the value a binding holds leaves every owned part of that value that is neither on the path from the binding to the consumed place nor under that place; an own-place arm or a destructuring consume [OWN-13] leaves the fields its final `..` covers.
The refusal is stated over the consumption, so it reaches every consuming use of that part [OWN-1], a consumption out of a field [WIN-3] included.
Rejection: [PROV-7] at the complete consumed `place`, or at the arm or destructuring whose `..` covers the part, payload the remaining owned part that lacks drop, with a repair.

[WIN-3] There is no take operation and no hole: a consumption out of a field consumes the whole owner, and a consumption out of an element is refused.
When a field is consumed the owner ceases to exist, and each of its other owned parts [OWN-15] takes its derived release [STOR-3]; a remaining owned part that lacks drop refuses the consumption by [PROV-7].
A destructuring consume and an own-place arm bind the fields they name and cover the rest with `..` [OWN-13], a covered part that lacks drop refusing them by [PROV-7].
A value leaves a window slot, or a slot of a type with no window, only by a window operation that moves a boundary or relocates slots [OP-10], by the atomic in-place update [OP-12], or by the exchange [OP-11]; a consumption out of such a slot is the rejection.
Rejection: [WIN-3] at that `place`, payload the slot's storage and its element type, with a repair.

[WIN-4] An assignment over a live owned place releases the old value [STOR-3] exactly when the old value's type has drop, and is refused when it lacks drop.
A dead binding holds no old value, and its reinitialization [SET-1] releases nothing.
An assignment over a live owned place whose type lacks drop is the rejection.
Rejection: [WIN-4] at the target `place`, payload the place's type.

### Release

[STOR-3] Deallocation and resource release are derived by the compiler and explicit in the checked program [DIAG-2]: every release is represented before lowering, and runs exactly once on every source control-flow edge that leaves its owner scope.
Release actions on an edge that leaves scopes run innermost scope first and in reverse declaration order within each scope; [FN-10] places a guaranteed self-tail transfer's releases before that transfer.
Host termination caused solely by unavailable external resources under [SCOPE-3] is not a control-flow edge, and this specification makes no source-level cleanup promise for it.
A binding's value is released at points the checked program fixes; the state of a shared object and the value of a frozen object belong to no binding, and [SHARE-1] fixes their release.
Every edge that leaves one entered body of a counted loop normally carries exactly once every derived release for the body scopes it leaves, innermost scope first and in reverse declaration order within each scope. On the body's fallthrough and on an edge that continues that loop, those actions complete before the hidden counted update [FN-1]. The header's false edge never enters the body and carries no body-scope cleanup, and no exit duplicates an action an inner scope edge already carries.
The release action of a type is given by its row [TYPE-12], not by a fixed enumeration of memory-reclamation actions. The derived release of a value is one walk over its owned parts [OWN-15] whose type's release does work: the fields of a struct [TYPE-2] in declaration order, the payload fields of an enum's active variant selected by its discriminant, and the initialized slots of a window, or every slot of a type with no window, in ascending logical index order; each owned part is released before the value that holds it, and each visited part runs its type's release action.
The walk never enters the object a handle names, since that object's value is no owned part of the handle [OWN-15]: a handle's release is its row's action.
A release of a full storage needs no emptiness premise.
A type that is one of its own proper owned parts [OWN-15] makes the walk's depth a runtime quantity and is admitted: its derived release is one release action per type, entering itself where its owned parts close, and every compile-time judgment of this rule reads each type once, so its traversal terminates on cyclic type descriptions.
No source declaration, annotation, attribute, contract or binding attaches a finalizer or any other user-defined action to a value's release.
A successful assignment [SET-1] derives no finalizer, no cleanup edge and no release beyond the old value's own: a copy target's previous value needs none, and the previous value of a target whose type has drop takes the release [WIN-4] states.
Rejection: none.

### References

[REF-1] A reference is a local name for a path, and a reference variable holds no storage of its own.
A path starts at a local binding, a parameter, a named constant [CONST-2] or the state of the object an atomic statement's target names [SHARE-1], and continues through field steps, `^` steps (a reference's referent [TYPE-7]), index steps, range or page steps [REF-4], and payload steps.
A payload step is available only while the state holds that the enum holds that variant, which a selection arm establishes [STATE-2] and which any write to the enum ends [REF-2].
The storage a reference variable names is reached only through `^` [TYPE-7]: every place, subscript, field step, payload step and measure read through a reference variable `p` is written under that step, as `p^`, `p^.field`, `part^[i]`, `part^.len` and `p^.Some.value`.
Binding a name to a reference variable makes that name an alias of the same path, not a copy of the referent, and passing a bare reference variable where a parameter of that reference kind is expected passes that reference.
Resolving a place whose `^` step names a reference variable replaces that step with the path the variable names, recursively, and every [OWN-7] judgment reads resolved places.
An index inside a path is evaluated when the reference is formed; the path records that value, and later writes of the bindings it read do not change it.
A binder whose initializer forms a reference, or is a value selection every arm of which delivers a reference, takes that reference kind [TYPE-8] rather than a type [TYPE-5, GIVE-1], and is itself a reference variable.
An assignment whose target is a reference variable and whose right-hand side forms a reference rebinds that name and writes no storage, so [SET-1]'s value-target judgment does not apply to it.
At a control-flow join, the join of a value selection's delivering arms included, a reference variable's target is the union of the path sets its incoming edges may name, and every check on it holds for every member of that set. A loop-carried rebinding may extend its path through itself, and its finite checking description is the loop-header summary below, not an enumeration of runtime path depths.
For each loop header and reference holder that a structurally continuing body path may rebind, the checker retains one possible-location description per ultimate root, seeded with the entering paths.
A description is either the finite set of entering static path shapes with opaque captured offsets, or a known prefix R followed by an unknown descendant cover, written `R.**` in this specification only. The cover includes R and all its finite owned descendants; it is not writer syntax. Distinct roots are never dropped.
A contribution joins the description for its root as follows. An incoming static shape already present in the entering set keeps that set; each potentially rebound index, page index or range endpoint has a finite opaque identity distinguished by loop, holder, path and endpoint. Otherwise the join takes the longest common definitely identical prefix of the existing alternatives and the incoming cover and appends `**`. Unequal or nonidentical captured selectors end that common prefix. A summary contains no nested `**`; further descent is absorbed by the cover. Once introduced, a cover's prefix may only shorten. A reset can add a root or shorten an anchor, and does not narrow the settled header.
Entry and continuing rebinding contributions propagate in source order, through aliases, joins and nested loops, until no header description changes, and every final judgment uses those settled descriptions. There are finitely many roots and headers, the static alternatives of one root can become a cover once, and a cover's finite prefix can only shorten, so the procedure runs to completion without a pass count, timeout or acceptance budget. Validity and writability meet over all entering and executable backedges, with owner-distinct header dependencies solved simultaneously; an invalid alternative is never discarded because its path is covered. This is an ownership analysis, not an iteration of the state's facts [STATE-1] or an inferred loop invariant.
A summarized description separately retains the referent type, every readonly restriction crossed at formation, and the identity of its current selected target. Each rebound header holder has a distinct target identity for the arbitrary iteration. Straight-line aliases snapshot that target, and checked projections retain their finite relative suffix. Equal covers alone establish neither equal nor disjoint targets. A formation must still check every newly written payload selection, index, range and other partial operation; a cover provides no refinement or numeric fact. Loop exits retain their path-specific post-event state rather than restoring the entering target.
There is no permission marker on a reference; whether a callee may write through a reference parameter is stated by its effect row [EFF-1].
A reference formed to a reference variable is the rejection, since the variable names a path and is not storage.
Rejection: [REF-1] at that `borrow_expr`, payload the reference variable, with a repair.

[REF-2] Reference validity is a fact about a reference, established where it is formed, and a reference is used only while it is valid.
"p is valid" is invalidated when a proper prefix of its selected path is written, or when that path or a prefix is consumed or released, by a statement, a call [EFF-5] or a derived release [STOR-3]; when its ultimate root leaves scope; or by the window-selection invalidations of [OP-10].
Formation checks that the selected place exists. An already selected payload remains that place when its selecting arm ends; the end of the lexical variant fact alone does not invalidate its reference. Selecting that payload again needs a current variant fact [STATE-2]. Replacing its enum or any containing owner invalidates the existing reference as usual. No selected-place witness publishes a variant or arithmetic fact.
Writing the storage at `p`'s path or below it is a content write and does not invalidate `p`.
For a summarized path [REF-1], a potentially overlapping structural write invalidates its witness unless the written place is proved at or below its captured target, or disjoint from its cover. A write through one cursor therefore preserves that cursor and proved aliases, but invalidates unrelated possibly overlapping descendant cursors. An ordinary store to an existing primitive leaf [TYPE-1] cannot remove a selected path and preserves its witness; this excludes measures, window boundary operations, consumptions and releases. It does not preserve facts about the old contents: the write still removes every overlapping place from the state [STATE-1]. Ancestor events above the cover's anchor count, and compound actions apply every member's invalidation; preservation by one write does not exempt a reference from another.
The scope-exit invalidations on an edge that continues a loop [STOR-3] take part in the target header's validity meet [REF-1] before a reference is used in the next iteration.
Prefix and overlap are judged by [OWN-7], conservatively: two index positions on one storage overlap unless proved distinct.
Validity is re-established only by forming the reference again, and a consumption never re-roots an existing reference: after a value is consumed into another binding, references formed from the old binding are invalid and are not reinterpreted as references into the new one.
A reference-validity fact is an ownership judgment and not a fact of the state that the one derivation reads [DER-1].
A use of an invalid reference is the rejection.
Rejection: [REF-2] at the offending `place`, payload the invalidating event, with a repair.

[REF-3] A reference never escapes the function that formed or received it: it may be bound to a local, passed as a call argument and used within that function.
It may not be stored into any aggregate [TYPE-8], may not be returned, and may not be captured by a function value that is stored or returned [FN-5].
A function that finds something returns an index or other owned data, with its bounds relation in its postcondition [REL-1], and the caller forms the reference.
A reference stored, returned or captured as above is the rejection; a `return_stmt` whose selected expression is a reference is that rejection.
Rejection: [REF-3] at the offending `expr`, payload the reference and where it escapes, with a repair.

[REF-4] A range step `[lo..hi]` over a base `x` forms a range reference exactly when the row of `x`'s type in [TYPE-12]'s reference-origin column gives a range kind, under the obligation `lo <= hi` and `hi <= x.len` proved in the state before the step [DER-1].
That row gives the resulting reference kind [TYPE-8]: a contiguous range for a contiguous base, and the run kind, which may cross page boundaries, for paged storage and the referent of a run. Element subscripts of either kind use [OP-4].
Every formation, wherever it is written, a call argument included, captures its endpoints once, and the one measure `len` of the reference it forms equals their difference `hi - lo`; its resolved place is the base extended by that range step [OWN-7]. A range step over the referent of a range reference uses this same rule and keeps the origin's kind. Reference storage and escape are governed by [TYPE-8, REF-3].
A segment index `&s[i]` over a run of segments forms a range reference over segment i, the elements from boundary i to boundary i + 1 that [OP-4] selects, and the selector `&s.all` forms one over every element of `s` in segment order, whose `len` is their total; `all` is not a field and occupies no declaration domain, and in both forms the segment index or `all` is the last step of the reference. As a resolved place [REF-1], `&s[i]` names `s` extended by an index step capturing i, so two segments of one run are separated exactly as two elements are, and `&s.all` names `s` extended by a range step whose captured endpoints are values no relation names, so it overlaps every segment [OWN-7].
A page selection `&p.pages[k]` over paged storage forms an ordinary contiguous range over page k's initialized elements, selected by [OP-4]. After evaluating k it reads `p.len` [OP-15] to determine its extent, and with B from [OP-13] it captures the logical extent `[k * B, min((k + 1) * B, p.len))` in mathematical integers at formation; its `len` is that extent's length and does not grow when the window grows. Its resolved place is p extended by a page step capturing k [OWN-7], and the captured extent is retained for reference validity [OP-10].
A range or page reference ends with the bound that formed it, exactly as any other reference does [REF-2, OP-10].
A range step over a base whose row gives no range kind is the rejection: a wrapped window is two extents, while a range reference has one `len`, and entries of a map are each where their own key keeps them, in no run of storage.
Rejection: [REF-4] at the complete `psuffix`, payload the base's type, with a repair.

[OWN-9] For the duration of a live call, a place its substituted row declares written is reached only through the reference parameter whose entry names it, a statement that overlaps the call touches only storage proved disjoint from the call's writes [PAR-1], a place the call only reads is read-only for that duration, and an owned value is unaliased except by the references formed from it [REF-1]; this is a consequence for the optimizer and adds no judgment.
Rejection: none.

[OWN-8] The checker rejects every program it cannot prove conformant, and the rejection of a sound but unprovable program is not a defect; the diagnostic names the rule and carries a repair [DIAG-1].
Rejection: none.

## 8. Operations

This chapter owns the operation table, the interval of a value, the domain predicate of each row of the table, and the window operations, each defined as a transformation of the store.

### Operation table

| Operation | Operand types | Result type | Domain (proved in the state before the step) | Result value | Result facts (published once the domain is proved) | Domain predicate |
| --- | --- | --- | --- | --- | --- | --- |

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

## 13. Rejections, diagnostics and checked compilation

This chapter owns the common model of a rejection, the order across rules, the command that deletes redundant source mechanically, the authority of lowering, which comes from the analysis phase of the program's one IR together with its proof record, and the target-stage obligations of storage layout, discharged once a target is selected [STOR-6].
