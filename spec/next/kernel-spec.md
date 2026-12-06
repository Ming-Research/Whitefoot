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

### The type property table

[TYPE-12] Every type form has one row of the type property table, and a rule names a type only through a property in that row.
A row's Type form cell names type forms, each written in code with its arguments, or names a class of types in words, and a row may name several forms whose other cells are the same.
A type a row names takes that row, and a type no row names takes the row of its class, so every type has exactly one row; the fieldless opaque structs of the host modules are named by the rows of appendix B, whose table has this table's header.
In a form, `T` and `V` stand for its type arguments and `N` for its const argument; a form written with `N` has constant capacity, and the same form written without it has the capacity its construction gives it [OP-13].
Each other cell is one value of its column or several joined by `; `, and the table of values gives each column's values and the one meaning of each; in a value, `N` stands for a decimal number. A cell holds a value when it is that value or has it among its values, and a shared-access cell is filled when it holds `shared handle`, `one-word cell` or `host handle`.
A cell of a generic form is read at the form's arguments, so each instance takes the cells its own arguments give it.
A type's element type is the type its Parts cell names as elements, and a cell is a type whose Parts cell is `content owned`.

| Column | Value | Meaning |
| --- | --- | --- |
| Parts | `none` | No step is below a place of the type, so the type is its one owned part [OWN-15]. |
| Parts | `fields owned` | Each field step selects that field's type, an owned part [OWN-15]. |
| Parts | `payload fields owned` | Each payload step selects the type of that payload field of its variant, an owned part [OWN-15]. |
| Parts | `elements owned` | Each index step selects its element type `T`, an owned part [OWN-15]. |
| Parts | `content owned` | The field step `inner` selects its content type `T`, an owned part [OWN-15], held in its cell's storage. |
| Parts | `entries owned` | Each index step selects the entry under one key, of type `Option<V>`, an owned part [OWN-15]. |
| Parts | `state reached` | The handle names a shared object, whose state of type `T` is a root of its own [EXEC-2] and no owned part. |
| Parts | `value reached` | The handle names a frozen object, whose value of type `T`, read as the readonly field `inner`, is a root of its own and no owned part, and which nothing writes [SHARE-1]. |
| Parts | `entries reached` | Each index step selects an entry, of type `Option<V>`, of the keyed collection in the state its target names [SHARE-2], a root of its own, so no owned part. |
| Parts | `elements reached` | Each index step selects an element of type `T` of the storage the reference names [REF-1], which is no owned part of the reference. |
| Parts | `by argument` | Its argument's, in each instance [FN-2]. |
| Copy | `yes` | The type has copy. |
| Copy | `by parts` | The type has copy exactly when its declaration carries neither `nocopy` nor `nodrop` [TYPE-2] and each of its proper owned parts [OWN-15] has copy. |
| Copy | `by bound` | Its bound decides it [FN-2]. |
| Copy | `-` | The column does not apply: the form is the referent of a reference kind, which is no type [TYPE-8]. |
| Drop | `yes` | The type has drop. |
| Drop | `by parts` | The type has drop exactly when its declaration does not carry `nodrop` [TYPE-2] and each of its proper owned parts [OWN-15] has drop, the element type of a form of constant capacity zero among them. |
| Drop | `as state` | The type has drop exactly when its state type has drop, so that a handle to a state that lacks drop ends only by a close [SHARE-1]; no owned part decides it. |
| Drop | `by bound` | Its bound decides it [FN-2]. |
| Drop | `-` | The column does not apply, as for Copy. |
| `==` | `yes` | The type is an equality type [OP-16]. |
| `==` | `no` | The type is not an equality type. |
| `==` | `by parts` | Its declaration and its proper owned parts decide whether it is an equality type [OP-16]. |
| `==` | `by bound` | Its bound decides whether it is an equality type [OP-16]. |
| `==` | `-` | The column does not apply, as for Copy. |
| Placement | `any` | A value of the type takes every place [TYPE-9]. |
| Placement | `any but const item` | A value of the type takes every place but a const item [CONST-2]. |
| Placement | `cell content` | A value of the type takes only the content of a cell. |
| Placement | `by argument` | The places its argument's row admits, judged at each place the parameter takes in each instance [TYPE-9]. |
| Placement | `none` | No place: no value of the form is formed, and it is only the referent of a reference. |
| Storage | `inline` | The value is stored inline in its owner or the stack frame, in no allocation of its own [STOR-8]. |
| Storage | `cell` | The value is one inline word naming its cell's storage: one heap allocation that holds its content [STOR-8], or the static storage the content's row gives at capacity 0. |
| Storage | `in a cell` | The value is stored only as the content of a cell, in the cell's allocation. |
| Storage | `in a cell, with pages` | The value is stored only as the content of a cell: the cell's allocation holds its header and page directory, and each page of its elements is an allocation of its own [OP-13]. |
| Storage | `static at capacity 0` | At capacity 0 the value is the shared empty header: immutable static storage that occupies no heap allocation and that no release frees. |
| Storage | `runtime` | The value is inline words naming storage the runtime holds [EXEC-2]. |
| Storage | `by argument` | Its argument's, in each instance. |
| Storage | `-` | The column does not apply, as for Copy. |
| Subscript (slot map injective; contiguous) | `none` | No subscript selects a place of the type [OP-4]. |
| Subscript (slot map injective; contiguous) | `offset` | A subscript takes a `u64` offset i, owes that i is below the base's `len` [OP-4], and selects the element at logical offset i, a place of its element type: the element in slot (`head` + i) mod `cap` of a window [WIN-1], `head` being zero where the row gives no `head` measure; in slot i where the row gives no `cap`; and, in the run a reference names, the element i places after the run's start. |
| Subscript (slot map injective; contiguous) | `entry offset` | A subscript takes a `u64` offset, owes that it is below the base's `len`, and selects the entry under the key at that offset of the key set its target names [SHARE-2], a place of type `Option<V>`. |
| Subscript (slot map injective; contiguous) | `key` | The type holds an entry under every key: a subscript takes as its offset a byte-run reference `&[u8]` or a key-set place [SHARE-2], owes nothing, and selects the entry under that key, a place of type `Option<V>`. |
| Subscript (slot map injective; contiguous) | `segment offset` | A subscript takes a `u64` offset, owes that it is below the base's `len`, and selects one segment, a run of its elements [REF-4]. |
| Subscript (slot map injective; contiguous) | `page` | Its slots are kept in pages of B slots, B being the page length of [OP-13]: slot i is slot i mod B of page i div B. The selector `pages` and a `u64` offset, which owes that it is below the page count, select one page, a run of its elements [REF-4]. |
| Subscript (slot map injective; contiguous) | `injective` | Distinct offsets below `len` select distinct slots: the slot map [WIN-1] is injective there, a definition proved from `len` being at most the capacity, which holds in every state [STATE-1], so disjoint ranges of offsets select disjoint storage and no occurrence owes it. |
| Subscript (slot map injective; contiguous) | `contiguous` | Consecutive offsets select adjacent slots, so a range of offsets selects one contiguous extent of storage. |
| Measures | `none` | The type has no measure. |
| Measures | `len constant` | The readonly field `len`, the number of its elements, which equals its const argument in every state. |
| Measures | `len exact` | The readonly field `len`, the number of its elements, of its segments or of the entries it names; exact: every operation that writes it publishes its value [OP-17]. |
| Measures | `len bounded` | The readonly field `len`, the number of its keys; bounded: an operation that writes it may publish only a two-sided range of it [SHARE-1]. |
| Measures | `cap constant` | The readonly field `cap`, the number of its slots, which equals its const argument in every state. |
| Measures | `cap exact` | The readonly field `cap`, the number of slots its construction or its last growth gave it; exact. |
| Measures | `head bounded` | The readonly field `head`, its window origin [WIN-1]; bounded: the operations at its front publish it two-sidedly, and no operation sets it exactly again [OP-17]. |
| Measures | `bytes bounded` | The readonly field `bytes`, the heap bytes its storage holds, unused capacity included, which its release gives back; bounded: an operation that grows that storage may publish only a two-sided range of it [SHARE-1]. |
| Measures | `run len` | The length of the run, the number of its elements; exact, and declared by no field. |
| Measures | `page count` | `pages.len`, the number of its pages that hold an element: `len` divided by the page length B of [OP-13], rounded up; declared by no field. |
| Release does work | `no` | Its release does no work [EXEC-6]. |
| Release does work | `parts` | Its release does work exactly when that of one of its proper owned parts' types does and a value of it can hold that part, a form of constant capacity zero holding no element; the walk of [STOR-3] releases its parts, and it has no action of its own. |
| Release does work | `parts, then cell` | Its release does work: after the walk of [STOR-3] has released its content, its action frees its cell unless the content is in static storage. |
| Release does work | `parts, then pages` | Its release does work: after the walk has released its elements, its action frees each allocated page. |
| Release does work | `parts, then storage` | Its release does work: after the walk has released the value each entry holds, its action gives back the storage the runtime holds for it. |
| Release does work | `storage` | Its release does work: its action gives back the storage the runtime holds for it. |
| Release does work | `handle` | Its release does work: its action ends the handle [EXEC-2], and the walk never enters the object the handle names. |
| Release does work | `by bound` | Its release does work unless its bound grants copy [FN-2]. |
| Release does work | `-` | The column does not apply, as for Copy. |
| Changes by itself | `yes` | A host function given the value observes a value that the host changes with no write by the program, so an atomic statement's guard reaches none [SHARE-2]. |
| Changes by itself | `no` | Nothing but a write by the program changes what a value of the type names. |
| Changes by itself | `by argument` | Its argument's, in each instance. |
| Changes by itself | `-` | The column does not apply, as for Copy. |
| Shared access (shared handle; one-word cell; host handle) | `none` | The cell is not filled: no value of the type is a handle through which another strand or the host changes what it names. |
| Shared access (shared handle; one-word cell; host handle) | `shared handle` | The value is a handle to a shared object, whose state the atomic statements on that object write [SHARE-2]. |
| Shared access (shared handle; one-word cell; host handle) | `one-word cell` | The value is a handle to a one-word cell, whose verdict its claims write, each a shared effect [SHARE-3]. |
| Shared access (shared handle; one-word cell; host handle) | `host handle` | The value is a handle to an object of the host, which the host functions given it read and write [HOST-2]. |
| Shared access (shared handle; one-word cell; host handle) | `by argument` | Its argument's, in each instance. |
| Shared access (shared handle; one-word cell; host handle) | `-` | The column does not apply, as for Copy. |
| Layout ceiling | `(N, N)` | Its size ceiling and its alignment ceiling, in bytes; its parts enter no sequence [OP-9]. |
| Layout ceiling | `fields in sequence` | The sequence rule [OP-9] over its fields' pairs in declaration order. |
| Layout ceiling | `tag then payloads` | (1, 1) when no variant has a payload field and there are at most two variants, (4, 4) when none has one and there are more, and otherwise the sequence rule over a (4, 4) tag followed by every variant's payload fields in variant and field declaration order. |
| Layout ceiling | `elements repeated` | Its element type's pair repeated once for each slot of its constant capacity. |
| Layout ceiling | `elements repeated, then a word` | The sequence rule over that repeated block followed by one (8, 8) word, its length. |
| Layout ceiling | `elements repeated, then two words` | The sequence rule over that repeated block followed by two (8, 8) words, its length and its window origin. |
| Layout ceiling | `by argument` | Its argument's, in each instance. |
| Layout ceiling | `-` | The column does not apply, as for Copy. |
| Reference origin | `none` | No range step forms a reference over a place of the type [REF-4]. |
| Reference origin | `range` | A range step over a place of the type forms a contiguous range reference `&[T]` [REF-4]. |
| Reference origin | `run` | A range step over a place of the type forms a run reference `&Run<T>`, which may cross page boundaries [REF-4]. |

| Type form | Parts | Copy | Drop | `==` | Placement | Storage | Subscript (slot map injective; contiguous) | Measures | Release does work | Changes by itself | Shared access (shared handle; one-word cell; host handle) | Layout ceiling | Reference origin |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `i8`, `u8` | none | yes | yes | yes | any | inline | none | none | no | no | none | (1, 1) | none |
| `i16`, `u16` | none | yes | yes | yes | any | inline | none | none | no | no | none | (2, 2) | none |
| `i32`, `u32` | none | yes | yes | yes | any | inline | none | none | no | no | none | (4, 4) | none |
| `i64`, `u64` | none | yes | yes | yes | any | inline | none | none | no | no | none | (8, 8) | none |
| `f32` | none | yes | yes | no | any | inline | none | none | no | no | none | (4, 4) | none |
| `f64` | none | yes | yes | no | any | inline | none | none | no | no | none | (8, 8) | none |
| `unit` | none | yes | yes | yes | any | inline | none | none | no | no | none | (1, 1) | none |
| a struct that is not opaque | fields owned | by parts | by parts | by parts | any | inline | none | none | parts | no | none | fields in sequence | none |
| an enum | payload fields owned | by parts | by parts | by parts | any | inline | none | none | parts | no | none | tag then payloads | none |
| an opaque struct with fields that no row names | fields owned | by parts | by parts | by parts | any but const item | inline | none | none | parts | no | none | fields in sequence | none |
| a fieldless opaque struct that no row names | none | by parts | by parts | by parts | any but const item | inline | none | none | no | no | none | (32, 16) | none |
| `Array<T, N>` | elements owned | by parts | by parts | by parts | any | inline | offset; injective; contiguous | len constant | parts | no | none | elements repeated | range |
| `Array<T>` | elements owned | by parts | by parts | no | cell content | in a cell; static at capacity 0 | offset; injective; contiguous | len exact | parts | no | none | (16, 8) | range |
| `Slots<T, N>` | elements owned | by parts | by parts | no | any but const item | inline | offset; injective; contiguous | len exact; cap constant | parts | no | none | elements repeated, then a word | range |
| `Slots<T>` | elements owned | by parts | by parts | no | cell content | in a cell; static at capacity 0 | offset; injective; contiguous | len exact; cap exact | parts | no | none | (24, 8) | range |
| `Ring<T, N>` | elements owned | by parts | by parts | no | any but const item | inline | offset; injective | len exact; cap constant; head bounded | parts | no | none | elements repeated, then two words | none |
| `Ring<T>` | elements owned | by parts | by parts | no | cell content | in a cell; static at capacity 0 | offset; injective | len exact; cap exact; head bounded | parts | no | none | (32, 8) | none |
| `Segments<T>` | elements owned | by parts | by parts | no | cell content | in a cell | segment offset; injective; contiguous | len exact | parts | no | none | (16, 8) | none |
| `Paged<T>` | elements owned | by parts | by parts | no | cell content | in a cell, with pages; static at capacity 0 | offset; injective; page | len exact; cap exact; page count | parts, then pages | no | none | (32, 8) | run |
| `Box<T>` | content owned | by parts | by parts | no | any but const item | cell | none | none | parts, then cell | no | none | (8, 8) | none |
| `Shared<T>` | state reached | by parts | as state | by parts | any but const item | runtime | none | none | handle | no | shared handle | (8, 8) | none |
| `SharedRead<T>` | state reached | by parts | by parts | by parts | any but const item | runtime | none | none | handle | no | shared handle | (8, 8) | none |
| `Frozen<T>` | value reached | by parts | by parts | by parts | any but const item | runtime | none | none | handle | no | none | (8, 8) | none |
| `ConcurrentHashMap<V>` | entries owned | by parts | by parts | by parts | any but const item | runtime | key | none | parts, then storage | no | none | (8, 8) | none |
| `KeySet` | none | by parts | by parts | by parts | any but const item | runtime | none | len bounded; bytes bounded | storage | no | none | (16, 8) | none |
| `Entries<V>` | entries reached | by parts | by parts | by parts | any but const item | runtime | entry offset | len exact | no | no | none | (24, 8) | none |
| `DecisionCell` | none | by parts | by parts | by parts | any but const item | runtime | none | none | handle | no | one-word cell | (8, 8) | none |
| the run a `&[T]` names | elements reached | - | - | - | none | - | offset; injective; contiguous | run len | - | - | - | - | range |
| the run a `&Run<T>` names | elements reached | - | - | - | none | - | offset; injective | run len | - | - | - | - | run |
| a type parameter | by argument | by bound | by bound | by bound | by argument | by argument | none | none | by bound | by argument | by argument | by argument | none |

Rejection: none.

[TYPE-9] A value takes only a place its type's Placement cell admits [TYPE-12], and a type argument takes, in each instance, every place its parameter takes in the instantiated declaration's signature and body [FN-2].
The places are a binding, a value parameter, a result, a field, a payload field, an element, an entry, the content of a cell, the state of a shared object, the value of a frozen object, an operand of an exchange [OP-11] and a const item [CONST-2], and a form's type parameter takes the place its Parts cell gives the part of that type [OWN-15]: a field, a payload field, an element, an entry, the content of a cell, the state of a shared object or the value of a frozen object.
A reference kind takes no place [TYPE-8], so a reference may name a referent of any type.
A move of a value whose type takes only the content of a cell is refused at the consumed place, since the moved value would take a place that is not a cell's content.
Rejection: [TYPE-9] at the complete `type`, at the complete `targ` for a written type argument, at the complete `call` for a type argument its operand supplies, or at the complete consumed `place` for a move, payload the type, the place it would take and the places its Placement cell admits, with a repair [DIAG-1].

[MSR-1] The measures of a type are those its Measures cell names [TYPE-12], each read by value at a place of the type [OP-15], and a measure of a place is a term of the relation language [REL-1].
A measure that a readonly field declares is that field; a measure that no field declares, a run's length or a page count, is read in the same form and is no place, so a borrow whose complete place selects one is refused and the measure is read by value.
Rejection: [MSR-1] at the complete `place` of the borrow, payload the measure, with a repair [DIAG-1].

[OP-9] An allocation's size is computed at run time, and a size the target cannot allocate is heap exhaustion; a stored type has fixed language layout ceilings, which its Layout ceiling cell gives [TYPE-12].
A construction and a growth whose rows compute a size [OP-13, OP-10] compute the byte size of their storage from their own count, or from the sum of their lengths and their number, with the checked arithmetic [STOR-6] fixes, and a size the selected target cannot allocate, a sum of lengths that wraps included, is a request the heap cannot serve, which is heap exhaustion [STOR-8].
No count or length carries a static obligation, and every value of its type is admitted.
All layout-ceiling arithmetic is over unbounded mathematical integers.
Let `round_up(x,a) = ceil(x/a) * a`.
For a sequence of `(size, alignment)` pairs, start at offset zero, round each current offset up to the next field's alignment, add that field's size, take aggregate alignment as the maximum of one and the field alignments, and round the final offset to that aggregate alignment.
A type's pair is the one its Layout ceiling cell gives, read at the type's arguments, and a cell that is a pair expands none of the type's parts.
`stride_ceiling(T)` is `max(1, size_ceiling(T))` after the aggregate rule.
Before emitting a stored type S, target qualification verifies that its actual size, alignment, and stride do not exceed the three language ceilings.
Qualification failure is a target failure and may not become a runtime guard.
The [STOR-6] rule separately governs allocator and address-index representability; heap exhaustion remains a trusted-base resource failure [SCOPE-3, STOR-8], never a language trap.
A constant capacity is fixed at monomorphization [FN-2], so a type of constant capacity performs no runtime size computation, and its concrete target representability is checked under [STOR-6].
The language defines no numeric frame limit, and target-layout and resource failure are not program execution.
Rejection: none.

[OP-16] A type is an equality type when its `==` cell [TYPE-12] is `yes`; when the cell is `by parts`, its declaration removes no capability [TYPE-2] and each of its proper owned parts [OWN-15] is an equality type; or when the cell is `by bound` and its bound is `Int` or `Eq` [FN-2]. A generic form's instance is judged with its arguments substituted, and every equality type is copy [OWN-1].
For two values a and b of one equality type, `a == b` is `True()` exactly when a and b are the same value [EXEC-1]: two integers that are equal as mathematical integers, or any two values of a type with one value, where the cell is `yes`; and, where the cell is `by parts`, two values that hold the same variant, where the type's parts are payload fields, and whose corresponding fields, payload fields or elements are pairwise equal. `a != b` is its exact Boolean complement. The relation is therefore reflexive, symmetric and transitive at every equality type.
Both operands have one exact type, the operand-derived type the operation table's agreement selects [OP-7], which for a nominal type is that nominal type and never another of equal representation, and for a type parameter is that one live parameter; a pair whose type is not an equality type has no row [OP-7], and the repair [DIAG-1] names the first field, payload field or element type, in declaration order, that is not one. A place operand is read without being consumed, as every equality type is copy.
Both operations are pure and total: after normal operand evaluation they read only the two values, evaluate no function, trap never and convert nothing. The order in which the parts of the two values are compared is not specified and is not observable.
Lowering compares the held variant and then the fields, payload fields or elements this rule names. It never reads padding or storage no variant of the held value owns [STOR-6]. A comparison of whole representations is a lowering of a type only where it gives this rule's answer on every value of that type.
The ordering operations compare integers only [OP-17].
Rejection: none.

### Constants

[CONST-2] A `const IDENT: type = cvalue;` item declares an immutable, program-lifetime, read-only static value, with the `cvalue` production of the fence below.

```wf-ebnf CONST-2
cvalue := literal | STRING | IDENT | "[" cvalue ("," cvalue)* "]"
        | (TYPEID | type_path) targs? ("::" TYPEID)? "(" (IDENT ":" cvalue ("," IDENT ":" cvalue)*)? ")"
```

Its type is admitted exactly when none of its owned parts [OWN-15], the type itself among them, has a Placement cell that excludes a const item [TYPE-12], and its value is immutable static storage, which no release frees [STOR-3].
The `cvalue` totally defines the value: a const of a type whose Parts cell is `none` takes a numeric or unit literal [FORM-5] or an IDENT naming a const of that exact type; a const of a type whose Measures cell is `len constant` takes `[cvalue, ..., cvalue]` with exactly `len` entries, each a cvalue of its element type, or, where its element type is the unsigned integer type of width 8 [TYPE-1], a STRING [FORM-5] whose value is the UTF-8 encoding of its scalar values in order, one entry per byte, and whose byte length must equal `len`; a const of a type whose Parts cell is `fields owned` takes the construction form `TYPEID(field: cvalue, ...)` naming its exact type and writing every declared field in declared order [GRAM-8], each field value a cvalue of the declared field type; and a const of a type whose Parts cell is `payload fields owned` takes the variant construction [TYPE-6] naming its exact enum instance and one of its variants, writing every payload field of that variant in declared order, each field value a cvalue of the declared field type.
The const-dependency graph is acyclic: consts are visible throughout their module [MOD-3], and a const whose value depends on itself through any chain of consts is refused at the first const in item order on that cycle. Evaluation follows the dependencies and is substitution and layout only.
A const item is never moved or set, and no declared row may write a path rooted at one [EFF-1, EFF-5].
A type whose declaration carries `nodrop`, or whose owned parts are linear, is admitted on the same terms: a const is never moved or released, and a linear type is never copy [OWN-1], so no reading of the const yields an owned value of that type and no scope holds one to consume [PROV-6].
A const is read via a subscript, a measure [OP-15], a field suffix, or a `&` reference [REF-1], so a const table may be passed to a consumer, and, when its type is copy [OWN-1], as a whole value, which reads a copy of it as a bare place of a copy type reads one.
A const whose type has fields is additionally read via its field suffixes exactly as subscript reads: a copy-scalar selection copies out, and a composite selection keeps the whole-composite read rules.
A const is laid out as one read-only static value in its type's ordinary representation.
This rule adds no use of a const: an arm label [GRAM-12] and a relation [REL-1] each state which consts they admit.
Rejection: [CONST-2] at the const item for a type that is not admitted, at the `cvalue` that does not define a value of the type, a STRING of another byte length among them, at the first const in item order on a dependency cycle, or at the target or argument that writes a const item, payload the condition that fails, with a repair [DIAG-1] that states a STRING's byte length.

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

[OP-17] Every operation is one row of the operation table, a function of values: at operand values its Domain admits it gives its Result value, and once its domain is proved in the state before the step it publishes its Result facts about that value.

| Operation | Operand types | Result type | Domain (proved in the state before the step) | Result value | Result facts (published once the domain is proved) | Domain predicate | Accumulation identity |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `+` | (T, T), T integer | T | m <= a + b <= M | a + b | r == a + b | `+defined` | |
| `-` | (T, T), T integer | T | m <= a - b <= M | a - b | r == a - b | `-defined` | |
| `*` | (T, T), T integer | T | m <= a * b <= M: a relation when an operand is constant, and otherwise derived when the four products of a's and b's interval endpoints [OP-18] lie in [m, M] | a * b | the corner hull of a * b; when an operand is the constant c and x is the other: r == c * x | `*defined` | |
| `/` | (T, T), T integer | T | b != 0, and when T is signed, a != m or b != -1 | the quotient of a by b, truncated toward zero | the corner hull of the truncating quotient, b split; when a >= 0 and b >= 0: r <= a. When T is unsigned: the values of `*` at (r, b) and at (b, r) are at most a; for each integer j >= 0, when a - (j + 1) * b <= -1: r <= j; and when b is the constant k: k * r <= a and a <= k * r + k - 1 | `/defined` | |
| `%` | (T, T), T integer | T | as `/` | a - b * q, q the value of `/` at (a, b): zero or of a's sign | [min(0, max(a0, 1 - D)), max(0, min(a1, D - 1))] with D = max(abs(b0), abs(b1)); when a >= 0 and b >= 0: 0 <= r, r <= a and r <= b - 1. When T is unsigned and b is the constant k: r == a - k * q, where q is the value of `/` at (a, b) and has that row's result facts | `%defined` | |
| `ineg` | (T), T signed integer | T | a != m | -a | r == -a | `ineg.defined` | |
| `iabs` | (T), T signed integer | T | a != m | abs(a) | the corner hull of abs(a), a split; a <= r | `iabs.defined` | |
| `ishl` | (T, u32), T integer | T | b <= K - 1 | wrap_T(a * 2^b), the fixed-width shift, which may discard high bits | when a0 >= 0 and the corner hull of a * 2^s lies in [m, M]: that hull | `ishl.defined` | |
| `ishr` | (T, u32), T integer | T | b <= K - 1 | floor(a / 2^b): an arithmetic shift for a signed T and a logical one for an unsigned T | the corner hull of floor(a / 2^s); when a >= 0: r <= a. When T is unsigned: r is the value of `/` at (a, P) and has that row's result facts, where P is the value of `ishl` at (1_T, b) and has that row's result facts, so that 1 <= P <= 2^(K - 1) | `ishr.defined` | |
| `+wrap` | (T, T), T integer | T | always | wrap_T(a + b) | when the corner hull of a + b lies in [m, M]: that hull, b0 <= r - a <= b1 and a0 <= r - b <= a1 | none | 0 |
| `-wrap` | (T, T), T integer | T | always | wrap_T(a - b) | when the corner hull of a - b lies in [m, M]: that hull and -b1 <= r - a <= -b0 | none | |
| `*wrap` | (T, T), T integer | T | always | wrap_T(a * b) | when the corner hull of a * b lies in [m, M]: that hull | none | 1 |
| `ineg.wrap` | (T), T signed integer | T | always | wrap_T(-a) | when a0 >= m + 1: the corner hull of -a | none | |
| `iabs.wrap` | (T), T signed integer | T | always | wrap_T(abs(a)), so m gives m | when a0 >= m + 1: the corner hull of abs(a), a split; a <= r | none | |
| `ishl.wrap` | (T, u32), T integer | T | always | wrap_T(a * 2^(b mod K)) | when a0 >= 0 and the corner hull of a * 2^s lies in [m, M]: that hull | none | |
| `ishr.wrap` | (T, u32), T integer | T | always | floor(a / 2^(b mod K)) | the corner hull of floor(a / 2^s); when a >= 0: r <= a | none | |
| `+defined` `-defined` `*defined` `/defined` `%defined` | (T, T), T integer | Bool | always | True() exactly when the Domain of the row it names, `+`, `-`, `*`, `/` or `%`, holds at (a, b) | none | none | |
| `ineg.defined` `iabs.defined` | (T), T signed integer | Bool | always | True() exactly when the Domain of `ineg` or `iabs` holds at a | none | none | |
| `ishl.defined` `ishr.defined` | (T, u32), T integer | Bool | always | True() exactly when b <= K - 1 | none | none | |
| `+checked` `-checked` `*checked` | (T, T), T integer | Result<T, Overflow> | always | Ok(value: z) when the Domain of the exact row, `+`, `-` or `*`, holds at (a, b), z being that row's value there; otherwise Err(error: Overflow()) | on the edge that selects Ok [STATE-2]: the exact row's positive domain atom at (a, b), and z, the exact row's value at (a, b), with that row's result facts | none | |
| `/checked` `%checked` | (T, T), T integer | Result<T, DivError> | always | Err(error: DivideByZero()) when b == 0; Err(error: DivOverflow()) when T is signed, a == m and b == -1; otherwise Ok(value: z), z being the value of `/` or `%` at (a, b) | as `+checked` | none | |
| `ineg.checked` `iabs.checked` | (T), T signed integer | Result<T, Overflow> | always | Ok(value: z) when a != m, z being the value of `ineg` or `iabs` at a; otherwise Err(error: Overflow()) | as `+checked`, at a | none | |
| `+sat` | (T, T), T integer | T | always | a + b clamped to [m, M] | the corner hull of a + b, each end clamped to [m, M]; when a >= 0 and b >= 0: a <= r and b <= r | none | 0 when T is unsigned; none when T is signed |
| `-sat` | (T, T), T integer | T | always | a - b clamped to [m, M] | the corner hull of a - b, each end clamped to [m, M]; when a >= 0 and b >= 0: r <= a | none | |
| `*sat` | (T, T), T integer | T | always | a * b clamped to [m, M] | the corner hull of a * b, each end clamped to [m, M]; when a >= 0 and b >= 1: a <= r; when b >= 0 and a >= 1: b <= r | none | |
| `imin` | (T, T), T integer | T | always | the lesser of a and b | [min(a0, b0), min(a1, b1)]; r <= a and r <= b | none | T's greatest value |
| `imax` | (T, T), T integer | T | always | the greater of a and b | [max(a0, b0), max(a1, b1)]; a <= r and b <= r | none | T's least value |
| `imulhi` | (T, T), T integer | T | always | floor(a * b / 2^K), the high half of the double-width product | the corner hull of floor(a * b / 2^K); when a >= 0 and b >= 0: r <= a and r <= b | none | |
| `iand` | (T, T), T integer | T | always | the bitwise and of a's and b's K-bit two's complements | when a0 >= 0 or b0 >= 0: 0 <= r, and r <= x1 for each operand interval [x0, x1] with x0 >= 0; when a >= 0: 0 <= r and r <= a; when b >= 0: 0 <= r and r <= b | none | the value whose K bits are all one |
| `ior` | (T, T), T integer | T | always | the bitwise or of a's and b's K-bit two's complements | when a0 >= 0 and b0 >= 0: [max(a0, b0), min(a1 + b1, 2^bitlen(max(a1, b1)) - 1)]; when a >= 0 and b >= 0: a <= r and b <= r | none | 0 |
| `ixor` | (T, T), T integer | T | always | the bitwise exclusive or of a's and b's K-bit two's complements | when a0 >= 0 and b0 >= 0: [0, min(a1 + b1, 2^bitlen(max(a1, b1)) - 1)] | none | 0 |
| `inot` | (T), T integer | T | always | M + m - a, the bitwise complement of a's K bits | r == M + m - a | none | |
| `irotl` `irotr` | (T, u32), T integer | T | always | a's K bits rotated left or right by b mod K | none | none | |
| `ipopcount` | (T), T integer | u32 | always | the number of one bits among a's K bits | when a0 >= 0: [1 when a0 >= 1 and 0 otherwise, bitlen(a1)]; when a0 <= -1: [0, K] | none | |
| `iclz` | (T), T integer | u32 | always | the number of zero bits above the highest one bit among a's K bits, and K when a is zero | when a0 >= 0: [K - bitlen(a1), K - bitlen(a0)]; when a0 <= -1: [0, K] | none | |
| `ictz` | (T), T integer | u32 | always | the number of zero bits below the lowest one bit among a's K bits, and K when a is zero | when a0 >= 1: [0, bitlen(a1) - 1]; when a0 <= 0: [0, K] | none | |
| `ibswap` | (T), T integer of width 16 or more | T | always | a's K bits with their bytes in reverse order | none | none | |
| `==` `!=` | (T, T), T an equality type [OP-16] | Bool | always | True() exactly when a and b are the same value [OP-16], and for `!=` exactly when they are not | none | none | |
| `<` `<=` `>` `>=` | (T, T), T integer | Bool | always | True() exactly when a < b, a <= b, a > b or a >= b as mathematical integers | none | none | |
| `reinterpret` | (Src), written <Src, Dst>: `i8` and `u8`, `i16` and `u16`, `i32` and `u32`, or `i64` and `u64`, either way | Dst | always | the value of Dst with a's K bits, wrap_Dst(a) | when [a0, a1] lies in Dst's range: [a0, a1]; when a1 <= -1 and Dst is unsigned: [a0 + 2^K, a1 + 2^K]; when Dst is signed and a0 >= 2^(K - 1): [a0 - 2^K, a1 - 2^K]; when min(Dst) <= a <= max(Dst): r == a; when a <= -1 and Dst is unsigned: r == a + 2^K; when Dst is signed and a >= 2^(K - 1): r == a - 2^K | none | |
| `reinterpret` | (Src), written <Src, Dst>: `i32` or `u32` and `f32`, or `i64` or `u64` and `f64`, either way | Dst | always | the value of Dst with a's bits, every NaN payload and sign bit kept | none | none | |
| `fadd.strict` `fsub.strict` `fmul.strict` `fdiv.strict` | (F, F), F float | F | always | the IEEE 754 sum, difference, product or quotient, rounded once | none | none | |
| `fsqrt.strict` | (F), F float | F | always | the IEEE 754 square root, rounded once | none | none | |
| `ffma.strict` | (F, F, F), F float | F | always | a * b + c, rounded once | none | none | |
| `fneg` | (F), F float | F | always | a with its sign bit flipped | none | none | |
| `fabs` | (F), F float | F | always | a with its sign bit cleared | none | none | |
| `fcopysign` | (F, F), F float | F | always | a's magnitude with b's sign bit | none | none | |
| `fmin` `fmax` | (F, F), F float | F | always | the IEEE 754-2019 minimum or maximum: NaN when either operand is NaN, and -0 below +0 | none | none | |
| `ffloor` `fceil` `ftrunc` `froundeven` | (F), F float | F | always | a rounded to an integral value of F toward -infinity, toward +infinity, toward zero, or to nearest with ties to even | none | none | |
| `frem` | (F, F), F float | F | always | a - b * t, exactly, t being a / b truncated toward zero: the remainder with a's sign, not the IEEE 754 remainder | none | none | |
| `feq` `flt` `fle` `fgt` `fge` | (F, F), F float | Bool | always | ordered: False() when either operand is NaN, and otherwise True() exactly when a = b, a < b, a <= b, a > b or a >= b | none | none | |
| `fne` | (F, F), F float | Bool | always | unordered: the negation of `feq` at (a, b), so True() when either operand is NaN | none | none | |
| `finf` `fnan` | (), written <F>, F float | F | always | positive infinity; the canonical quiet NaN, other NaN payloads being reached through `reinterpret` | none | none | |
| `band` `bor` `bxor` | (Bool, Bool) | Bool | always | the conjunction, disjunction or exclusive disjunction of a and b | none | none | `true` for `band`; `false` for `bor` and `bxor` |
| `bnot` | (Bool) | Bool | always | the negation of a | none | none | |
| `cvt` | (Src), written <Src, Dst>: one numeric type twice | Dst | always | a's complete representation, a float's NaN payload, sign and zero sign included | when Dst is an integer type: r == a | `cvt.defined` | |
| `cvt` | (Src), written <Src, Dst>: two distinct integer types | Dst | min(Dst) <= a <= max(Dst) | a's integer in Dst | r == a | `cvt.defined` | |
| `cvt` | (Src), written <Src, Dst>: an integer type and a float type | Dst | a is exactly representable in Dst; derived when -2^p <= a <= 2^p, p being 24 for `f32` and 53 for `f64` | a's value, integer zero giving positive zero | none | `cvt.defined` | |
| `cvt` | (Src), written <Src, Dst>: a float type and an integer type | Dst | a is finite and integral, and min(Dst) <= a <= max(Dst) | a's integer, either zero giving zero | none | `cvt.defined` | |
| `cvt` | (Src), written <Src, Dst>: `f32` and `f64` | `f64` | always | a's value with its zero sign; an infinity with its sign; the canonical quiet NaN for a NaN | none | `cvt.defined` | |
| `cvt` | (Src), written <Src, Dst>: `f64` and `f32` | `f32` | a is an infinity or a NaN, or its value is exactly representable in `f32` | a's value with its zero sign; an infinity with its sign; the canonical quiet NaN for a NaN | none | `cvt.defined` | |
| `cvt.checked` | (Src), written <Src, Dst>: every pair of numeric types | Result<Dst, NarrowError> | always | Ok(value: z) when `cvt`'s Domain holds at a, z being `cvt`'s value there; otherwise Err(error: NarrowError()) | when Src and Dst are integer types, on the edge that selects Ok [STATE-2]: z == a | none | |
| `cvt.defined` | (Src), written <Src, Dst>: every pair of numeric types | Bool | always | True() exactly when `cvt`'s Domain holds at a | none | none | |
| `cvt.wrap` | (Src), written <Src, Dst>: every pair of integer types, the identities included | Dst | always | wrap_Dst(a) | none | none | |
| `cvt.nearest` | (Src), written <Src, Dst>: a numeric type and a float type, the float identities included | Dst | always | `cvt`'s value at a where `cvt`'s Domain holds, and otherwise the rounding of a to Dst | none | none | |
| `place_back`, called through its record [PRE-1] | (W, T), W left: the window w and the value v; W is `Slots<T, n>`, `Slots<T>`, `Ring<T, n>`, `Ring<T>` or `Paged<T>` | unit | len(w) < cap(w) | w' holds w's elements and then v, which fills the append slot | len(w') == len(w) + 1; cap(w') == cap(w); a ring's head(w') == head(w) | none | |
| `take_back`, called through its record | (W), W left: the window w; W as for `place_back` | T | len(w) >= 1 | w[len(w) - 1], the element of the last filled slot, handed over; w' holds w[0..len(w) - 1) | len(w') + 1 == len(w); cap(w') == cap(w); a ring's head(w') == head(w) | none | |
| `insert_at`, called through its record | (W, u64, T), W left: the window w, the index i and the value v; W is `Slots<T, n>`, `Slots<T>`, `Ring<T, n>` or `Ring<T>` | unit | i <= len(w) and len(w) < cap(w) | w' holds w[0..i), then v, then w[i..len(w)), the elements from index i on moving up one slot by one copy | len(w') == len(w) + 1; cap(w') == cap(w); a ring's head(w') == head(w) | none | |
| `remove_at`, called through its record | (W, u64), W left: the window w and the index i; W as for `insert_at` | T | i < len(w) | w[i] handed over; w' holds w[0..i) and then w[i + 1..len(w)), the elements above index i moving down one slot by one copy | len(w') + 1 == len(w); cap(w') == cap(w); a ring's head(w') == head(w) | none | |
| `append`, called through its record | (W, X), W and X left: the destination dst and the source src, of one element type; W and X each as for `insert_at` | unit | len(src) <= cap(dst) - len(dst) | dst' holds dst's elements and then src's, moved by one copy; src' holds none | len(dst') == len(dst) + len(src); len(src') == 0; each cap and each ring head unchanged | none | |
| `split_off`, called through its record | (W, u64, X), W and X left: the source src, the index i and the destination dst; as for `append` | unit | i <= len(src) and len(src) - i <= cap(dst) - len(dst) | src' holds src[0..i); dst' holds dst's elements and then src[i..len(src)), moved by one copy | len(src') == i; len(dst') == len(dst) + len(src) - i; each cap and each ring head unchanged | none | |
| `grow`, called through its record | (`Box<Slots<T>>`, u64), the box left: the cell's content w and the capacity c | unit | c >= cap(w) | w' holds w's elements in storage of capacity c, to which the cell's element storage is relocated once, possibly in place | cap(w') == c; len(w') == len(w) | none | |
| `grow_paged`, called through its record | (`Box<Paged<T>>`, u64), the box left: the cell's content w and the capacity c | unit | c >= cap(w) | w' holds w's elements in the pages of capacity c [OP-13], placed as [OP-10] states | cap(w') == c; len(w') == len(w) | none | |
| `place_front`, called through its record | (W, T), W left: the window w and the value v; W is `Ring<T, n>` or `Ring<T>` | unit | len(w) < cap(w) | w' holds v and then w's elements, head(w') being (head(w) + cap(w) - 1) mod cap(w), so that no element moves | len(w') == len(w) + 1; cap(w') == cap(w); 0 <= head(w') <= cap(w') | none | |
| `take_front`, called through its record | (W), W left: the window w; W as for `place_front` | T | len(w) >= 1 | w[0] handed over; w' holds w[1..len(w)), head(w') being (head(w) + 1) mod cap(w), so that no element moves | len(w') + 1 == len(w); cap(w') == cap(w); 0 <= head(w') <= cap(w') | none | |
| `clear`, called through its record | (W), W left: the window w; W as for `place_back`, the record's drop bound on its element type being judged by [PROV-6] | unit | always | each element of w consumed in ascending index order, each taking its release [PROV-6]; w' holds none and keeps w's storage, capacity, ring head and pages, allocating nothing [STOR-8] | len(w') == 0; cap(w') == cap(w); a ring's head(w') == head(w) | none | |
| `free_empty`, called through its record | (W), W consumed: the window w; W is `Slots<T, n>`, `Slots<T>`, `Ring<T, n>`, `Ring<T>`, `Box<Slots<T>>`, `Box<Ring<T>>` or `Box<Paged<T>>`, w being a box's content | unit | len(w) == 0 | the window consumed and its storage released [STOR-3], a box's cell with it | none | none | |

In the table, a, b and c are the operand values in order and r is the result.
An integer T is an integer type [TYPE-1], or a type parameter whose bound admits only integer types [FN-2], of width K and range [m, M]: [-2^(K - 1), 2^(K - 1) - 1] when signed and [0, 2^K - 1] when unsigned.
A float F is a float type [TYPE-1] or a type parameter whose bound admits only float types, and a conversion's written endpoints Src and Dst are numeric types or type parameters so bounded [TYPE-5].
The endpoints of a's and b's intervals [OP-18], read in the state before the step, are a0, a1 and b0, b1; for a shift, s is [b0, b1] when b1 <= K - 1 and [0, K - 1] otherwise; bitlen(x) is the number of binary digits of x >= 0, with bitlen(0) = 0; and wrap_T(z) is the value of T congruent to z modulo 2^K.
An operand is constant when the state holds it as one value [STATE-1]: an integer whose interval is one value, or a float the state maps to one float value, which denotes its exact value.
In a window row, a window marked left is read before the step and holds the row's content after it, and a window marked consumed is consumed by the step; w, dst and src are the windows' contents before the step and w', dst' and src' after it; len, cap and head are their measures [TYPE-12]; w[i] is the element at logical index i, and w[i..j) the elements from index i up to j - 1 in order.

Integer rows compute over mathematical integers, never by a host language's overflow or undefined behavior, and float rows compute in IEEE 754's binary32 and binary64 formats in the default environment, rounding to nearest with ties to even, which no program changes.
Every row's Result value is defined at every operand value its Domain admits, and a row whose Domain is always is total.
A row is pure: it reads its operand values and gives its result, and a window row's reading of the window and writing of its content are the accesses of the construct that applies it [GRAM-13].
A row executes with no test of its domain: no runtime test, trap or fallback is added, and a proved domain may be stated to lowering as a fact [DIAG-2].
Evaluating a domain query or a checked row applies no row outside its Domain.
The table is the complete inventory of operations.
A row applied to operand values gives one value [EXEC-1], whether or not the program applies it there: a result fact may name the value of a row at given operands, and every application of that row to equal operands gives that value.

The Domain cell states the condition under which the row is defined, and the Domain predicate cell names the domain query whose value is that condition.
An occurrence of a row with a domain predicate owes its positive domain atom [REL-1]: that predicate, the row's selected type arguments in order and its operand values in order.
An occurrence of a row with no domain predicate owes the Domain cell's relation over its operands, which a Domain of always makes no obligation.
The obligation is derived in the state before the step by the one derivation [DER-1], never from the row's own result facts.
A positive domain atom is derived from a positive fact with the same components [REL-1], or by deriving the row's Domain cell over the operand values, a cell that is no relation being derived by the relation or the products it names.
When every operand is constant, a domain atom has its predicate's value at those values, of either sign.
A conversion whose written endpoints include a type parameter is judged at every pair of types the parameters' bounds admit, each occurrence of one parameter receiving the same type and distinct parameters varying independently: its Domain is always when it is always at every pair, and a domain atom over a constant operand is derived when it holds at every pair, refuted when it fails at every pair, and otherwise unproved.
This judgment inspects at most the 100 ordered pairs of numeric types and invents no numeric capability for an unbounded parameter.

A result fact is a relation [REL-1] about r and the operand values, in one of four forms.
A fact written plainly holds of every application.
A fact after "when C:", C being over interval endpoints, is published only when C holds at the step.
A fact after "when G:", G being over operand values, is the clause that the fact holds where G holds: it is published at the step, and the derivation judges G wherever the clause is read [DER-1].
A fact "for each integer j >= 0" is a family, which the derivation instantiates at each j that a literal of the problem compares the fact's value with [DER-1].
A fact holds from its step on [STATE-1], and at a point whose state is contradictory a row publishes nothing, every relation being derivable there already.
The corner hull of an expression is the least and greatest of its values at every combination of interval endpoints, published as lo <= r and r <= hi, each limited to the range of the Result type, as an interval [lo, hi] in a cell is; where a cell says that x is split, x's interval is first divided into its negative part and its nonnegative part, a divisor's nonnegative part starting at one, and the hull is taken over the nonempty parts.
Each corner hull is exact for its expression, which is monotone in each operand while the others are fixed, and each bit row's bounds hold for nonnegative operands, whose two's-complement bits are their binary digits.
When every operand's interval is one value, the hull of an integer result is the row's value at those values.
Every hull, interval and condition is computed over mathematical integers with i128 arithmetic, and a fact any of whose computations does not fit i128 is not published.

The rounding of a finite value v to a float format selects among candidates: the format's finite values together with -2^(E + 1) and 2^(E + 1), E being the format's largest exponent, 127 for binary32 and 1023 for binary64.
A candidate is even when the least significant bit of its encoding is zero, and -2^(E + 1) and 2^(E + 1) are even.
The rounding is the candidate nearest v and, of two equally near, the even one (IEEE 754 roundTiesToEven, with gradual underflow); a selected -2^(E + 1) or 2^(E + 1) gives the infinity with v's sign, and a selected zero the zero with v's sign.
Where a conversion into a float format falls outside its Domain, its operand is finite: an integer, or a finite value of the wider format.
Rejection: [OP-17] at the occurrence's node, payload its obligation, the positive domain atom or the Domain relation, and its disposition, refuted or unproved [DER-1], with a repair [DIAG-1].

### The interval of a value

[OP-18] The interval of an integer value v at a program point is [lo, hi], where lo is the greatest integer c for which the facts of the state at the point together with v <= c - 1 are contradictory by the theory step of the one derivation [DER-1] with no branch split, and hi is the least integer c for which they are contradictory together with v >= c + 1.
The range of v's type is among those facts [STATE-1], so lo and hi lie in it.
At a point whose facts are contradictory with no split no interval is read, since no row publishes a fact there [OP-17].
Only the hulls, the interval conditions and the corner-product domains of the operation table read an interval [OP-17].
Rejection: none.

### Names and resolution

[OP-7] Each occurrence of an operation's spelling resolves to the one operation family its spelling names, and to the one row of that family whose Operand types cell its operands and written type arguments meet.
A spelling the operation table marks as called through its record names that record [PRE-1], and each distinct spelling of the Operation column that the table does not so mark declares one operation family; no spelling outside the table names an operation, and no spelling names two.
An operator token resolves to its family by the operator table [GRAM-5]: it consults no name domain and is never a declaration, a callee name or an operation name.
A dotted operation name resolves to its family, and so does a callee name that is a dotless spelling of a family; a callee name that spells no family admits an in-scope function-kind parameter [FN-5], a top-level function or a prelude function [PRE-1], and operand types never select between an operation family and a function.
Operands to which the family's rows give one type T agree when they have one identical exact type, or one live type parameter whose bound admits only integer types [FN-2], as [TYPE-5] judges after the exclusivity of [TYPE-7]; agreement never widens, converts or consults an expected result.
The agreeing operand types, and for a row with written type arguments those arguments [TYPE-5], select the row, and the row's Result type is exact, the containing construct owning any later mode or result mismatch.
A row selected by its operands' signedness, as the right shift is arithmetic or logical, or by their nominal type, as value equality is, is one row per type and not an overloading.
A place operand that a row reads without consuming, such as a subscript's base, is a non-consuming read: it neither moves nor partially consumes an affine root [OWN-1].
An arithmetic, logic, bit or comparison family carries a domain prefix, i for integer, f for float and b for Boolean logic, whether or not a twin exists in another domain, and the conversions and the reinterpretation carry none; the integer arithmetic and ordering symbols and the two value-equality symbols are the prefix-free class, each arithmetic and ordering symbol naming an integer-only row and the equality symbols the one value equality [OP-16].
A bare infix or dotless spelling is exact; the mode word defined names the total domain query of the same row, which is no result mode and applies no partial row; the mode words wrap, checked, sat and nearest name total value-result policies, and strict names float rounding [OP-3].
The reserved names are the dotless spellings of the table's families that are identifiers, together with the mode words wrap, defined, checked, sat, strict and nearest.
No name a declaration introduces is reserved: a function's, a constant's, a parameter's, a result binding's, a local binding's of any kind, a loop binding's, an atomic statement's binding's, a contract definition's, a destructuring field binder's, a field's or a variant field's, a dependent field declaration taking part though its duplicates are judged later.
Type-generic names, const-generic names, labels, interface-member signature names and the names of header and local invariants are outside the reservation, and a dotted name cannot be declared under the grammar.
A reserved name in a covered role is rejected by [FORM-3], judged before freshness ownership; the reservation keeps the resolution of operations and functions context-free [META-2] and keeps a field-access place from being read as a dotted operation name.
Rejection: [OP-7] at the occurrence's call or infix node, payload the spelling and the failed resolution: no family, a wrong argument count or kind, a written argument the row does not take, or agreeing operands with no row whose Operand types cell their types or the written type pair meet.

[OP-3] A float row whose result is rounded carries the mode word strict, a float row whose result is exact or selects one of its operands carries no mode word, and a conversion that rounds into a float format carries the mode word nearest, which names its rounding.
A strict row computes its IEEE 754 operation with no reassociation and no contraction [OP-17].
Rejection: none.

### Places, conditions and measures

[OP-4] A subscript selects one element place of a base whose type's Subscript cell [TYPE-12] admits it, its offset has that cell's offset type, and the place it selects has the cell's element type.
The element type is derived from the base place's already-fixed type [TYPE-5] by the declared-type selection that types a field suffix, written where the binding carries an annotation and derived at a body binding, never from an expected type or cross-statement inference.
A base whose cell reaches it through the content operator is subscripted through it [TYPE-7], and a constant array item is subscripted on the same terms [CONST-2].
A run selector, whose cell selects a run of elements [REF-4], is admitted exactly as the complete place of its borrow, as the base of its length measure [TYPE-12], or as the base of a further element subscript, whose element place is an ordinary element place.
A run selector denotes exactly the place its borrow resolves to [REF-1], with the same effect attribution [EFF-2], overlap judgment [OWN-7] and parallel permission [PAR-1, PAR-2], and the bounds and offset judgments below apply to it as to an element subscript.
A base whose cell holds an entry under every key [SHARE-1] takes as its offset the byte-run reference or the key-set place its cell names, a key-set place admitted only as the complete place of a borrow [SHARE-2]; such a subscript owes no obligation and reads or writes with no runtime check in every build mode.
A subscript whose base's cell bounds it by the base's length owes the bounds obligation that its offset is less than that length [TYPE-12]: the offset is a logical offset whose storage slot WIN-1 fixes, so the obligation is against the length, the runtime length for a runtime-capacity or paged base, and never against the capacity.
The slot map's injectivity [TYPE-12] carries that logical conclusion to storage, its premise that the length is at most the capacity standing in every state, so no subscript owes a separate obligation for it, and a chain owes one obligation per subscript.
The obligation is derived by the one derivation [DER-1], and this rule grants no route of its own; a derived subscript reads or writes with no runtime bounds check in every build mode, and the checked program records the derivation [DIAG-2].
A subscript in an assignment target forms the selected place without reading its value: its base and offset are evaluated during target evaluation, and its obligation is the same in target position [SET-1].
A derived bound neither narrows nor authorizes narrowing the offset or its scaled byte offset, and address formation also obeys [STOR-6].
Rejection: [OP-4] at the subscript's selector, or at its offset for a condition on the offset, payload the condition that fails: a base whose cell admits no subscript, a run selector in another use, an offset outside its cell's offset type or exact value mode, or the bounds obligation with its disposition [DER-1], with a repair [DIAG-1].

[OP-5] Every branch condition has exact own value mode and the Result type of the operation table's comparison rows [OP-17], and a branch condition that the derivation already decides is redundant.
No integer, other enum or implicit truthiness conversion is admitted [TYPE-4], and the implicit-read case is exclusive: a use of a reference binding where its referent's value is required is rejected by [TYPE-7], and this rule forms no candidate.
A branch condition is executed control flow [GRAM-6], and the type judgment alone creates no runtime check or effect.
The redundancy judgment applies to the condition of every branch statement and branch value, each further conditional link included [GRAM-6, GRAM-7].
Its query point is after the condition's own evaluation, obligations, effects and facts and before the facts its edges publish [STATE-2].
A nongeneric body is judged at its own instance, and a generic body once at the symbolic instance of its own parameters under their written bounds [FN-2], which a concrete instance does not judge again.
In a contradictory state the condition is admitted, structural reachability being judged by [FN-1], and a condition whose edges publish no relation [STATE-2] is admitted.
Otherwise the condition is decided true when the derivation [DER-1] derives at the query point the relation its true edge publishes, and false when it derives the relation its false edge publishes; the derivation uses no certificate and the judgment publishes nothing, true is tried first, and a condition that neither decides is admitted.
Deleting a decided test and its dead branch therefore removes no fact a later obligation could use.
Rejection: [OP-5] at the condition's expression, payload its value mode and type, or the residual RedundantCondition with the condition, its decided truth and the deciding facts, and a repair [DIAG-1] that removes the test and its dead branch and keeps the selected branch's execution and delivery [GIVE-1].

[OP-15] A measure read is a field read: reading a measure [TYPE-12] performs no operation, allocates nothing and reads only the storage that holds the measure, and it has exact own value mode and the measure's type.
The measures with field declarations are read as ordinary field selections of read-only fields [GRAM-5, PRE-1], and the others, the range and run-selection lengths and the page count [TYPE-12], are read the same way; none is a call.
Its effect is the ordinary attribution [EFF-2]: a read through a reference parameter exhibits a read of the measure's path below that parameter [EFF-1], a read rooted in a local exhibits nothing, and a page-count read exhibits a read of the length word.
No assignment target and no argument at a reference parameter whose row writes it is a measure [TYPE-2], and a measure changes only through the rows that write the storage holding it [OP-17].
One quantity has one spelling, and there is no reader operation beside the place form [FORM-1].
Rejection: none.

### Storage operations

[OP-10] A window row whose Operand types cell leaves its windows [OP-17] admits an argument at its window parameter exactly when the argument's shape is among the shapes that cell names, and it moves only what its Result value cell moves.
A bound a row's record places on the element type, as clearing's drop bound, is judged against the window's element type at every call by [PROV-6], whatever the window's length.
The window parameter is compiler-owned: its operand supplies it, no call writes it and no source declaration can write such a parameter, so a window row, an exchange [OP-11] and an empty free [OP-14] write no type arguments at a call, while a construction writes its own [OP-13].
A row that places or takes at an end fills or empties one slot and moves the boundary by one, and a row that moves a run between two windows copies the run once and moves both boundaries.
A row that inserts or removes at an index moves the filled slots after it by one copy, which writes the filled slots' contents, so a surviving slot reference names its slot, whose occupant may have changed, as a stale index that is still in bounds names the slot's current occupant: a logic error and not a memory error, which a program that must detect it records as data.
A row at the front shifts every logical index without moving an element, so every reference into the window becomes invalid [REF-2]; a ring position is a logical index, and the wrap is the storage's [WIN-1].
Growth relocates a window's element storage once, possibly in place, and computes its new size as [OP-9] states.
Growing paged storage gives its pages the allocated lengths [OP-13] at the new capacity, and positive growth from the shared empty header [TYPE-12] allocates its first cell and pages.
Growth that exceeds page 0's allocated length while that length is below the page length B [OP-13] replaces page 0 with a larger block and copies its initialized elements; all such replacements together copy at most B - 1 elements over the owner's growth, and each is a relocation that keeps the elements' values.
Growth whose new capacity fits page 0's allocated length keeps every existing page and element address, and growth with page 0 already allocated for B elements keeps every existing page and element address and allocates only further pages, with any replacement of the cell that holds the directory; its allocation sizes follow [OP-9] and [STOR-6].
Both growth rows keep their whole-cell effect rows [PRE-1], their reference validity governed by REF-2, their parallel permission by PAR-1 and their facts by their Result facts [OP-17].
Clearing ends the lifetime of every filled element, each taking its release in ascending logical index order by the walk of [PROV-6]; for an element type whose release is empty it visits no element and its cost is independent of the length and the capacity, and otherwise it visits each of the old elements once, its cost growing with their number and their own release work.
Clearing ends every reference into the window formed before it, whatever bound it was formed under: each element, range and page reference, an empty range included, becomes invalid [REF-2], and no later placement makes it valid again, while a reference to the window itself names the window and stays valid.
A reference into a window is formed under a bound and stays valid while that bound holds: an element reference under its index being below the length, a range under its end being at most the length, and a page reference while its captured initialized extent stays filled [REF-4]; an end placement keeps such a reference valid, and an end take or a removal at an index ends it.
Writing one element is no window row: it is the ordinary assignment [SET-1], whose old value takes the disposition of [WIN-3].
Rejection: [OP-10] at the call, payload the argument's shape and the row's admitted shapes, with a repair [DIAG-1].

[OP-11] An exchange [GRAM-13] of two owned places of one type writes the second place's old value into the first and the first place's old value into the second in one step, and every possible pair of its two targets is equal or disjoint, neither possibly a proper ancestor of the other.
When the two places are one place the store is unchanged, so an exchange of two elements of one window needs no test that their indices differ [EFF-5].
Equal captured targets, and slots of equal depth under containing paths that are identical step for step or differ only in index steps as [OWN-7] reads them, meet the equality allowance; equal descendant covers alone do not.
That admission concerns its own two arguments: against any other statement an exchange is judged by the ordinary pairwise rule on its two write paths [PAR-1, EFF-5], so an adjacent statement touching either path denies overlap permission.
At every program point each place holds exactly one valid owner, with no hole, vacancy or second owner [WIN-3], and neither root is consumed: both bindings stay live.
The exchange is built in because no source body can write it without a hole [WIN-3], and its record gives its signature and its two write paths [PRE-1].
An exchange over a copy place is refused once at the written bound, as the spelling judgment of [OWN-1] is, and is not judged again at a concrete instance [FN-2].
Rejection: [OP-11] at the exchange, or at its first operand for a copy place, payload the unproved proper-ancestry exclusion with its two targets, or the copy place, with a repair [DIAG-1].

[OP-12] An in-place update [GRAM-13] of an owned place p by a call of a function f whose first argument is p itself is atomic, p's old value entering f by value and f's result being committed to p with no program point between, exactly when f returns p's type with no failure exit and f's declared row writes, moves out of and frees no prefix of p.
The first argument carries the spelling [OWN-1] gives p's class and no other.
The place p is any owned place named by a path [REF-1] and writable under SET-1, a place reached through the referent of a reference parameter whose declared row writes that path included, and the update's effect is a write of p [SET-1].
The function f has no failure exit when every declared result ordinal has p's type and no routed postcondition removes a normal return.
The row of f may read anything and write disjoint storage [EFF-5]; the first argument reads every place an offset of p reads, and EFF-5 refuses a row that writes one of them, so p is located once, at the call's first argument, and the place SET-1's target evaluation names after the call is that same place.
Nothing is said about termination, and a failure is a variant held in the place, not a second result.
A call whose function fails the result condition is no in-place update and is judged as an ordinary assignment [SET-1], in which the consumed argument would end the target root, a rejection of OWN-1 at the argument.
The overlap permission of an in-place update is judged, as every member's, by [PAR-1, PAR-2].
Rejection: [OP-12] at the call, payload the substituted path of p that the row of f writes, moves out of or frees.

[OP-13] A construction record [PRE-1] gives a new value with new storage, whose size it computes at run time from its own count as [OP-9] states, and allocation is total [STOR-8], so no construction has a failure for exhausted storage.
A construction writes its type arguments at every call [FN-2]; there is no type-qualified constructor spelling and no element-list literal in expression position [FORM-5].
A construction at count 0 of a runtime-capacity shape or of paged storage places its content as the type property table states for capacity 0 [TYPE-12].
The construction of segments from a list of lengths builds one segment for each length, segment k holding as many elements as the list's k-th length, each holding the supplied value; its element total, the sum of the lengths, is a runtime sum that no term states, and its run's block holds one more boundary than the list has lengths and that total of elements, its size computed as OP-9 states, its result being the cell itself.
The construction from a full array consumes it into a full window, and the construction into an array consumes a window whose length equals its capacity.
The page length B of paged storage of an element type is the largest power of two whose product with the element's stride ceiling [OP-9] is at most 4096, or 1 when that stride ceiling exceeds 4096; it depends on the element type alone and is the same on every qualified target, and the record that returns it publishes only its declared postcondition, so B supplies no acceptance fact.
A paged storage of positive capacity allocates ceil(cap / B) pages: page 0's allocated length is the least power of two at least the capacity when the capacity is below B, and B otherwise, and each later page has allocated length B; the logical capacity remains the requested count, and the element coordinates remain the page-and-offset map of [WIN-1].
Rejection: none.

[OP-14] The window row whose Operand types cell consumes its window frees an empty window: it admits an argument exactly when the argument's shape is in that cell, of an affine and of a linear element type alike, consumes it and runs its storage release [STOR-3], freeing a box's cell with it; that its length is zero is the row's domain [OP-17].
Its shape parameter is compiler-owned and admits more shapes than OP-10's window parameter; at a boxed argument the row's length reads the box's content, as any content is reached [TYPE-12, OP-4].
A linear element type stays linear [PROV-6]: the proof is about the runtime length and never about the class.
Rejection: [OP-14] at the call, payload the argument's shape and the row's admitted shapes, with a repair [DIAG-1].

## 9. Functions, calls and effects

This chapter owns the callable boundary and function completion, effect rows and their exactness, the interference of a call's arguments, recursion and guaranteed self-tail calls, waiting functions, failures as values with match coverage and the forwarding of a failure, the host call model, and host execution events: a context starts a host call, the host produces its outcome, the context resumes with that outcome, a context ends the execution, or the host terminates it. Each event names its source, its context, the outstanding call it concerns and its change of state.

[FN-1] A function's callable boundary is everything a caller reads of it: its parameters' modes and types, its ordered results' modes and types, its effect row [EFF-1], whether it waits [WAIT-1], and its ordered requirements and ordered postconditions [REL-1].
Every caller, a recursive one included, reads the callee's boundary and never its definition, so a call is checked through the boundary and never by unfolding a body.
A function returns owned values only [GRAM-3, REF-3]; a position found by a search is returned as an index with its bounds relation as a postcondition.
A function writes one result or a list of two or more [GRAM-2]. Each result is one result ordinal, numbered from zero in written order, and the binder spellings of a list are distinct [TYPE-6]; every result judgment applies to each ordinal on its own. A binder's spelling is required, takes no part in the equality of callable signatures, and denotes no runtime storage.
A list's ordinals are handed back together, and a caller names them only through a destructuring binding [GRAM-4]; no expression position produces a result list.
The requirements and postconditions are interface propositions: a Whitefoot definition proves its postconditions [REL-6], and a definition the build supplies satisfies its boundary [SCOPE-3].
The row states which state supplied through reference parameters the function observes or changes, and it is checked both ways against what the body exhibits [EFF-2].
Strengthening a requirement or a postcondition changes the interface every caller sees.
A generic function carries the same boundary over its written type, const and function parameters, and each concrete instance substitutes them before its calls and its body are checked again [FN-2].
A function parameter's signature carries the same parts; its formation and an actual's refinement of it are checked at the binding [FN-4], and the selected actual satisfies its own boundary.
The visibility of a function's signature is the [TYPE-6] table.
A return statement writes one expression for each declared result, and expression i produces exactly result ordinal i's mode and type, with no conversion [TYPE-4].
A use of a reference binding where its referent's value is required is [TYPE-7]'s judgment, and a returned reference is [REF-3]'s, so neither forms a return candidate here.
Rejection: [FN-1] at the return statement, or at the extent of its expression whose mode or type differs, payload the declared result list, the written one, and which of count, mode or type differs.

[FN-11] A function completes only by an edge to its return sink: on one structural normal-control graph over its resolved body, every statement is reachable from the body's entry and the body's normal exit is unreachable.
The graph's edges are those the Control cells of the construct table give [GRAM-13]. A statement's normal successor is the entry of its next sibling statement in its block when one exists, and otherwise that block's normal exit; a block's entry reaches its first statement, or its normal exit when it holds none.
The body's normal exit has no successor. The edges are structural: no constant evaluation, proof or backend reachability removes one.
A call with a normal result edge keeps that edge, so it never proves divergence and never stands for a return, even though whether an outside resource is available lies outside the guarantee [SCOPE-3].
Every function completes by a written return whatever its result type; there is no implicit return.
Of several unreachable statements, the one reported follows the deterministic traversal of [DIAG-1]; a statement after a value delivery in the same block is [GIVE-1]'s judgment and adds no rejection here.
The graph, its reachability, and every call and invariant identity of the source are kept for audit even when one concrete instance is proved uninhabited [STATE-1]; that proof changes only the instance's checked disposition and lowering authority, and never erases a source node or narrows the written row.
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
Every source occurrence contributes, even in an uninhabited instance [STATE-1]. No path condition, constant evaluation, proof, optimizer result or backend reachability narrows the structural graph [FN-11].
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

[EFF-3] A call licenses deduplication with, and reordering past, an equal call with equal arguments when its row is empty, its boundary reaches no one-word cell [SHARE-3], it is not a waiting call [WAIT-1], and it creates no new storage identity, neither an allocation nor an object [EXEC-2].
The ground is that the heap a call takes from is finite and a duplicated take is a different program [STOR-8], that two creations give two objects, each with storage of its own that a write to it or its release reaches apart from the other [SHARE-1], and that a waiting call's changes to shared objects, like the reads and claims of a one-word cell, take effect in the execution's order and appear in no row [SHARE-3].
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
That failure return is an exit of the function, where its postconditions are owed as at every exit [REL-6].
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
Its outcome and what it writes through its arguments are inputs of the execution, constrained only by its contract [REL-1] and by the histories appendix B permits [HOST-2], and it promises no type invariant [REL-3].
A handle it returns is an ordinary owned value [OWN-1], and a handle that must be closed has a linear type [PROV-6].
Rejection: none.

## 10. Relations and contracts

This chapter owns the one relation language and the five places it is written: `requires`, `ensures`, type invariants, loop and local `invariant`s, and range clauses; the domain atom; and, for each read in a relation, its binding environment, its domain, the version it reads, at entry or at exit, and who proves that domain.

[REL-1] A relation is a Boolean combination of atoms. An atom is a comparison between two affine integer expressions; a domain atom: the domain predicate of one row of the operation table, the row's selected type arguments in order, the identities of its operand values in order, and a polarity; a variant atom, which compares the variant a value holds with one named variant; a value equality between two values of one type that has `==` and is not an integer; or an `unchanged` atom, which compares two versions of one place. A range clause adds one bounded `forall` outside such a combination. Every place that states a relation uses this one language.

```wf-ebnf REL-1
contract_block   := "contract" "{" contract_define* requires_clause* ensures_clause* "}"
contract_define  := "define" IDENT "=" relation ";"
requires_clause  := "requires" (relation | range_clause) ";"
ensures_clause   := "ensures" ("when" result_route ":")? (relation | range_clause) ";"
result_route     := (IDENT "is")? TYPEID "(" fieldbind ("," fieldbind)* ")"
type_invariant   := "invariant" (IDENT "(" IDENT ")" ":" relation | "(" IDENT ")" ":" range_clause) ";"
header_invariant := "invariant" (IDENT ":" relation | range_clause)
invariant_stmt   := "invariant" IDENT ":" relation (";" | "{" proof_use+ "}")
relation         := truth_call
                  | affine_expr (clause_op affine_expr | "is" "not"? TYPEID | "unchanged")?
truth_call       := truth_row "(" relation ("," relation)? ")"
truth_row        := "band" | "bor" | "bxor" | "bnot"
clause_op        := "==" | "!=" | "<" | "<=" | ">" | ">="
                  | "+defined" | "-defined" | "*defined" | "/defined" | "%defined"
range_clause     := "forall" IDENT "(" range_binder ("," range_binder)* ")"
                    ("when" relation ("," relation)*)? ":" relation ("," relation)*
range_binder     := IDENT "in" affine_expr ".." affine_expr
affine_expr      := affine_term (affine_add_op affine_term)*
affine_term      := affine_factor ("*" affine_factor)?
affine_factor    := atom | call | "(" affine_expr ")"
affine_add_op    := "+" | "-"
```

The productions above are this chapter's; `atom`, `call`, `place`, `fieldbind`, `proof_use` and the terminals belong to chapter 4's grammar, which names the four `truth_row` spellings as terminals of their own and admits none of them as the callee of a `call`, so a relation that begins with a truth row is a `truth_call`.
A comparison compares the mathematical values of its two sides. A domain atom is written as one infix `defined` row between two values, or as a value that is one domain query row [OP-17] applied to values; a domain atom written in a relation has positive polarity, and `bnot` of it has negative polarity.
A variant atom `e is V` compares the variant tag of the value e, whose type has variants, with V's number in the declaration order of those variants, and `e is not V` holds where they differ. `==` between two values of an equality type [OP-16] that is not an integer compares their corresponding integer parts and variant tags, each part through a payload of variant V compared where both values hold V, and `!=` is its negation. `P unchanged` is the comparison of versions [MSR-3] states.
A truth row [OP-17] applied to relations combines them: `band`, `bor` and `bxor` take two relations and `bnot` one, and a combination nests to any depth.
A definition names the relation or the value its right-hand side states; its name stands for that right-hand side, substituted before formation, in each later definition and clause of its block.
A range clause `forall NAME(x in a..b, ...) when g1, ...: c1, ...` holds when, for every tuple of integers each within its half-open range, each conclusion c holds wherever every guard g holds and the reads that conclusion depends on are defined [REL-4].
Rejection: none.

[REL-2] A value in a relation is a constant, a read, or the result of an operation table row whose domain holds for every operand of its operand types, applied to values; an affine expression combines values with `+` and `-`, and with `*` where at least one of its two factors is a constant expression.
- A constant is a typed integer literal, a named const [CONST-2] or an integer const generic [MSR-6]. A constant expression is an affine expression whose values are all constants; it folds to one mathematical integer, exactly, with no bound on its size.
- Every integer value is its mathematical value, whatever its width and signedness, and the two sides of a comparison need not have one type. A row that converts between integer types is a row like any other.
- A row whose domain does not hold for every operand [OP-17] enters a relation only through its domain atom; its result is no value of a relation.
- `+`, `-` and `*` in a relation denote the mathematical operations and are no row of the operation table, so they owe no domain. `+` and `-` associate from left to right, and parentheses group.
- A read is a root followed by steps: a field selection, a payload selection `.V.f` naming a variant V and one of its fields, a referent selection `^`, a subscript by a value, and, as the last step, a measure that the selected value's TYPE-12 row has. Each field selection is accessible where the relation is written [MOD-5]. The roots each place admits are REL-3's.
- A read whose value is a truth value is a relation only as the operand of a variant atom.
- A relation is formed over at most 4096 expression nodes once its definitions are substituted.
- A relation evaluates nothing: it reads and writes no storage, moves and borrows nothing, adds no effect, and is erased before lowering, with no operation, branch or instruction of its own.
Rejection: none.

[REL-3] Each place a relation is written in has one row of the place table, which gives the roots its reads begin at, the version each root is read at, the state that proves each read's domain outside a range clause, what an instance substitutes for the roots, and the points where an instance is owed.

| Place | Roots | Version read | Domain of a read proved in | An instance substitutes | Owed at |
| --- | --- | --- | --- | --- | --- |
| requirement | the parameters, named consts, const generics, the block's definitions | entry [MSR-3] | the function's entry state after its earlier requirements | the arguments' values before the call | each call of the function, in the caller's state before the call's transfer, each requirement on its own, in written order |
| postcondition | the roots of a requirement, each result binder, and a route's field binders in place of its routed result binder | a parameter by [MSR-3]; a result binder at the exit | the selected exit's state; a read at the entry version in the function's entry state | at an exit, the body's values there; at a call, the arguments' values before the call, the result and the written referents after it | each exit of the body its route selects [REL-6]; each clause in written order, and for each clause its selected exits in source order |
| type invariant | its binder, a value of the type that declares it | the value the site gives | the state of a function whose one parameter is the binder, after the declaring type's earlier invariants | the value at the site | each formation of a value of the declaring type; as a requirement after the written requirements, each parameter of that type or a reference to it; as a postcondition after the written postconditions, each result of that type and the exit version of each written reference to it; for an own parameter or result whose type has variants, each invariant with no bound variables over each variant field of that type, where the value holds that variant, after those above; and each edge leaving a block that holds a value of that type as a shared object's state [SHARE-2]; at a function's boundary in parameter or result order, then variant and field order, then the type's declaration order |
| loop header invariant | the bindings live before the loop and a counted loop's binder | the header's current values | each input of the header: its entry and each next-header input | the input's values | the header's base input and each next-header input, all of its invariants as one batch [STATE-2]; the inputs in source order and the invariants in written order |
| local invariant | the bindings live where it is written | the current values | the entering state | the current values | its point |

- A definition reads the roots of the requirement row and the earlier definitions of its block.
- A range clause's bound variables join the roots of the place it is written in; each is in scope in the ranges after its own, in the guards and in the conclusions. Its name is a fact's name: a requirement's or a postcondition's in the function's signature scope, a loop header invariant's in the header's scope, and a type invariant's among its declaring type's invariant names.
- A type invariant's positions are those of the function instance after substitution [FN-2], so a position written as a type parameter bound to the declaring type is one of that type. A function whose definition the build supplies [SCOPE-3] owes its parameters' type invariants as requirements and gains none as postconditions.
- In a generic function a relation is formed at its symbolic instance, a value whose type is a type parameter taken as an integer, and again at each concrete instance, where `==` over a type that is not an integer is REL-1's value equality. A concrete instance in which such a value's type is one its use does not admit is inactive: it is owed nowhere and holds nowhere.
Rejection: none.

[MSR-3] A relation reads a parameter at its version at the function's entry, and a postcondition reads the referent of a reference parameter whose declared row writes it at two versions: a read through the parameter at its version at the selected exit, and a read under the entry former `entry(p ...)` at its version at entry.
- The entry former's IDENT is a reference parameter whose row writes it, and the former appears only in a postcondition. The steps inside the former apply before those after it, so `entry(buf^.len)` and `entry(buf)^.len` are one read; the former is no runtime value or copy.
- A parameter passed by value is read as the value its caller passed, the places below it included.
- `P unchanged` compares the version P selects at the exit with the version the same selection held at entry, each subscript read as written; it admits any selected type, an equality type [OP-16] or not.
- The entry and exit versions are distinct values even where their contents are equal.
- A declaration whose definition the build supplies [SCOPE-3] reads its parameters with the same spelling and the same versions.
Rejection: none.

[REL-4] A read is defined where each of its subscripts selects an existing slot of the subscripted value [TYPE-12], each payload selection selects the variant its value holds, and each referent selection follows a valid reference [REF-2].
- Outside a range clause, and in a range clause's ranges, each read's definedness is owed in the state REL-3's row names for the read's place, before the relation's own instance [REL-6].
- Inside a range clause, the guards' and conclusions' reads owe nothing. The reads a conclusion depends on are the reads its clause's ranges and guards form and the reads it forms itself; an instance of the clause states each conclusion where every read it depends on is defined, so two conclusions that read payloads of different variants each hold where their own variant is held. The reads of `P unchanged` include its entry selection.
Rejection: none.

[REL-5] A relation written at a place is formed exactly when every condition below holds:
1. each form is one REL-1 and REL-2 admit, each read begins at a root the place's REL-3 row admits, and each field selection is accessible [MOD-5];
2. a variant atom's operand is a read whose type has variants and V is one of them, a value equality's two sides have one type, an equality type [OP-16], and the entry former and `unchanged` read a referent with two versions [MSR-3];
3. a route names one result of the function whose type after substitution has variants, one variant V of that type and distinct declared fields of V, each bound to a fresh name; it may leave out the result's binder exactly when one result has that type;
4. a type invariant's declaring type declares no generic parameters, is not opaque, and has each field private or public and readonly [MOD-6]; its invariant names are distinct, and its relation reads its binder;
5. a range clause has one or two bound variables and at least one conclusion, and no conclusion requires two variants at one key or a variant its guards exclude: a conclusion requires the variant of each payload selection in its own reads and its guards' reads and of each guard `e is V`, and excludes the variant of each guard `e is not V`, keyed by the read up to the value with variants, two keys being one exactly where they are written identically after formation;
6. a contract block holds at least one requirement or postcondition;
7. at an instance whose entry state is not contradictory [STATE-1], each written postcondition and each unrouted type invariant postcondition is selected by at least one exit of the body.
Rejection: [REL-5] at the smallest node whose condition fails, payload the place, the condition it fails and the form.

[REL-6] At each point where a place's REL-3 row owes a relation, its instance, with the row's substitution made, is an obligation derived in the state at that point [DER-1], and so is the definedness of each read REL-4 owes there.
- A requirement derived at a call adds no fact for a later requirement; a call owes every requirement of its callee, a contradictory one included, and nothing reaches the callee's transfer before all of them are derived.
- An unrouted postcondition is owed at every exit the caller continues from, error exits included. A routed postcondition is owed at each exit whose returned value may hold its variant, in the state where it holds that variant, and at no exit whose returned value holds another variant; a route whose variant is the error variant is owed at each error exit.
- A function formal's contract binds each actual bound to it [FN-4]: each of the actual's requirements is derived from the formal's requirements, and each of the formal's postconditions from the actual's postconditions or, for a postcondition that an integer read ends equal to its entry value, from the actual's row writing nothing that overlaps that read [OWN-7].
- An invariant's instance is derived by chapter 11, a written certificate included [PRF-1].
- A function whose definition the build supplies has no exit that owes its postconditions [SCOPE-3]. Recursion, forward calls and every concrete generic instance owe and receive relations by this same rule, and where a derived instance holds as a fact is [STATE-2]'s.
Where instances owed at one site are not derived, the rejection names the first in the order the place's REL-3 row gives, requirements before postconditions; among sites, the order of chapter 13 selects one [DIAG-1].
Rejection: [REL-6] at the site the place's REL-3 row names, payload the place, the relation's clause, the instance and its first atom not derived.

## 11. Proof

This chapter owns the state and its meaning, a valuation for each arrival at a point; the entry content of a reference parameter's referent, which is known only on the paths its effect row and contracts read; facts and the conditions under which they hold; the sources of facts; joins and loop headers; the one derivation, its structural ceilings, and a required obligation over a ceiling, which rejects naming that ceiling; certificates; invariants; and the redundancy rules.

[STATE-1] The state at a program point maps places to symbolic values and holds facts about those values, each with the condition, over the branches taken, under which it holds; along one path facts are only added. For each concrete arrival at the point there is a valuation of the symbolic values consistent with that arrival's activation, the current iteration of each enclosing loop and the edges its activation took, under which every place holds the content the state gives and every fact whose condition holds is true. Two distinct symbols show neither that their values differ nor that the objects they name are distinct, and the state holds no fact about object identity.
Rejection: none.

[DER-1] An obligation is a relation that must be derived at one program point, and one derivation, fixed and terminating, derives every obligation. A harder proof is written as the steps of a `use` certificate and checked by the same derivation.
Rejection: none.

## 12. Concurrency and overlap permission

This chapter owns where a started strand begins and is joined; the types a shared object's state and a frozen object's value may have, and the read-only share; atomic statements, each of which touches one shared object; the order of host effects; and which members of a strand may be executed overlapped, judged by accesses and by values, where an author's `apart` over a ceiling is a certificate that fails and rejects, and a permission the implementation tries over a ceiling is only not granted.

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
Rejection: none.

[PAR-3] A counted loop that carries a separation certificate owes, as a required obligation that holds or rejects, that for any two distinct values of its binder within its range each pair of accesses of the two iterations of which at least one writes is disjoint or a pair of accumulating accesses of one cell [PAR-1].
In that obligation, every access of a call is the callee's declared effect row with the actual paths substituted [EFF-5], and a pair of accesses counts as accumulating under [PAR-1] only when the reads and writes of its accumulation lie in the loop body itself, so no other function's body bears on the verdict.
The certificate's proof steps are written steps of that obligation, checked by the one derivation [DER-1] as every certificate's steps are [PRF-2].
The certificate holds when the obligation is proved with its steps; one that does not hold, one over a ceiling [DER-2] included, rejects.
A certificate that has steps is redundant when the same obligation is proved without them [PRF-1]; a certificate without steps is the request that the one derivation prove the obligation, and is never redundant.
A holding certificate establishes only the disjointness [PAR-2] asks for; a permission refused for another of [PAR-1]'s conditions is not granted, as for every loop. Like every proof form it is erased before lowering.
Rejection: [PAR-3] at the certificate, payload the first pair of accesses left overlapping.

[PAR-4] A write of a cell accumulates by values when the value it writes is fixed by the cell's previous value through one row of the operation table that has an accumulation identity at the cell's type, or is one value that every write of that cell writes.
A cell is a place that members accumulate, by an operation accumulation or by a mark. An operation accumulation uses a row that takes the cell's type as both operands and result and whose accumulation-identity cell gives an identity at that type [OP-17].
An operation accumulation writes the result of that row, applied, in either operand order, to the value read from the cell with no write of that cell between that read and this write, and to a value whose definition reads no cell the members accumulate; which values are equal is decided by value equality [EXEC-1], with no proof.
A mark writes one value, which reads no storage, at every write of that cell in every member.
Each cell has one row, or one marked value, across the members; a cell written by an operation accumulation and by a mark accumulates by neither.
Every other access of a member to an accumulated cell is a read whose value reaches only that member's accumulating writes of the cell, as their old value.
At each type at which a row has an accumulation identity, the row is total, has no domain obligation, and is associative and commutative with that identity on both sides; so the in-order value of each cell is the row applied over any tree whose leaves are the cell's value before the members and each member's contributions, each once, with any number of identity leaves; and the in-order value of a marked cell is its mark when any member wrote it and its previous value otherwise. So the members' private copies of each accumulated cell, combined at the join [WAIT-2], give every such cell its in-order value.
Through a call, a write of a cell through a reference argument accumulates by values when the callee's body, read with that parameter's referent in place of the cell's root, writes that referent only by such accumulations with the same row, or the same mark, and reads it only as their old values, the chain of such calls being acyclic. This judgment reads the callee's body and serves only the permission [PAR-2] gives.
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
The starting strand joins the started one, a wait [WAIT-2] that completes when the started strand has completed: for a whole statement, when the activation that executed the call leaves by any edge, the started strand having released the call's result; for a binding statement, at the beginning of the first later statement of the binding statement's block that names the binding or contains an edge leaving that block, and otherwise at that block's end, the binding holding the call's result from the join on.
An execution that ends [EXEC-8] before the started strand completes leaves the join uncompleted, and that end is no abort [EFF-4].
Rejection: [WAIT-3] at the call, payload the failed condition and its repair.

[SHARE-1] The state of a shared object and the value of a frozen object [EXEC-2] are each a value of any type that has the properties this rule states.
A read-only share gives a further handle to the shared object its argument names, through which the state is only read [SHARE-2]; no step turns a read-only handle into a handle that writes.
A handle to a state of a linear type is linear [PROV-6], so each of its handles ends in a close [EXEC-2]. A linear state type has no owned part [OWN-15] that is a handle to a state of that type, the owned parts of the state a handle names counting here as owned parts of the handle, since such a handle would keep the object's last close from being reached; it is judged at a generic function's symbolic instance under the classes its type parameters have there, and again at each concrete instance.
Where a value of each type may stand is its placement cell [TYPE-12]. The state is storage of no binding and belongs to no strand [WAIT-2]; paths into it start at it [REF-1], and the binding of an atomic statement [SHARE-2] is the only form that forms one.
No owned part of a frozen value's type [OWN-15], the type itself among them, has a shared-access cell that is filled [TYPE-12], so nothing it holds changes. A path through its handle's read-only projection is read-only [TYPE-2] and is never moved or consumed [OWN-1]; reading it needs no atomic statement and is admitted wherever a read of the handle is, an atomic statement's guard and block included.
Rejection: [SHARE-1] at the type argument or place, payload the failed condition and its repair.

[SHARE-2] An atomic statement names one handle and gives its guard and block one binding, a reference to the whole state of the object that handle names.
The binding's path is the state [REF-1], so every place the guard and the block reach in that state, the entries of a keyed collection in it among them, is a path from that one root, told apart from the others by [OWN-7].
Every path formed through the binding of a statement whose handle is read-only is read-only, its root and every selected descendant included; reads, and calls whose substituted rows only read those paths, are admitted, while writing, whole-value replacement, exchange and consumption through them are refused. This authority follows reference aliases, projections and call substitution [EFF-5].
The statement reads its handle when it begins, before it holds the state, so the handle forms no path through the binding. The object stays live until the statement completes, whatever the block does with the handle's place [EXEC-2]. The binding is in scope in the guard and the block, and its root leaves scope when the block ends by any edge [REF-2].
An atomic statement is a waiting step [WAIT-1]. Its guard and block contain no call that may wait and no atomic statement.
The guard has the condition judgment of a branch, writes no path, and reaches no path any owned part of whose type [OWN-15], the type itself among them, has a changes-by-itself cell that holds `yes` [TYPE-12]. The guard and the block may read one-word cells, each read taking effect on its own [SHARE-3].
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
