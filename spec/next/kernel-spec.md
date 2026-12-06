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

### The type property table

[TYPE-12] Every type form has one row of the type property table, and a rule names a type only through a property in that row.
A row's Type form cell names type forms, each written in code with its arguments, or names a class of types in words, and a row may name several forms whose other cells are the same.
A type a row names takes that row, and a type no row names takes the row of its class, so every type has exactly one row; the fieldless opaque structs of the host modules are named by the rows of appendix B, whose table has this table's header.
In a form, `T` and `V` stand for its type arguments and `N` for its const argument; a form written with `N` has constant capacity, and the same form written without it has the capacity its construction gives it [OP-13].
Each other cell is one value of its column or several joined by `; `, and the table of values gives each column's values and the one meaning of each; in a value, `N` stands for a decimal number.
A cell of a generic form is read at the form's arguments, so each instance takes the cells its own arguments give it.
A window is a type whose Measures cell has a `cap` value, a type's element type is the part its Parts cell names as elements, and a cell is a type whose Parts cell is `content owned`.

| Column | Value | Meaning |
| --- | --- | --- |
| Parts | `none` | The type has no parts. |
| Parts | `fields owned` | The type of each of its fields, each an owned part. |
| Parts | `payload fields owned` | The type of each payload field of each of its variants, each an owned part. |
| Parts | `elements owned` | Its element type `T`, an owned part: each element a value holds is a value of it. |
| Parts | `content owned` | Its content type `T`, an owned part: the value of its field `inner`, held in its cell's storage. |
| Parts | `entry values owned` | Its entry value type `V`, an owned part: the value of each entry that holds one. |
| Parts | `state reached` | Its state type `T`, a part reached through the handle: the state of the shared object the handle names [EXEC-2], which the atomic statements on that object write [SHARE-2]. |
| Parts | `value reached` | Its value type `T`, a part reached through the handle: the value of the frozen object the handle names, read as the readonly field `inner`, which nothing writes [SHARE-1]. |
| Parts | `entry values reached` | Its entry value type `V`, a part reached through the target that names the entries, whose atomic statement writes them [SHARE-2]. |
| Parts | `elements reached` | Its element type `T`, a part reached through the reference: the elements of the storage the run names [REF-4]. |
| Parts | `verdict reached` | The verdict of the one-word cell the handle names, reached through the handle and written by its claims [SHARE-3]; it is no type. |
| Parts | `host object reached` | An object of the host that the handle names, reached through the handle and read and written by the host functions given it [HOST-2]; it is no type. |
| Parts | `by argument` | The parts of its argument, in each instance [FN-2]. |
| Copy | `yes` | The type has copy. |
| Copy | `by parts` | Its parts and its declaration decide it [OWN-1]. |
| Copy | `by bound` | Its bound decides it [OWN-1]. |
| Copy | `-` | The column does not apply: the form is the referent of a reference kind, which is no type [TYPE-8]. |
| Drop | `yes` | The type has drop. |
| Drop | `by parts` | Its parts and its declaration decide it [OWN-1]. |
| Drop | `by bound` | Its bound decides it [OWN-1]. |
| Drop | `-` | The column does not apply, as for Copy. |
| `==` | `yes` | The type is an equality type [OP-16]. |
| `==` | `no` | The type is not an equality type. |
| `==` | `by parts` | Its declaration and its owned parts decide whether it is an equality type [OP-16]. |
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
| Subscript (slot map injective; contiguous) | `offset` | A subscript takes a `u64` offset, owes that it is below the base's `len` [OP-4], and selects the element at that logical offset [WIN-1], a place of its element type. |
| Subscript (slot map injective; contiguous) | `entry offset` | A subscript takes a `u64` offset, owes that it is below the base's `len`, and selects the entry under the key at that offset of the key set its target names [SHARE-2], a place of type `Option<V>`. |
| Subscript (slot map injective; contiguous) | `key` | The type holds an entry under every key: a subscript takes as its offset a byte-run reference `&[u8]` or a key-set place [SHARE-2], owes nothing, and selects the entry under that key, a place of type `Option<V>`. |
| Subscript (slot map injective; contiguous) | `segment offset` | A subscript takes a `u64` offset, owes that it is below the base's `len`, and selects one segment, a run of its elements [REF-4]. |
| Subscript (slot map injective; contiguous) | `page` | The selector `pages` and a `u64` offset, which owes that it is below the page count, select one page, a run of its elements [REF-4]. |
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
| Release does work | `parts` | Its release releases each owned part the value holds, by the walk of [PROV-6], and does work exactly when the release of an owned part's type does and the type can hold such a part: a form of constant capacity zero holds no element. |
| Release does work | `parts, then cell` | Its release releases its content, then frees its cell unless the content is in static storage; it does work. |
| Release does work | `parts, then pages` | Its release releases its elements, then frees each allocated page; it does work. |
| Release does work | `parts, then storage` | Its release releases each entry value it holds, then gives back the storage the runtime holds for it; it does work. |
| Release does work | `storage` | Its release gives back the storage the runtime holds for it; it does work. |
| Release does work | `handle` | Its release ends the handle [EXEC-2]; it does work. |
| Release does work | `by bound` | It does work unless its bound grants copy [FN-2]. |
| Release does work | `-` | The column does not apply, as for Copy. |
| Changes by itself | `yes` | A host function given the value observes a value that the host changes with no write by the program, so an atomic statement's guard reaches none [SHARE-2]. |
| Changes by itself | `no` | Nothing but a write by the program changes what a value of the type names. |
| Changes by itself | `by argument` | Its argument's, in each instance. |
| Changes by itself | `-` | The column does not apply, as for Copy. |
| Layout ceiling | `(N, N)` | Its size ceiling and its alignment ceiling, in bytes; its parts enter no sequence [OP-9]. |
| Layout ceiling | `fields in sequence` | The sequence rule [OP-9] over its fields' pairs in declaration order. |
| Layout ceiling | `tag then payloads` | (1, 1) when no variant has a payload field and there are at most two variants, (4, 4) when none has one and there are more, and otherwise the sequence rule over a (4, 4) tag followed by every variant's payload fields in variant and field declaration order. |
| Layout ceiling | `elements repeated` | Its element type's pair repeated once for each slot of its constant capacity. |
| Layout ceiling | `elements repeated, then a word` | The sequence rule over that repeated block followed by one (8, 8) word, its length. |
| Layout ceiling | `elements repeated, then two words` | The sequence rule over that repeated block followed by two (8, 8) words, its length and its window origin. |
| Layout ceiling | `by argument` | Its argument's, in each instance. |
| Layout ceiling | `-` | The column does not apply, as for Copy. |
| Reference origin | `none` | No range step forms a reference over a place of the type [REF-4]. |
| Reference origin | `range` | A range step over a place of the type forms a range reference `&[T]` [REF-4]. |
| Reference origin | `run` | A range step over a place of the type forms a run reference `&Run<T>` [REF-4]. |
| Reference origin | `page range` | A page that its selector `pages` selects forms a range reference `&[T]` [REF-4]. |

| Type form | Parts | Copy | Drop | `==` | Placement | Storage | Subscript (slot map injective; contiguous) | Measures | Release does work | Changes by itself | Layout ceiling | Reference origin |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `i8`, `u8` | none | yes | yes | yes | any | inline | none | none | no | no | (1, 1) | none |
| `i16`, `u16` | none | yes | yes | yes | any | inline | none | none | no | no | (2, 2) | none |
| `i32`, `u32` | none | yes | yes | yes | any | inline | none | none | no | no | (4, 4) | none |
| `i64`, `u64` | none | yes | yes | yes | any | inline | none | none | no | no | (8, 8) | none |
| `f32` | none | yes | yes | no | any | inline | none | none | no | no | (4, 4) | none |
| `f64` | none | yes | yes | no | any | inline | none | none | no | no | (8, 8) | none |
| `unit` | none | yes | yes | yes | any | inline | none | none | no | no | (1, 1) | none |
| a struct that is not opaque | fields owned | by parts | by parts | by parts | any | inline | none | none | parts | no | fields in sequence | none |
| an enum | payload fields owned | by parts | by parts | by parts | any | inline | none | none | parts | no | tag then payloads | none |
| an opaque struct with fields that no row names | fields owned | by parts | by parts | by parts | any but const item | inline | none | none | parts | no | fields in sequence | none |
| a fieldless opaque struct that no row names | none | by parts | by parts | by parts | any but const item | inline | none | none | no | no | (32, 16) | none |
| `Array<T, N>` | elements owned | by parts | by parts | by parts | any | inline | offset; injective; contiguous | len constant | parts | no | elements repeated | range |
| `Array<T>` | elements owned | by parts | by parts | no | cell content | in a cell; static at capacity 0 | offset; injective; contiguous | len exact | parts | no | (16, 8) | range |
| `Slots<T, N>` | elements owned | by parts | by parts | no | any but const item | inline | offset; injective; contiguous | len exact; cap constant | parts | no | elements repeated, then a word | range |
| `Slots<T>` | elements owned | by parts | by parts | no | cell content | in a cell; static at capacity 0 | offset; injective; contiguous | len exact; cap exact | parts | no | (24, 8) | range |
| `Ring<T, N>` | elements owned | by parts | by parts | no | any but const item | inline | offset; injective | len exact; cap constant; head bounded | parts | no | elements repeated, then two words | none |
| `Ring<T>` | elements owned | by parts | by parts | no | cell content | in a cell; static at capacity 0 | offset; injective | len exact; cap exact; head bounded | parts | no | (32, 8) | none |
| `Segments<T>` | elements owned | by parts | by parts | no | cell content | in a cell | segment offset; injective; contiguous | len exact | parts | no | (16, 8) | range |
| `Paged<T>` | elements owned | by parts | by parts | no | cell content | in a cell, with pages; static at capacity 0 | offset; injective; page | len exact; cap exact; page count | parts, then pages | no | (32, 8) | run; page range |
| `Box<T>` | content owned | by parts | by parts | no | any but const item | cell | none | none | parts, then cell | no | (8, 8) | none |
| `Shared<T>`, `SharedRead<T>` | state reached | by parts | by parts | no | any but const item | runtime | none | none | handle | no | (8, 8) | none |
| `Frozen<T>` | value reached | by parts | by parts | no | any but const item | runtime | none | none | handle | no | (8, 8) | none |
| `ConcurrentHashMap<V>` | entry values owned | by parts | by parts | no | any but const item | runtime | key | none | parts, then storage | no | (8, 8) | none |
| `KeySet` | none | by parts | by parts | no | any but const item | runtime | none | len bounded; bytes bounded | storage | no | (16, 8) | none |
| `Entries<V>` | entry values reached | by parts | by parts | no | any but const item | runtime | entry offset | len exact | no | no | (24, 8) | none |
| `DecisionCell` | verdict reached | by parts | by parts | no | any but const item | runtime | none | none | handle | no | (8, 8) | none |
| the run a `&[T]` names | elements reached | - | - | - | none | - | offset; injective; contiguous | run len | - | - | - | range |
| the run a `&Run<T>` names | elements reached | - | - | - | none | - | offset; injective | run len | - | - | - | run |
| a type parameter | by argument | by bound | by bound | by bound | by argument | by argument | none | none | by bound | by argument | by argument | none |

Rejection: none.

[TYPE-13] The parts of a type are what its Parts cell names [TYPE-12] at the type's arguments, each owned or reached as the cell's value says; a verdict and a host object are parts that are no type.
Two sets are read from them, and each holds the type itself: a type with its owned parts is the least set that holds the type and, for each type in it, the type of each of its owned parts; a type with all its parts is the least set that holds the type and, for each type in it, the type of each of its parts, owned or reached.
Each set holds a type once, so it is finite for a recursive type, and a walk of either visits a type and then the parts of each type it holds, depth first and in declaration order, reaching each type once.
The parts a value owns are the values it holds of its type's owned parts: each of its fields, each payload field of the variant it holds, each element it holds, its content, and each entry value it holds.
Rejection: none.

[TYPE-9] A value takes only a place its type's Placement cell admits [TYPE-12], and a type argument takes, in each instance, every place its parameter takes in the instantiated declaration's signature and body [FN-2].
The places are a binding, a value parameter, a result, a field, a payload field, an element, an entry value, the content of a cell, the state of a shared object, the value of a frozen object, an operand of an exchange [OP-11] and a const item [CONST-2], and a form's type parameter takes the place of the part its Parts cell makes of it [TYPE-13]: a field, a payload field, an element, an entry value, the content of a cell, the state of a shared object or the value of a frozen object.
A reference kind takes no place [TYPE-8], so a reference may name a referent of any type.
A move of a value whose type takes only the content of a cell is refused at the consumed place, since the moved value would take a place that is not a cell's content.
Rejection: [TYPE-9] at the complete `type`, at the complete `targ` for a written type argument, at the complete `call` for a type argument its operand supplies, or at the complete consumed `place` for a move, payload the type, the place it would take and the places its Placement cell admits, with a repair [DIAG-1].

[MSR-1] The measures of a type are those its Measures cell names [TYPE-12], each read by value at a place of the type [OP-15], and a measure of a place is a term of the relation language [REL-1].
A measure that a readonly field declares is that field; a measure that no field declares, a run's length or a page count, is read in the same form and is no place, so a borrow whose complete place selects one is refused and the measure is read by value.
Rejection: [MSR-1] at the complete `place` of the borrow, payload the measure, with a repair [DIAG-1].

[OP-9] An allocation's size is computed at run time, and a size the target cannot allocate is heap exhaustion; a stored type has fixed language layout ceilings, which its Layout ceiling cell gives [TYPE-12].
A construction and a growth whose rows compute a size [OP-13, OP-10] compute the byte size of their storage from their own count, or from the sum of their lengths and their number, with the checked arithmetic [STOR-6] fixes, and a size the selected target cannot allocate, a sum of lengths that wraps included, is a request the heap cannot serve, which is heap exhaustion [STOR-8].
No count or length carries a static obligation, and every value of its `u64` type is admitted.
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

[OP-16] A type is an equality type when its `==` cell [TYPE-12] is `yes`; when the cell is `by parts`, its declaration removes no capability [TYPE-2] and the type of each of its owned parts [TYPE-13] is an equality type; or when the cell is `by bound` and its bound is `Int` or `Eq` [FN-2]. A generic form's instance is judged with its arguments substituted, and every equality type is copy [OWN-1].
For two values a and b of one equality type, `a == b` is `True()` exactly when a and b are the same value [EXEC-1]: two integers that are equal as mathematical integers, or any two values of a type with one value, where the cell is `yes`; and, where the cell is `by parts`, two values that hold the same variant when the type's parts are payload fields, and whose corresponding owned parts are pairwise equal. `a != b` is its exact Boolean complement. The relation is therefore reflexive, symmetric and transitive at every equality type.
Both operands have one exact type, the operand-derived type the operation table's agreement selects [OP-7], which for a nominal type is that nominal type and never another of equal representation, and for a type parameter is that one live parameter; a pair whose type is not an equality type has no row [OP-7], and the repair [DIAG-1] names the first owned part, in declaration order, whose type is not one. A place operand is read without being consumed, as every equality type is copy.
Both operations are pure and total: after normal operand evaluation they read only the two values, evaluate no function, trap never and convert nothing. The order in which the parts of the two values are compared is not specified and is not observable.
Lowering compares the held variant and then the owned parts this rule names. It never reads padding or storage no variant of the held value owns [STOR-6]. A comparison of whole representations is a lowering of a type only where it gives this rule's answer on every value of that type.
The ordering operations compare integers only [OP-17].
Rejection: none.

### Constants

[CONST-2] A `const IDENT: type = cvalue;` item declares an immutable, program-lifetime, read-only static value, with the `cvalue` production of the fence below.

```wf-ebnf CONST-2
cvalue := literal | STRING | IDENT | "[" cvalue ("," cvalue)* "]"
        | (TYPEID | type_path) targs? ("::" TYPEID)? "(" (IDENT ":" cvalue ("," IDENT ":" cvalue)*)? ")"
```

Its type is admitted exactly when no type among it with its owned parts [TYPE-13] has a Placement cell that excludes a const item [TYPE-12], and its value is immutable static storage, which no release frees [STOR-3].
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

## 8. Operations

This chapter owns the operation table, the interval of a value, the domain predicate of each row of the table, and the window operations, each defined as a transformation of the store.

### Operation table

[OP-17] Every operation is one row of the operation table, a function of values: at operand values its Domain admits it gives its Result value, and once its domain is proved in the state before the step it publishes its Result facts about that value.

| Operation | Operand types | Result type | Domain (proved in the state before the step) | Result value | Result facts (published once the domain is proved) | Domain predicate |
| --- | --- | --- | --- | --- | --- | --- |
| `+` | (T, T), T integer | T | m <= a + b <= M | a + b | r == a + b | `+defined` |
| `-` | (T, T), T integer | T | m <= a - b <= M | a - b | r == a - b | `-defined` |
| `*` | (T, T), T integer | T | m <= a * b <= M: a relation when an operand is constant, and otherwise derived when the four products of a's and b's interval endpoints [OP-18] lie in [m, M] | a * b | the corner hull of a * b; when an operand is the constant c and x is the other: r == c * x | `*defined` |
| `/` | (T, T), T integer | T | b != 0, and when T is signed, a != m or b != -1 | the quotient of a by b, truncated toward zero | the corner hull of the truncating quotient, b split; when a >= 0 and b >= 0: r <= a. When T is unsigned: the values of `*` at (r, b) and at (b, r) are at most a; for each integer j >= 0, when a - (j + 1) * b <= -1: r <= j; and when b is the constant k: k * r <= a and a <= k * r + k - 1 | `/defined` |
| `%` | (T, T), T integer | T | as `/` | a - b * q, q the value of `/` at (a, b): zero or of a's sign | [min(0, max(a0, 1 - D)), max(0, min(a1, D - 1))] with D = max(abs(b0), abs(b1)); when a >= 0 and b >= 0: 0 <= r, r <= a and r <= b - 1. When T is unsigned and b is the constant k: r == a - k * q, where q is the value of `/` at (a, b) and has that row's result facts | `%defined` |
| `ineg` | (T), T signed integer | T | a != m | -a | r == -a | `ineg.defined` |
| `iabs` | (T), T signed integer | T | a != m | abs(a) | the corner hull of abs(a), a split; a <= r | `iabs.defined` |
| `ishl` | (T, u32), T integer | T | b <= K - 1 | wrap_T(a * 2^b), the fixed-width shift, which may discard high bits | when a0 >= 0 and the corner hull of a * 2^s lies in [m, M]: that hull | `ishl.defined` |
| `ishr` | (T, u32), T integer | T | b <= K - 1 | floor(a / 2^b): an arithmetic shift for a signed T and a logical one for an unsigned T | the corner hull of floor(a / 2^s); when a >= 0: r <= a. When T is unsigned: r is the value of `/` at (a, P) and has that row's result facts, where P is the value of `ishl` at (1_T, b) and has that row's result facts, so that 1 <= P <= 2^(K - 1) | `ishr.defined` |
| `+wrap` | (T, T), T integer | T | always | wrap_T(a + b) | when the corner hull of a + b lies in [m, M]: that hull, b0 <= r - a <= b1 and a0 <= r - b <= a1 | none |
| `-wrap` | (T, T), T integer | T | always | wrap_T(a - b) | when the corner hull of a - b lies in [m, M]: that hull and -b1 <= r - a <= -b0 | none |
| `*wrap` | (T, T), T integer | T | always | wrap_T(a * b) | when the corner hull of a * b lies in [m, M]: that hull | none |
| `ineg.wrap` | (T), T signed integer | T | always | wrap_T(-a) | when a0 >= m + 1: the corner hull of -a | none |
| `iabs.wrap` | (T), T signed integer | T | always | wrap_T(abs(a)), so m gives m | when a0 >= m + 1: the corner hull of abs(a), a split; a <= r | none |
| `ishl.wrap` | (T, u32), T integer | T | always | wrap_T(a * 2^(b mod K)) | when a0 >= 0 and the corner hull of a * 2^s lies in [m, M]: that hull | none |
| `ishr.wrap` | (T, u32), T integer | T | always | floor(a / 2^(b mod K)) | the corner hull of floor(a / 2^s); when a >= 0: r <= a | none |
| `+defined` `-defined` `*defined` `/defined` `%defined` | (T, T), T integer | Bool | always | True() exactly when the Domain of the row it names, `+`, `-`, `*`, `/` or `%`, holds at (a, b) | none | none |
| `ineg.defined` `iabs.defined` | (T), T signed integer | Bool | always | True() exactly when the Domain of `ineg` or `iabs` holds at a | none | none |
| `ishl.defined` `ishr.defined` | (T, u32), T integer | Bool | always | True() exactly when b <= K - 1 | none | none |
| `+checked` `-checked` `*checked` | (T, T), T integer | Result<T, Overflow> | always | Ok(value: z) when the Domain of the exact row, `+`, `-` or `*`, holds at (a, b), z being that row's value there; otherwise Err(error: Overflow()) | on the edge that selects Ok [STATE-2]: the exact row's positive domain atom at (a, b), and z, the exact row's value at (a, b), with that row's result facts | none |
| `/checked` `%checked` | (T, T), T integer | Result<T, DivError> | always | Err(error: DivideByZero()) when b == 0; Err(error: DivOverflow()) when T is signed, a == m and b == -1; otherwise Ok(value: z), z being the value of `/` or `%` at (a, b) | as `+checked` | none |
| `ineg.checked` `iabs.checked` | (T), T signed integer | Result<T, Overflow> | always | Ok(value: z) when a != m, z being the value of `ineg` or `iabs` at a; otherwise Err(error: Overflow()) | as `+checked`, at a | none |
| `+sat` | (T, T), T integer | T | always | a + b clamped to [m, M] | the corner hull of a + b, each end clamped to [m, M]; when a >= 0 and b >= 0: a <= r and b <= r | none |
| `-sat` | (T, T), T integer | T | always | a - b clamped to [m, M] | the corner hull of a - b, each end clamped to [m, M]; when a >= 0 and b >= 0: r <= a | none |
| `*sat` | (T, T), T integer | T | always | a * b clamped to [m, M] | the corner hull of a * b, each end clamped to [m, M]; when a >= 0 and b >= 1: a <= r; when b >= 0 and a >= 1: b <= r | none |
| `imin` | (T, T), T integer | T | always | the lesser of a and b | [min(a0, b0), min(a1, b1)]; r <= a and r <= b | none |
| `imax` | (T, T), T integer | T | always | the greater of a and b | [max(a0, b0), max(a1, b1)]; a <= r and b <= r | none |
| `imulhi` | (T, T), T integer | T | always | floor(a * b / 2^K), the high half of the double-width product | the corner hull of floor(a * b / 2^K); when a >= 0 and b >= 0: r <= a and r <= b | none |
| `iand` | (T, T), T integer | T | always | the bitwise and of a's and b's K-bit two's complements | when a0 >= 0 or b0 >= 0: 0 <= r, and r <= x1 for each operand interval [x0, x1] with x0 >= 0; when a >= 0: 0 <= r and r <= a; when b >= 0: 0 <= r and r <= b | none |
| `ior` | (T, T), T integer | T | always | the bitwise or of a's and b's K-bit two's complements | when a0 >= 0 and b0 >= 0: [max(a0, b0), min(a1 + b1, 2^bitlen(max(a1, b1)) - 1)]; when a >= 0 and b >= 0: a <= r and b <= r | none |
| `ixor` | (T, T), T integer | T | always | the bitwise exclusive or of a's and b's K-bit two's complements | when a0 >= 0 and b0 >= 0: [0, min(a1 + b1, 2^bitlen(max(a1, b1)) - 1)] | none |
| `inot` | (T), T integer | T | always | M + m - a, the bitwise complement of a's K bits | r == M + m - a | none |
| `irotl` `irotr` | (T, u32), T integer | T | always | a's K bits rotated left or right by b mod K | none | none |
| `ipopcount` | (T), T integer | u32 | always | the number of one bits among a's K bits | when a0 >= 0: [1 when a0 >= 1 and 0 otherwise, bitlen(a1)]; when a0 <= -1: [0, K] | none |
| `iclz` | (T), T integer | u32 | always | the number of zero bits above the highest one bit among a's K bits, and K when a is zero | when a0 >= 0: [K - bitlen(a1), K - bitlen(a0)]; when a0 <= -1: [0, K] | none |
| `ictz` | (T), T integer | u32 | always | the number of zero bits below the lowest one bit among a's K bits, and K when a is zero | when a0 >= 1: [0, bitlen(a1) - 1]; when a0 <= 0: [0, K] | none |
| `ibswap` | (T), T integer of width 16 or more | T | always | a's K bits with their bytes in reverse order | none | none |
| `==` `!=` | (T, T), T an equality type [OP-16] | Bool | always | True() exactly when a and b are the same value [OP-16], and for `!=` exactly when they are not | none | none |
| `<` `<=` `>` `>=` | (T, T), T integer | Bool | always | True() exactly when a < b, a <= b, a > b or a >= b as mathematical integers | none | none |
| `reinterpret` | (Src), written <Src, Dst>: `i8` and `u8`, `i16` and `u16`, `i32` and `u32`, or `i64` and `u64`, either way | Dst | always | the value of Dst with a's K bits, wrap_Dst(a) | when [a0, a1] lies in Dst's range: [a0, a1]; when a1 <= -1 and Dst is unsigned: [a0 + 2^K, a1 + 2^K]; when Dst is signed and a0 >= 2^(K - 1): [a0 - 2^K, a1 - 2^K]; when min(Dst) <= a <= max(Dst): r == a; when a <= -1 and Dst is unsigned: r == a + 2^K; when Dst is signed and a >= 2^(K - 1): r == a - 2^K | none |
| `reinterpret` | (Src), written <Src, Dst>: `i32` or `u32` and `f32`, or `i64` or `u64` and `f64`, either way | Dst | always | the value of Dst with a's bits, every NaN payload and sign bit kept | none | none |
| `fadd.strict` `fsub.strict` `fmul.strict` `fdiv.strict` | (F, F), F float | F | always | the IEEE 754 sum, difference, product or quotient, rounded once | none | none |
| `fsqrt.strict` | (F), F float | F | always | the IEEE 754 square root, rounded once | none | none |
| `ffma.strict` | (F, F, F), F float | F | always | a * b + c, rounded once | none | none |
| `fneg` | (F), F float | F | always | a with its sign bit flipped | none | none |
| `fabs` | (F), F float | F | always | a with its sign bit cleared | none | none |
| `fcopysign` | (F, F), F float | F | always | a's magnitude with b's sign bit | none | none |
| `fmin` `fmax` | (F, F), F float | F | always | the IEEE 754-2019 minimum or maximum: NaN when either operand is NaN, and -0 below +0 | none | none |
| `ffloor` `fceil` `ftrunc` `froundeven` | (F), F float | F | always | a rounded to an integral value of F toward -infinity, toward +infinity, toward zero, or to nearest with ties to even | none | none |
| `frem` | (F, F), F float | F | always | a - b * t, exactly, t being a / b truncated toward zero: the remainder with a's sign, not the IEEE 754 remainder | none | none |
| `feq` `flt` `fle` `fgt` `fge` | (F, F), F float | Bool | always | ordered: False() when either operand is NaN, and otherwise True() exactly when a = b, a < b, a <= b, a > b or a >= b | none | none |
| `fne` | (F, F), F float | Bool | always | unordered: the negation of `feq` at (a, b), so True() when either operand is NaN | none | none |
| `finf` `fnan` | (), written <F>, F float | F | always | positive infinity; the canonical quiet NaN, other NaN payloads being reached through `reinterpret` | none | none |
| `band` `bor` `bxor` | (Bool, Bool) | Bool | always | the conjunction, disjunction or exclusive disjunction of a and b | none | none |
| `bnot` | (Bool) | Bool | always | the negation of a | none | none |
| `cvt` | (Src), written <Src, Dst>: one numeric type twice | Dst | always | a's complete representation, a float's NaN payload, sign and zero sign included | when Dst is an integer type: r == a | `cvt.defined` |
| `cvt` | (Src), written <Src, Dst>: two distinct integer types | Dst | min(Dst) <= a <= max(Dst) | a's integer in Dst | r == a | `cvt.defined` |
| `cvt` | (Src), written <Src, Dst>: an integer type and a float type | Dst | a is exactly representable in Dst; derived when -2^p <= a <= 2^p, p being 24 for `f32` and 53 for `f64` | a's value, integer zero giving positive zero | none | `cvt.defined` |
| `cvt` | (Src), written <Src, Dst>: a float type and an integer type | Dst | a is finite and integral, and min(Dst) <= a <= max(Dst) | a's integer, either zero giving zero | none | `cvt.defined` |
| `cvt` | (Src), written <Src, Dst>: `f32` and `f64` | `f64` | always | a's value with its zero sign; an infinity with its sign; the canonical quiet NaN for a NaN | none | `cvt.defined` |
| `cvt` | (Src), written <Src, Dst>: `f64` and `f32` | `f32` | a is an infinity or a NaN, or its value is exactly representable in `f32` | a's value with its zero sign; an infinity with its sign; the canonical quiet NaN for a NaN | none | `cvt.defined` |
| `cvt.checked` | (Src), written <Src, Dst>: every pair of numeric types | Result<Dst, NarrowError> | always | Ok(value: z) when `cvt`'s Domain holds at a, z being `cvt`'s value there; otherwise Err(error: NarrowError()) | when Src and Dst are integer types, on the edge that selects Ok [STATE-2]: z == a | none |
| `cvt.defined` | (Src), written <Src, Dst>: every pair of numeric types | Bool | always | True() exactly when `cvt`'s Domain holds at a | none | none |
| `cvt.wrap` | (Src), written <Src, Dst>: every pair of integer types, the identities included | Dst | always | wrap_Dst(a) | none | none |
| `cvt.nearest` | (Src), written <Src, Dst>: a numeric type and a float type, the float identities included | Dst | always | `cvt`'s value at a where `cvt`'s Domain holds, and otherwise the rounding of a to Dst | none | none |
| `place_back`, called through its record [PRE-1] | (W, T), W left: the window w and the value v; W is `Slots<T, n>`, `Slots<T>`, `Ring<T, n>`, `Ring<T>` or `Paged<T>` | unit | len(w) < cap(w) | w' holds w's elements and then v, which fills the append slot | len(w') == len(w) + 1; cap(w') == cap(w); a ring's head(w') == head(w) | none |
| `take_back`, called through its record | (W), W left: the window w; W as for `place_back` | T | len(w) >= 1 | w[len(w) - 1], the element of the last filled slot, handed over; w' holds w[0..len(w) - 1) | len(w') + 1 == len(w); cap(w') == cap(w); a ring's head(w') == head(w) | none |
| `insert_at`, called through its record | (W, u64, T), W left: the window w, the index i and the value v; W is `Slots<T, n>`, `Slots<T>`, `Ring<T, n>` or `Ring<T>` | unit | i <= len(w) and len(w) < cap(w) | w' holds w[0..i), then v, then w[i..len(w)), the elements from index i on moving up one slot by one copy | len(w') == len(w) + 1; cap(w') == cap(w); a ring's head(w') == head(w) | none |
| `remove_at`, called through its record | (W, u64), W left: the window w and the index i; W as for `insert_at` | T | i < len(w) | w[i] handed over; w' holds w[0..i) and then w[i + 1..len(w)), the elements above index i moving down one slot by one copy | len(w') + 1 == len(w); cap(w') == cap(w); a ring's head(w') == head(w) | none |
| `append`, called through its record | (W, X), W and X left: the destination dst and the source src, of one element type; W and X each as for `insert_at` | unit | len(src) <= cap(dst) - len(dst) | dst' holds dst's elements and then src's, moved by one copy; src' holds none | len(dst') == len(dst) + len(src); len(src') == 0; each cap and each ring head unchanged | none |
| `split_off`, called through its record | (W, u64, X), W and X left: the source src, the index i and the destination dst; as for `append` | unit | i <= len(src) and len(src) - i <= cap(dst) - len(dst) | src' holds src[0..i); dst' holds dst's elements and then src[i..len(src)), moved by one copy | len(src') == i; len(dst') == len(dst) + len(src) - i; each cap and each ring head unchanged | none |
| `grow`, called through its record | (`Box<Slots<T>>`, u64), the box left: the cell's content w and the capacity c | unit | c >= cap(w) | w' holds w's elements in storage of capacity c, to which the cell's element storage is relocated once, possibly in place | cap(w') == c; len(w') == len(w) | none |
| `grow_paged`, called through its record | (`Box<Paged<T>>`, u64), the box left: the cell's content w and the capacity c | unit | c >= cap(w) | w' holds w's elements in the pages of capacity c [OP-13], placed as [OP-10] states | cap(w') == c; len(w') == len(w) | none |
| `place_front`, called through its record | (W, T), W left: the window w and the value v; W is `Ring<T, n>` or `Ring<T>` | unit | len(w) < cap(w) | w' holds v and then w's elements, head(w') being (head(w) + cap(w) - 1) mod cap(w), so that no element moves | len(w') == len(w) + 1; cap(w') == cap(w); 0 <= head(w') <= cap(w') | none |
| `take_front`, called through its record | (W), W left: the window w; W as for `place_front` | T | len(w) >= 1 | w[0] handed over; w' holds w[1..len(w)), head(w') being (head(w) + 1) mod cap(w), so that no element moves | len(w') + 1 == len(w); cap(w') == cap(w); 0 <= head(w') <= cap(w') | none |
| `clear`, called through its record | (W), W left: the window w; W as for `place_back`, the record's drop bound on its element type being judged by [PROV-6] | unit | always | each element of w consumed in ascending index order, each taking its release [PROV-6]; w' holds none and keeps w's storage, capacity, ring head and pages, allocating nothing [STOR-8] | len(w') == 0; cap(w') == cap(w); a ring's head(w') == head(w) | none |
| `free_empty`, called through its record | (W), W consumed: the window w; W is `Slots<T, n>`, `Slots<T>`, `Ring<T, n>`, `Ring<T>`, `Box<Slots<T>>`, `Box<Ring<T>>` or `Box<Paged<T>>`, w being a box's content | unit | len(w) == 0 | the window consumed and its storage released [STOR-3], a box's cell with it | none | none |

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

[OP-5] Every branch condition and contract predicate has exact own value mode and the Result type of the operation table's comparison rows [OP-17], and a branch condition that the derivation already decides is redundant.
No integer, other enum or implicit truthiness conversion is admitted [TYPE-4], and the implicit-read case is exclusive: a use of a reference binding where its referent's value is required is rejected by [TYPE-7], and this rule forms no candidate.
A branch condition is executed control flow [GRAM-6], while a contract predicate, an invariant relation and a certificate are erased proof syntax [REL-1, PRF-1]; the type judgment alone creates no runtime check or effect.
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
The overlap permission of an in-place update is judged by [PAR-2].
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
