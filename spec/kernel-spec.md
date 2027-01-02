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

[SAFE-2] Every fact the checker records at a program point of an accepted program holds at every arrival, at that point, of an execution that overlaps no members [PAR-1, PAR-2]: for every input of the execution and every host whose histories meet appendix B, each fact whose condition holds is true under the valuation [STATE-1] gives that arrival.
This theorem follows from the rules of chapters 2 to 13 taken together, on the condition of [SCOPE-3]; it adds no judgment of its own.
Rejection: none.

[SAFE-3] No execution of an accepted program has a race [EXEC-4], for every input of the execution and every host whose histories meet appendix B.
The order in which atomic statements take effect is an input of the execution [EXEC-7], so this theorem excludes data races and no other race condition.
This theorem follows from the rules of chapters 2 to 13 taken together, on the condition of [SCOPE-3]; it adds no judgment of its own.
Rejection: none.

[CAP-1] The kernel defines no writer-visible capability category and no concurrency permission beyond those its other rules give: the overlap relation [OWN-7] and the effect row [EFF-1] decide interference, the start of a context [WAIT-3] is its one concurrency construct, and the overlap permissions are [PAR-1, PAR-2]'s.
A shared object [SHARE-1] adds no overlap permission.
Rejection: none.

[ERR-4] An expected failure of the environment or of an input that an operation's contract represents is a value the operation delivers, and every other obligation attached to source execution, of a function, an operation's domain, a bound, a reference's validity [REF-2] or a separation at a call [EFF-5], is a source obligation whose failure is a rejection.
An obligation of the target stage [STOR-6] is no source obligation, and its failure is a target-layout failure [DIAG-1].
An operation's classification is fixed by its row of the operation table [OP-17] and the obligations attached to it, never by a call site.
Rejection: none.

[EFF-4] An execution ends by its own source only when the return of its entry [PROG-3] ends it as [EXEC-8] states or at a context's end event [HOST-2], and neither is taken because a proof or a check failed: accepted source has no writer-reachable abort, exception, unwinding edge or runtime proof fallback.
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
The store maps each place to the value it holds or to no value; a place exists while its root exists and every proper prefix of its path holds a value, and the places under a place are those its path is a proper prefix of.
A binding exists from the step that begins its activation to the step that ends it, which for the activation a started context or an overlapped member begins in is the join that waits for that strand, and every other root exists throughout.
The value of a reference variable is a path [REF-1], and in one execution a reference selects one target.
A handle is a value that names one object: a shared object, whose root is its state; a frozen object, whose root is its value; or a one-word cell.
The creation of an object is a step of its own: it makes an object distinct from every object that exists, moves the value it receives into the object's root, and gives one handle to the object; a share gives a further handle to the object its argument names.
A handle ends when it is consumed, by a close or by its release [EXEC-6]. An atomic statement counts as one handle of each object it names from the step that begins the statement until the step that completes it, and its completion ends those handles. The handles of one object end in one total order, an input of the execution [EXEC-7].
The end of the last handle of an object is followed by the object's end of life, a step of its own, which the strand whose step ended that last handle takes before its next step of a construct table row: when that last end is a close of a shared object, the close receives the state, which then belongs to its caller; otherwise the object's state or value is released once [EXEC-6].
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
A strand reaches a legal wait at each waiting host call, atomic statement and join it begins, also where that wait ends at once.
An overlapped member accesses, for each cell it accumulates [PAR-4], a copy of its own, a binding new to that member: for an operation accumulation the copy starts at the row's accumulation identity [OP-17] and the join combines the members' copies into the cell in member order; for a mark the copy records whether the member marked the cell, starting unmarked, and the join writes the mark to each cell some member marked and to no other.
For an operation accumulation into array elements, the join combines for each element only the copies to which a member contributed an accumulating write of that element, and reads and writes the destination element only where there is such a copy.
For progress, a step of an overlapped member is a step of the context within which it was started, and the join of an overlapped run is no wait of that context. While, at every point of the execution, the contexts that from that point never reach their completion or a legal wait are at most as many as the invocation's runtime driver count [PRE-2], each context that does not wait, or waits for a host outcome that has been produced or for a context that has completed, eventually takes its next step. While, in addition, every evaluation of an atomic statement's guard and every execution of its block [SHARE-2] ends in finitely many steps, each atomic statement that has begun, and that has no guard or whose guard is true in the states of the objects it names at every point from some point on, eventually takes effect.
No overlapped strand contains a waiting call [PAR-1, PAR-2], so an overlapped strand never waits for the host.
Rejection: none.

[EXEC-5] A step executes one row of the construct table [GRAM-13]: it reads the row's operands, makes the row's accesses in their order, computes the row's value or creates its identity, and moves control as the row states, and the value an operation computes is the result value of its row of the operation table [OP-17].
A step is defined exactly when the domain of its operation table row holds in the store before the step and each access the row makes has a place that exists [EXEC-2], that holds a value when the access is a read or a consumption, and whose root's kind admits that access [EXEC-2].
A release [EXEC-6] is defined exactly when the place it consumes holds a value, and the creation and the end of life of an object [EXEC-2] are defined whenever the step that causes them is.
Rejection: none.

[EXEC-6] A release of the value a place holds is a step that consumes the place [EXEC-3]: it releases each part the value owns, in the order of [STOR-3]'s walk, frees each allocation the value owns, and ends each handle the value is [EXEC-2]; a value whose type's release cell does no work [TYPE-12] is consumed with no other effect.
Where a program's releases are and on which edges they execute is [STOR-3] and [LIV-1]'s, and no release executes code a program wrote.
Rejection: none.

[EXEC-7] The inputs of an execution are exactly: the outcome the host produces for each host call [HOST-2]; which of several outstanding host operations has its outcome produced first, and how the host effects of different strands interleave; the one total order of shared effects [SHARE-3]; the order in which the handles of each object end [EXEC-2]; which of several ends of the execution executes first [EXEC-8]; and each value or order a row of the operation table or a declaration of appendix A or B states to be an input of the execution.
Each order among these inputs is the order in which an execution's effects of that kind take place, read from that execution: a list that no execution of the program, with the other inputs, takes those effects in is the order of no execution, and no strand waits for its place in such a list, a strand waiting only as [WAIT-2] states.
The interleaving of steps that are neither host effects nor shared effects is not an input, and where a strand executes, and whether two strands execute at the same time, are not observable.
The observable behavior of an execution is its external history of host execution events [HOST-2] and the way it ends [EXEC-8].
An implementation may execute a program in any way whose observable behavior is that of an execution this specification gives the program under some inputs that this chapter admits.
Of a program no execution of which has a race [EXEC-4] or a stuck strand [EXEC-8], two executions that receive the same inputs in the same order and meet no resource exhaustion [SCOPE-3] have the same observable behavior and execute every context alike: the steps of each context in one are a prefix of its steps in the other, and the same where the context completed in both.
Rejection: none.

[EXEC-8] A strand that has not completed and takes no further step is in exactly one of four stops: it waits legally [WAIT-2]; it has met resource exhaustion [SCOPE-3]; its execution has ended; or it is stuck, which is every other case, its next step not being defined [EXEC-5].
An execution ends when its entry's return reaches the function's return sink, after the joins and releases that return owes [PROG-3, GRAM-13, WAIT-3], at a context's end event or at the host's termination of it [HOST-2], with the status the end carries, which the build reports as it reports a status the entry returns. When several contexts end the execution, the first end to execute ends it.
When a step of one strand meets resource exhaustion, every strand of the execution that has not completed meets it with that step.
Once an execution has ended or met resource exhaustion, no strand takes a step, so no join, release or other scope exit executes, every host operation whose outcome was produced keeps the effect it took, and an outstanding host operation has taken effect wholly, in part or not at all.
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

[FORM-1] Each semantic construct has exactly one spelling and each source has exactly one legal byte sequence, its canonical rendering [FORM-2]; a byte or a construct that no rule of this document forms is unknown, and a source holds none.
Non-canonical input is rejected; acceptance never formats input on the writer's behalf [BUILD-1].
Unknown constructs are rejected (conservative extension). Raw lexical scanning [FORM-3] finds an unknown byte outside a quoted candidate: an ASCII byte that can begin no token form, spanning that byte, or a valid non-ASCII scalar, spanning its complete UTF-8 encoding.
Grammar derivation finds an unknown construct at a no-row frontier [GRAM-1] at the entry of the item repetition of a source, of a statement repetition or a statement, or of one of the three repeated clause entries of a contract block: an IDENT-headed lookahead that no recognition row of a construct accepts, spanning that first IDENT token. A lookahead that selects a defined construct is not unknown.
Its unknown byte or scalar is judged in segment judgment's lexical formation step, and its unknown construct in the segment derivation step and in the complete derivation stage [DIAG-4].
Rejection: [FORM-1] at the bytes, the unknown byte, scalar or first IDENT token, payload its spelling.

[FORM-2] The bytes of each source record and graph record equal the canonical rendering of its derivation forest byte for byte.
Once every source has passed raw lexical formation and the complete compilation unit has one derivation, each source owns one ordered derivation forest: exactly the top-level `item` subtrees under the single compilation-unit `program` root whose terminals belong to that source, in source-local item order. A source forest is not a second `program` node, and a source with no items owns an empty forest. A graph record's forest is its `package_decl`, `module_row` and `entry_decl` subtrees under its `graph_file` root [MOD-1].
A source with no complete derivation is rejected by its owning lexical or grammar rule before this comparison, and no tree or forest is fabricated.
Outside terminal interiors, lines end only with LF and the formatting bytes are only ASCII space and LF: there is no CR, tab, trailing horizontal whitespace, leading blank line, or blank line inside a top-level item. A nonempty source has exactly one empty line between consecutive top-level items and no trailing blank line, and its final nonempty line ends with exactly one LF; a run of consecutive items whose layout row says so stands on consecutive lines with no empty line between them. A source with zero items is exactly one LF. Terminal interiors keep their exact bytes and are judged by their owning lexical rule.
Every nonempty line begins with exactly two ASCII spaces for each enclosing brace block, and a closing brace renders after the depth is reduced for the block it closes, so an arm header is one level inside its match and the arm's statements are two.
Each production renders by its row of the layout table below. A *line* production renders completely on one line, its final semicolon included. A *block* production renders its introducer through `{` on one line, its children on following lines at depth plus one, and `}` on its own line at the original depth; an empty block still has an opening line and a closing-brace line. A production without a row introduces no line boundary of its own: its terminals stay on the current line unless a descendant's row introduces one. No other LF or blank line is emitted.
Between two consecutive terminals on one line the gap is zero bytes when the left terminal is in the left-attachment set or the right terminal is in the right-attachment set, and exactly one ASCII space otherwise, except where a row's Spacing cell states the gap.

| Production or token | Line | Spacing |
| --- | --- | --- |
| `field`, `type_invariant`, `variant`, `fn_bind`, `const_decl`, `heap_decl`, `doc`, `contract_define`, `requires_clause`, `ensures_clause`, `set_stmt`, `expr_stmt`, `return_stmt`, `proof_use`, `break_stmt`, `continue_stmt`, `give_stmt` | line | generic |
| `alias_decl`; `package_decl` and `module_row` of a graph record | line; a run of consecutive ones of one kind stands on consecutive lines with no empty line between them [MOD-1, MOD-4, MOD-11] | generic |
| `let_stmt` whose right side is `ordinary_let_rhs` or `propagate_let_rhs`, or whose binder is a parenthesized list or a struct destructuring | line | generic |
| `let_stmt` whose right side is `value_match` or `value_if` | its complete let prefix and the introducer of the value form through `{` on one line, then the value form's rendering | generic |
| `struct_decl`, `enum_decl`, `interface_decl`, `binding_decl`, the body of `fn_decl`, `contract_block`, `match_stmt`, `value_match`, `arm`, `atomic_stmt` | block | generic |
| `if_stmt`, `value_if` | the introducer through the then-block `{` on one line; then-children at depth plus one; an else renders as the join line `} else {` at the original depth, and a chained else-if as the join line `} else if` through that conditional's `{` at the original depth, never as a nested introducer line; else-children at depth plus one; the final `}` on its own line at the original depth; there is no one-line form | generic |
| `fn_decl` without `contract_block` | its complete header through the body `{` on one line, then block | generic |
| `fn_decl` with `contract_block` | its header through `contract {` on one line; the contract block; its close and the body open as the single line `} {`; the body children and closing brace | generic |
| `fn_decl` of an interface record, without a body [MOD-7] | its complete header and its final `;` or its `doc` entry on one line; with a `contract_block`, that `;` or `doc` entry follows the block's closing `}` on its line, as `} doc "Appends one job.";` | generic |
| `fn_sig` | its signature inline; its optional `contract_block` as a block; in an interface body each member starts a new line and the following `;` attaches to the signature or to its contract's closing brace; in a `gparam` the signature stays in the surrounding generic header and no member semicolon is inserted | as `fn_decl`, with one space after `->` before a result list |
| `invariant_stmt` ending in `;`, `entry_decl` ending in `;` | line | generic |
| `invariant_stmt` with a proof block | its introducer through `{` on one line, each `proof_use` on a following line at depth plus one, `}` on its own line at the original depth | generic |
| `entry_decl` with a requirement block | its introducer through `{` on one line, `no_heap;` on a following line at depth plus one, `}` on its own line at the original depth | generic |
| `for_stmt` with no `header_invariant` and no `apart_clause` | its whole header, from `for` through `) {`, on one line, as `for (i in 0_u64..count) {`; then block | one space before its `(`, overriding the right attachment of `(` |
| `for_stmt` with a `header_invariant` or an `apart_clause` | `for`, its optional label and `(` on one line; its `for_binding`, every `header_invariant` and its `apart_clause` each on a following line at depth plus one, with a comma after every item but the last; `) {` on one line at the original depth; then block | one space before its `(` |
| `apart_clause` | `apart(i, j) {` on its line, each `proof_use` on a following line at depth plus two, and `}` on its own line at depth plus one, also when it holds no `proof_use` | generic |
| `loop_stmt` without an invariant header | the introducer `loop`, its optional label and `{` on one line; then block | generic |
| `loop_stmt` with an invariant header | `loop`, its optional label and `(` on one line; every `header_invariant` on a following line at depth plus one, with a comma after every item but the last; `) {` on one line at the original depth; then block | one space before its `(` |
| the left-attachment set: `(`, `[`, `<`, `&`, `.`, `..`, `::` | — | no space after the token: `fn f()`, `p[i]`, `lower..upper`, `&p`, `&p^.f`, `&r[i]`, `&r[lo..hi]`, `n.left.Some.value`, `r.len`, `r.next`, `p^.len`, and a reference mode `&u8` or `&Slots<Int, N>` |
| the right-attachment set: `)`, `]`, `>`, `,`, `;`, `.`, `:`, `(`, `<`, `[`, `..`, `::`, `^` | — | no space before the token: `fn f<T>()`; `](`, `>(` and `::<` attached; commas and colons attached to their left operand with one space before the following element, as `Result<i32, Overflow>`, `f(x: a, y: b)`, `cvt::<u8, u32>(w)`, `[10_u8, 20_u8]`, `part[k]` and `part: &[Int]` |
| `<` and `>` selected by `compare_op` | — | a member of neither set: `a < b` and `a <= b`, while a type-argument list is `f::<T>(x)` |
| the `:` between a `binding_decl` name and its interface application | — | a member of neither set: `binding SeedKey : Key<u64, Seed>`; parameter, field and bound colons keep the right attachment |
| the `(` of a `fn_decl` or `fn_sig` result list | — | one space after `->`: `-> (kept: u64, spare: u64)` |
| the `(` of a destructuring `let_stmt` binder list | — | one space after `let`: `let (kept, spare) = split(taken: move run);` |
| the `(` of a `proof_use` comparison | — | one space before it: `use (a <= b);` and `use n times (a <= b);`; the comparison's own parentheses keep the generic attachment |
| the `..` rest marker of a struct destructuring | — | one space after the preceding `,`: `let Conn(f: fh, ..) = move c;`, and with no bound field `let Conn(..) = move c;` |
| the `[` of a `module_row` list | — | one space after the `:`: `pkg::runtime: [pkg::data, pkg::queue];` |
| `move` | — | generic, so one space after it: `move b^` and `move p` |

A source-local trivia gap is the complete interval between two adjacent terminal leaves after their terminal bytes are excluded, between source start and the first terminal, or between the last terminal and source end; it holds every intervening trivia item and may be zero-width, and a source with no terminal leaf is its single gap. The rendering defines the required bytes of each gap. The first differing gap is selected by the first byte offset at which the source and its complete forest rendering differ, the end of either byte sequence counting as a boundary; because terminal bytes have already passed lexical formation, terminal membership and grammar derivation, that offset selects exactly one gap. Its location is the bytes of that gap: the complete actual gap interval, or the zero-width terminal boundary when required trivia is missing [DIAG-1]. No renderer-authored owner, parser stack position or implementation emission order takes part in this choice.
This rule is judged in the canonical rendering stage [DIAG-4].
Rejection: [FORM-2] at the bytes, the first differing gap, payload the bytes the rendering requires there.

[FORM-3] Every token of a source has one raw shape and satisfies at least one terminal predicate of the grammar, and a name occupies only a slot whose name class its shape and bytes satisfy.
The name classes are: IDENT `[a-z][a-z0-9_]*`, excluding every lowercase spelling that an exact fixed atom of the complete grammar [GRAM-1] produces; TYPEID `[A-Z][A-Za-z0-9]*`; LABEL `@[a-z][a-z0-9_]*`; and OPNAME `[a-z][a-z0-9_]*\.(wrap|defined|checked|sat|strict|nearest)`, one token whose base has the raw lowercase-word shape and whose mode suffix is a closed word set, so an OPNAME never maximal-munches a field place `p.field`: the six suffix words are reserved from field binding [OP-17, GRAM-5], as in `ineg.checked`.
Raw lexical formation partitions each diagnostic segment [GRAM-2] independently into tokens and trivia, without normalization, decoding a value, or consulting grammar position, name lookup, the operation table or another segment. Scanning is quote-aware: at each cursor, after [FORM-8]'s judgment of the byte there, it takes exactly the maximal form of the following table whose start the bytes at the cursor match, and every token and trivia item lies inside its segment.

| Production or token | Starts with | Continues through |
| --- | --- | --- |
| trivia | one or more ASCII spaces, or one LF | the space run forms one trivia item; an LF forms one |
| lower word | `[a-z]` | the maximal `[a-z0-9_]*`; when that complete base is followed immediately by `.` and exactly one of `wrap`, `defined`, `checked`, `sat`, `strict` or `nearest`, not followed by an ASCII letter, ASCII digit or `_`, the base, dot and suffix instead form one operation-name token; otherwise the word ends before the dot |
| upper word | `[A-Z]` | the maximal `[A-Za-z0-9]*` |
| label form | `@` followed by `[a-z]` | the maximal `[a-z0-9_]*` |
| numeric form | a decimal digit, or `-` immediately followed by one | the maximal run of ASCII letters, ASCII digits, `_` and `.`, plus a `+` or `-` only right after `e` or `E`; when the next two bytes are `..` it ends before the first dot, and a single dot keeps the maximal rule; broad candidates such as `1e+`, `1.00_f64` and `1.0E2_f64` stay one token, whose membership and canonical form [FORM-5] and [FORM-7] decide without rescanning or splitting it |
| operator form | `+`, `*`, `/` or `%`, or a `-` followed by neither a decimal digit (a numeric form) nor `>` (the `->` compound) | the maximal `[a-z]*` |
| character form | `'` | the first unescaped `'`, then the maximal `[A-Za-z0-9_]*`; candidates such as `'ab'_i32` and `'\u{41}'_u8` stay one token |
| STRING form | `"` | the first unescaped `"` |
| quoted interior, of either quoted form | the byte after the opening quote | raw bytes `0x20` through `0x7e` other than `\` and the form's own quote, or two-byte escapes, `\` followed by `\`, `n`, `t`, `r`, `u` or the form's own quote; an escape consumes its backslash and follower together, the bytes that complete a `\u{H}` escape are ordinary interior bytes whose shape [FORM-5] decides, and `//` and `/*` are ordinary interior bytes |
| compound punctuation: `->`, `=>`, `..`, `==`, `!=`, `<=`, `>=`, `::` | its first byte with its second adjacent | both bytes; `!` occurs in no other token |
| punctuation: `(`, `)`, `{`, `}`, `[`, `]`, `<`, `>`, `,`, `:`, `;`, `.`, `=`, `&`, `^` | the byte | the byte alone |

Raw formation gives every token exactly one context-free shape kind: lower word, upper word, label form, operation-name form, operator form, numeric form, character form, STRING form or one exact punctuation form. A byte sequence that takes none of these forms is a raw lexical defect, the first at its cursor: [FORM-8]'s byte, a comment prefix [FORM-4], a quoted-interior defect [FORM-5], a byte that begins no form, a `!` not immediately followed by `=` among them [FORM-1], or a `@` not followed by `[a-z]`, which spans only the sigil and is this rule's.
Terminal membership then visits every formed token in source-ordinal and token order and, for each token independently and without consulting grammar position, name lookup, the operation table or another token, evaluates every exact fixed-terminal and external-terminal predicate of the complete grammar and keeps every match; it never selects one preferred predicate and never tests only the predicates expected at a parser position. A token with no match is rejected by the rule that owns its spelling: this rule for a word, label or punctuation spelling, [FORM-5] for a numeric or character spelling, and [GRAM-1] for an operator-form spelling.
At a no-row frontier of grammar derivation [GRAM-1], two name-slot conditions are this rule's:
- When the boundary token is one of four consecutive actual tokens `IDENT "." IDENT ("("|"::")`, that dotted call-or-targs spelling is refused, spanning the first IDENT through the second: an admitted suffix would already be one OPNAME token, while a field place cannot be called or given type arguments. This window may include tokens already recognized; it performs no operation-table or name lookup, consumes nothing, and does not enlarge recognition's two-token lookahead.
- When the boundary token has the raw shape an expected external predicate admits before that predicate's explicit spelling restrictions and fails only those restrictions, as an exact fixed lowercase grammar word in an IDENT slot does, the rejection is the owner's of that predicate: this rule's for a name predicate, and [FORM-5]'s for a numeric form missing its membership; when several predicates qualify, their owners rank by first rule occurrence in this document. A boundary-name candidate is one of IDENT, TYPEID, LABEL or OPNAME that the boundary token satisfies while a different one of the four is expected. A transparent mandatory-name path begins at a position-m predicate occurrence in one of the frontier's maximal-prefix rows, using its source-EBNF provenance and never restarting at the failed decision's head, and ends at a boundary-name candidate that is its first nonnullable unconsumed terminal; it may traverse a group, a sequence whose preceding children are completely matched, or a production reference whose expansion before that terminal holds no source `|` decision. At a `?`, `*` or `+` continuation it examines the consuming and the exit or caller-continuation directions recursively, and the nullable decision is transparent only when no direction's first nonnullable unconsumed predicate accepts the boundary token; every direction that reaches a candidate contributes a path, one that reaches a different nonmatching predicate contributes none, and a path stops at a source `|` or at a nonnullable terminal before its candidate. A name-slot mismatch exists when at least one transparent path exists and every transparent path ends in the same name predicate. So traversal reaches a direct name, a name inside a consuming list arm, or a name after skipped nullable prefixes such as `doc?`, and never tunnels through a structural choice such as `item`, `stmt`, `expr`, `atom`, `callee`, `pbase`, `targ`, the contract clause entries or `atom_list | fieldinit_list`.
Its raw formation is judged in segment judgment's lexical formation step, its terminal predicates in the terminal membership step, and its name-slot conditions in the segment derivation step and in the complete derivation stage [DIAG-4].
Rejection: [FORM-3] at the bytes, the token, sigil or dotted spelling the condition selects, payload its spelling and the expected class or terminals.

[FORM-4] A source holds no comment: outside a quoted candidate, no `//` or `/*` begins at a cursor of raw lexical scanning [FORM-3].
Documentation is the `doc` field of a declaration [GRAM-2]. Source coordinates and diagnostic derivations live in toolchain records.
This rule is judged in segment judgment's lexical formation step [DIAG-4].
Rejection: [FORM-4] at the bytes, the two bytes of the prefix, payload the prefix.

[FORM-5] Every literal has one of the following shapes, with a suffix that its row of the literal table admits.
An integer is `-?[0-9]+_TYPE`, decimal only, with a mandatory suffix; which signs and values are legal for TYPE is [FORM-7]'s.
A finite float is `-?(0|[1-9][0-9]*)\.[0-9]+(e-?(0|[1-9][0-9]*))?_TYPE`: positive exponents carry no sign, negative exponents carry one `-`, and only the integer and exponent components have the stated no-leading-zero form. Let C be the nonnegative integer formed by concatenating the integer and fraction digits, F the number of fraction digits, and E the signed integer formed by the exponent digits and their optional `-`, zero when the exponent is absent; `e-0` also gives E zero. A matching decimal whose C is zero denotes signed zero: a leading `-` selects negative zero and its absence positive zero, independently of E. Every other matching decimal denotes the exact nonzero rational whose magnitude is C × 10^(E − F), with the leading sign applied. The candidates for one finite bit pattern of TYPE are every matching decimal that rounds from its signed zero or exact rational to that bit pattern under IEEE 754 round-to-nearest, ties-to-even, and whose integer component is one nonzero digit when it has an exponent; its canonical spelling is the candidate with the fewest ASCII bytes before `_TYPE`, a tie resolved by the lexicographically least unsigned ASCII bytes. This selection is total, host-independent and unique; in particular `0.0` and `-0.0` stay distinct.
A text item is one raw ASCII-printable byte in U+0020..U+007E other than `\` and the quote that delimits its literal, or one escape: `\\`, that quote preceded by `\`, `\n`, `\t`, `\r`, or `\u{H}` with H one or more lowercase hexadecimal digits `[0-9a-f]`; no other byte is admitted. A raw byte denotes its own scalar value, `\\` U+005C, the quote escape its quote, `\n` U+000A, `\t` U+0009, `\r` U+000D, and `\u{H}` the value of H read in base 16; [FORM-7] gives each value its one spelling.
A character literal `'C'_TYPE` is exactly one text item C delimited by `'` with a mandatory suffix; it is an integer literal of TYPE spelled as a character, whose value is C's scalar value.
The unit literal is the fixed atom of its row of the literal table, with no suffix; it is a member of `literal` and denotes the unit type's sole value [FORM-6].
STRING `"..."` is a sequence of zero or more text items delimited by `"`, denoting the sequence of their scalar values; it is written in a `doc` entry [GRAM-2], as a `cvalue` [CONST-2] and as a package location [MOD-11], and is not a member of `literal`, so no expression contains one.
The generic numeric literals `0_T` and `1_T` are admitted where T is a generic parameter bounded by a numeric bound [FN-2], and denote T's additive and multiplicative identity; a concrete type writes its own suffix, so there is no second spelling.
NaN and the infinities are not literals; they are nullary operations of the operation table [OP-17].

| Production or token | Suffixes | Denotes |
| --- | --- | --- |
| integer literal | `i8`, `i16`, `i32`, `i64`, `u8`, `u16`, `u32`, `u64` | the integer of that type, as `42_i32` and `-2147483648_i32` |
| float literal | `f32`, IEEE 754 binary32; `f64`, IEEE 754 binary64 | as `1.5_f64` and `6.022e23_f64` |
| character literal | `u8`, whose value is at most 0x7F, so a `u8` character is always ASCII; `u32`, whose value is any Unicode scalar value | as `'a'_u8`, `'\n'_u8`, `'\''_u8` and `'\u{e9}'_u32` |
| `0_T`, `1_T` | a parameter T bounded by a numeric bound | the identities of T |
| `unit` | none: the fixed atom alone | the sole value of the unit type |

Inside a quoted candidate, raw lexical scanning [FORM-3] finds these defects: a final backslash, spanning it; a backslash followed by an ASCII byte other than `\`, `n`, `t`, `r`, `u` or the candidate's own quote, spanning both bytes; a backslash followed by a valid non-ASCII scalar, spanning the backslash and that scalar's encoding; a raw ASCII byte outside the admitted interior set, spanning that byte; a valid non-ASCII scalar at any other cursor, spanning its complete encoding; and, when no earlier defect applies and no unescaped closing quote occurs, the unterminated candidate, spanning its opening quote through the end of its segment. A numeric or character token whose bytes match no literal shape is rejected by terminal membership [FORM-3], spanning the token.
Its defects inside a quoted candidate are judged in segment judgment's lexical formation step, its literal shapes in the terminal membership step, and its literal predicate at a no-row frontier in the segment derivation step and in the complete derivation stage [DIAG-4].
Rejection: [FORM-5] at the bytes the condition selects, payload the spelling.

[FORM-6] A fixed atom that two productions admit means, at each occurrence, what the production that derives it there gives it; the productions are disjoint, so this resolution is production-local and never contextual.
So one lowercase spelling names a primitive type in a type position and that type's sole value in an expression position, following the primitive-type convention [TYPE-1] and the one-spelling convention [FORM-1].
Rejection: none.

[FORM-7] Every literal denotes a value of its stated type in that value's one spelling.
A decimal integer literal `-?d_T` is legal where its signed value lies in the closed range of T (signed `[-2^(K-1), 2^(K-1)-1]`, unsigned `[0, 2^K-1]`) and it has no leading zeros: the single digit `0` is its own form, a leading `-` is legal for a signed T, and `-0` is written `0`.
A float literal is legal only when it has the canonical spelling [FORM-5] selects and denotes a finite value of its stated type.
A text item [FORM-5] is legal only when it denotes a Unicode scalar value, at most 0x10FFFF and outside the surrogates 0xD800..0xDFFF, in that value's one spelling: the raw byte for U+0020..U+007E other than `\` and the delimiting quote; `\\`, the quote escape, `\n`, `\t` and `\r` for U+005C, the quote, U+000A, U+0009 and U+000D; and `\u{H}` with no leading zeros, the single digit `0` being its own form, for every other value.
A character literal's value lies within the bound that its suffix's row of the literal table [FORM-5] states.
These are judged at check time [SCOPE-2], and a literal never denotes a wrapped, truncated, saturated or undefined value.
This rule is judged in segment judgment's terminal membership step [DIAG-4].
Rejection: [FORM-7] at the bytes, the literal token, payload its spelling and its value.

[FORM-8] Every source record and graph record is a sequence of complete well-formed UTF-8 encodings of Unicode scalar values, and outside a quoted candidate it holds no byte in `0x00..0x1f` other than LF and no byte `0x7f`.
Raw lexical scanning [FORM-3] judges this first at each cursor. Inside or outside a quoted candidate, a byte sequence at the cursor that does not begin one complete well-formed UTF-8 encoding is the defect, spanning its first byte; at a backslash's follower the same holds for the follower's first byte. Outside a quoted candidate, a control byte as above is the defect, spanning that byte.
This rule is judged in segment judgment's lexical formation step [DIAG-4].
Rejection: [FORM-8] at the bytes, the one offending byte, payload its value.

## 4. Grammar and the construct table

This chapter owns the grammar, whose productions of relations belong to chapter 10, and the construct table: one row for each kind of statement and expression, stating what the construct reads, the value it computes or the identity it creates, its accesses and what each contributes to the declared effect, to the interference of a call's arguments and to the footprint of parallel overlap, where control goes and the obligations it owes.

### Grammar

[GRAM-1] The grammar is the productions of every `wf-ebnf` fence of this document taken together, and it is deterministic and unambiguous: every choice, optional and repetition decision has pairwise-disjoint strong-LL(2) `SELECT_2` languages, so a parser selects exactly one arm with at most two tokens.
In source EBNF each quoted fixed atom denotes the unique sequence of raw formed tokens [FORM-3] whose concatenated bytes equal it: in particular `"->"`, `"=>"`, `".."`, `"=="`, `"!="`, `"<="`, `">="` and `"::"` each denote one compound punctuation token, and `"&"` denotes one exact punctuation token, which carries no mode, permission or other follower word. The quoted `"[0-9]+"` occurrences in the `const` production [CONST-1] are the grammar's sole pattern predicate: each denotes one numeric-form token whose complete bytes match `[0-9]+`, and none is a fixed atom. `SELECT_2` and the two-token bound count the expanded raw formed tokens, not quoted-atom occurrences. An external terminal denotes one predicate over one formed token.
A grammar terminal is therefore a predicate over a token's shape kind and exact bytes, not a priority-selected replacement token kind. Exact-spelling and union predicates may overlap only where they do not compete at one grammar decision, so such an overlap creates no ambiguous parse and no decision uses predicate priority to hide an overlap; two arms that both match are a defect of this document, not a precedence rule.
Every production maps 1:1 to one source-tree node kind. `infix_tail` maps to the infix node kind: a selected tail forms one infix node spanning the complete `expr`, the atom and the tail, so the mapping holds for the factored recognition, and its operator child is one `infix_op` or `compare_op` node. The only abbreviation expansion is [FN-3]'s hygienic expansion of interface and binding groups before semantic instantiation and IR; every expanded declaration and use keeps its written source node and member position.
Every production and external terminal predicate is owned by the numbered rule that contains its unique definition. A source-EBNF decision is a `|`, `?`, `*`, or the continuation decision of `+`; its stable identity is the zero-based ordinal of its production by first definition in this document followed by the zero-based EBNF child-index path from that production's root. Its arms keep source order, a consuming arm before an exit arm. The strong-LL(2) analysis supplies every arm's recognition `SELECT_2` rows, and recognition selects an arm only when one of its rows matches both positions.
For diagnostics, an arm's contextual rows are the two-terminal prefixes of that arm followed by the pending continuation of the actual production instances at the frontier: the remaining sequence children and repetition continuations at each enclosing EBNF occurrence, then the continuation of each actual caller instance out to the segment's start production, each completed continuation padded with `SOURCE_END`. Every predicate in a contextual row keeps its source-EBNF provenance and whether it came from inside the arm or from its continuation, and lookahead is padded to two positions with `SOURCE_END`.
Where no recognition row matches, an arm's score is the greatest proper-prefix length, zero or one, by which one of its contextual rows accepts the actual two-position lookahead. With m the greatest score at that frontier, the failure boundary is the actual lookahead token at position m, or the zero-width segment-end coordinate when that position is `SOURCE_END`; the maximal-prefix rows are the rows that score m; and the expected terminals are the distinct predicates at position m in those rows, ordered by their first terminal occurrence in the grammar, written terminals before `SOURCE_END`. A direct terminal mismatch is the same calculation with one row and a singleton expected set.
At every no-row frontier, before traversal descends, these attribution conditions are tested in order, and the first that holds stops traversal: the dotted call-or-targs spelling [FORM-3]; the forbidden call or nested-infix start [GRAM-9] and the qualified path that continues no call [MOD-13]; the name-slot mismatch [FORM-3]; the unknown construct [FORM-1]; and the leftover token [GRAM-2]. Each keeps the frontier's expected terminals and failure boundary unless its rule names a replacement.
Where none holds and exactly one arm scores strictly more than every other, traversal descends into that arm only when every next expected predicate in its maximal-prefix rows came from inside the arm rather than from its caller continuation; otherwise the frontier is the stopping point, and a tie is never guessed. Traversal follows the same source EBNF, keeps the actual caller continuation and repeats this procedure; it cannot cross from a completed arm into its continuation, make a failed row valid, insert, delete, recover or skip a token, or create a derivation or node. It runs only after recognition has failed, and reaching a successful end instead of a stopping point is a compiler-invariant failure.
At a stopping decision, the derivation fails with the rejection of the rule that owns the production containing that decision; a direct terminal mismatch fails with the rejection of the rule that owns its containing production. A recursive-descent or table-driven implementation reports the result of this same machine.
An operator-form token [FORM-3] whose suffix is neither empty nor one of `wrap`, `defined`, `checked` and `sat` of the closed `infix_op` list matches no terminal predicate.
This rule is judged in segment judgment's lexical formation and terminal membership steps [DIAG-4].
Rejection: [GRAM-1] at the bytes, the operator-form token, payload its spelling.

[GRAM-2] Every source record derives `program` and every graph record derives `graph_file` by the productions below; each diagnostic segment of a source record derives `program`, and each one of a graph record derives `graph_segment`.

```wf-ebnf GRAM-2
program      := item*
item         := alias_decl
              | "public" ( fn_decl | struct_decl | enum_decl | interface_decl | binding_decl
              | const_decl )
              | fn_decl | struct_decl | enum_decl | interface_decl | binding_decl | const_decl
              | heap_decl
alias_decl   := "alias" (IDENT | TYPEID) "=" ("pkg" | "std" | IDENT) ("::" (IDENT | TYPEID))* ";"
heap_decl    := "program" "no_heap" ";"
struct_decl  := "opaque"? ("nocopy" | "nodrop")? "struct" TYPEID generics? "{" doc? field*
                type_invariant* "}"
field        := "public"? "readonly"? IDENT ":" type ";"
enum_decl    := ("nocopy" | "nodrop")? "enum" TYPEID generics? "{" doc? variant* "}"
variant      := TYPEID "(" vfield_list? ")" ";"
vfield_list  := vfield ("," vfield)*
vfield       := "public"? IDENT ":" type
fn_decl      := "fn" IDENT generics? "(" param_list? ")"
                "->" ( result_binding | "(" result_binding ("," result_binding)+ ")" )
                effects ("waits" | "repeatable")? contract_block? ( ";" | doc | "{" doc? stmt* "}" )
result_binding:= IDENT ":" rtype
interface_decl  := "interface" TYPEID generics? "{" doc? (fn_sig ";")* "}"
binding_decl  := "binding" TYPEID ":" (pack_use | type_path targs?) "{" doc? fn_bind* "}"
fn_sig       := "fn" IDENT "(" param_list? ")"
                "->" (result_binding | "(" result_binding ("," result_binding)+ ")")
                effects ("waits" | "repeatable")? contract_block?
pack_use     := TYPEID targs?
function_arg := "fn" callee ("::" targs)?
const_decl   := "const" IDENT ":" type "=" cvalue ";"
fn_bind      := IDENT "=" callee ("::" targs)? ";"
doc          := "doc" STRING ";"
generics     := "<" gparam ("," gparam)* ">"
gparam       := TYPEID (":" (TYPEID | capability_bound))?
              | "const" IDENT ":" type | fn_sig | "interface" (pack_use | type_path targs?)
capability_bound:= "copy" | "drop"
param_list   := param ("," param)*
param        := IDENT ":" (type | "&" (type | "[" type "]"))
graph_file   := package_decl* module_row+ entry_decl*
graph_segment:= (package_decl | module_row | entry_decl)*
package_decl := "package" IDENT "=" STRING ";"
module_row   := module_path ":" "[" (module_path ("," module_path)*)? "]" ";"
module_path  := ("pkg" | "std" | IDENT) ("::" IDENT)*
entry_decl   := "entry" IDENT "=" module_path (";" | "{" "no_heap" ";" "}")
```

`contract_block`, `type_invariant` and the productions under them are chapter 10's; `effects` is the row grammar [EFF-1], and `cvalue` and `const` are [CONST-2]'s and [CONST-1]'s.
Diagnostic segments partition each source record [PROG-2, MOD-2] and each graph record [MOD-1] by their raw bytes; prelude records follow [PRE-1]. A line begins at byte offset zero or immediately after LF. A declaration start is a line whose column-zero maximal lower word is a fixed terminal in the FIRST set of `item`, and a graph-record start is a line whose column-zero maximal lower word satisfies a first-terminal predicate of `package_decl`, `module_row` or `entry_decl`; the maximal lower word is the complete `[a-z][a-z0-9_]*` byte sequence at that position, ending at the next byte outside that set or at source end. A source record's segment boundaries are source start, each declaration start and source end, and a graph record's are source start, each graph-record start and source end; each distinct pair of adjacent boundaries delimits one segment, an empty source has one empty segment, and so bytes before the first start form a segment of their own. The end of a segment acts as `SOURCE_END` within it, with the zero-width coordinate at its source-local ending offset.
At the item repetition of `program`, after any complete item prefix, an actual first token that matches no consuming `item` row is a leftover token, whose expected terminals are only `SOURCE_END`.
This rule is judged in segment judgment's segment derivation step and in the complete derivation stage [DIAG-4].
Rejection: [GRAM-2] at the bytes, the failure boundary [GRAM-1], payload the expected terminals.

[GRAM-3] Every type, type path, result type and type argument derives by the productions below.

```wf-ebnf GRAM-3
type   := "i8"|"i16"|"i32"|"i64"|"u8"|"u16"|"u32"|"u64"|"f32"|"f64"|"unit"
        | TYPEID targs? | type_path targs?
type_path := ("pkg" | "std" | IDENT) "::" (IDENT "::")* TYPEID
rtype  := type
targs  := "<" targ ("," targ)* ">"
targ   := type | const | function_arg
```

A parameter written `name: T` has value mode; `name: &T`, `name: &[T]` and the reference kinds written through the `"&" type` alternative are the reference kinds of [TYPE-8, REF-1, REF-4], whose admission is [TYPE-8]'s, so no reference kind adds a type or a terminal.
Results follow [FN-1]'s value-only rule. In these rules `own T` denotes a semantic mode and type pair, not a source annotation; `own` is an ordinary IDENT [FORM-3].
This rule is judged in segment judgment's segment derivation step and in the complete derivation stage [DIAG-4].
Rejection: [GRAM-3] at the bytes, the failure boundary [GRAM-1], payload the expected terminals.

[GRAM-4] Every statement derives by the productions below.

```wf-ebnf GRAM-4
stmt        := let_stmt | set_stmt | expr_stmt | return_stmt | loop_stmt
             | for_stmt | invariant_stmt | break_stmt | continue_stmt
             | if_stmt | match_stmt | give_stmt | atomic_stmt
let_stmt    := "let" ( IDENT "="
               ( ordinary_let_rhs | propagate_let_rhs
               | value_match | value_if )
               | "(" IDENT ("," IDENT)+ ")" "=" call ";"
               | (TYPEID | type_path) "(" ( fieldbind_list ("," "..")? | ".." )? ")" "=" "move"? place ";" )
if_stmt     := "if" expr "{" stmt* "}" ("else" (if_stmt | "{" stmt* "}"))?
value_if    := "if" expr "{" stmt* "}" "else" (value_if | "{" stmt* "}")
ordinary_let_rhs:= expr ";"
propagate_let_rhs := "propagate" expr ";"
set_stmt    := "set" place "=" expr ";"
expr_stmt   := call ";"
return_stmt := "return" expr ("," expr)* ";"
loop_stmt   := "loop" LABEL? ("(" header_invariant ("," header_invariant)* ")")?
               "{" stmt* "}"
for_stmt    := "for" LABEL? "(" for_binding ("," header_invariant)* ("," apart_clause)? ")"
               "{" stmt* "}"
for_binding := IDENT "in" atom ".." atom
proof_use   := "use" (IDENT "(" atom_list ")" | (IDENT "times")? "(" affine_expr compare_op affine_expr ")") ";"
break_stmt  := "break" LABEL? ";"
continue_stmt := "continue" LABEL? ";"
give_stmt   := "give" expr ";"
atomic_stmt := "atomic" IDENT "=" "&" place ("," IDENT "=" "&" place)* ("when" expr)?
               "{" stmt* "}"
match_stmt  := "match" expr "{" arm+ "}"
value_match := "match" expr "{" arm+ "}"
arm            := ( TYPEID "(" ( fieldbind_list ("," "..")? | ".." )? ")"
                  | literal | IDENT | "else" ) "=>" "{" stmt* "}"
fieldbind_list := fieldbind ("," fieldbind)*
fieldbind      := IDENT ":" IDENT
apart_clause   := "apart" "(" IDENT "," IDENT ")" "{" proof_use* "}"
```

`invariant_stmt`, `header_invariant` and `affine_expr` are chapter 10's.
This rule is judged in segment judgment's segment derivation step and in the complete derivation stage [DIAG-4].
Rejection: [GRAM-4] at the bytes, the failure boundary [GRAM-1], payload the expected terminals.

[GRAM-5] Every expression and place derives by the productions below.

```wf-ebnf GRAM-5
expr           := atom infix_tail? | call | truth_apply
infix_tail     := (infix_op | compare_op) atom
truth_apply    := truth_row "(" atom ("," atom)? ")"
infix_op       := "+" | "+wrap" | "+defined" | "+checked" | "+sat"
                | "-" | "-wrap" | "-defined" | "-checked" | "-sat"
                | "*" | "*wrap" | "*defined" | "*checked" | "*sat"
                | "/" | "/defined" | "/checked"
                | "%" | "%defined" | "%checked"
compare_op     := "==" | "!=" | "<" | "<=" | ">" | ">="
atom           := literal | "move" place | place | borrow_expr
call           := ("musttail" | "spawn")? callee ("::" targs)? "(" ( atom_list | fieldinit_list )? ")"
callee         := OPNAME | IDENT ("::" callee_path)? | ("pkg" | "std") "::" callee_path
                | pack_use ("::" (IDENT | TYPEID))?
callee_path    := IDENT ("::" callee_path)? | pack_use ("::" (IDENT | TYPEID))?
fieldinit_list := fieldinit ("," fieldinit)*
fieldinit      := IDENT ":" atom
borrow_expr    := "&" place
atom_list      := atom ("," atom)*
place          := pbase psuffix*
pbase          := IDENT | "entry" "(" IDENT psuffix* ")"
psuffix        := "." IDENT | "." TYPEID "." IDENT | "[" atom range_tail? "]" | "^"
range_tail     := ".." atom
```

The enum payload step is `"." TYPEID "." IDENT`, the variant name and then that variant's declared field name, as `n.left.Some.value`; it is the one spelling for reaching a payload, the kernel having no positional fields [GRAM-8].
A field step and a payload step are told apart by the shape kind of the token after the `.`, never by grammar position or context [GRAM-1].
A truth application applies one truth row of the operation table [OP-17] to its atom operands, positionally [GRAM-8]; `callee` admits no truth row, so the four truth row spellings begin only a truth application in an expression and only a `truth_call` in a relation [REL-1].
The range step is factored into `"[" atom range_tail? "]"` with `range_tail` a production of its own, because `"[" atom "]"` and `"[" atom ".." atom "]"` as two alternatives would share a `SELECT_2` language; `range_tail` maps 1:1 to its own node kind, so [GRAM-1]'s mapping holds for the factored form.
The relation and range clause productions are chapter 10's.
This rule is judged in segment judgment's segment derivation step and in the complete derivation stage [DIAG-4].
Rejection: [GRAM-5] at the bytes, the failure boundary [GRAM-1], payload the expected terminals.

[GRAM-6] Every construct's written operands and parts meet the form obligations that this rule owns in its construct-table row [GRAM-13].
There is no general operator syntax and no precedence: an infix expression is exactly one operation over two atoms [GRAM-5, GRAM-9], composition is by binding, and no precedence, associativity or parenthesization surface exists.
The `compare_op` alternatives are the value equalities [OP-16] and the four integer orderings of the operation table [OP-17], and form infix expressions exactly as the `infix_op` arithmetic does; a call writes its type arguments after the `::` delimiter, `cvt::<A, B>(w)`, so that `IDENT "<"` begins a comparison and never a type-argument list, while a constructor call and a `type` write theirs bare.
There is no `while`.
Conditional control is selected by the type of its condition or scrutinee, one form for each class, and iteration has the ordinary loop and the ascending half-open counted loop, with their exits and next-iteration transfers; their rows [GRAM-13] state each form's obligations and control.
Outside the relations of chapter 10, every position keeps one operation over two atoms [GRAM-9], and a nested call is bound by its own binding.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [GRAM-6] at a named part of the construct, the part its failed obligation names, payload the row and the obligation.

[GRAM-7] A conditional has one source body shape and two node kinds, a statement form and a value form, and the value form occurs only as the initializer of a binding.
The two forms never compete at one grammar decision: statement forms begin at the statement boundary, value forms only after the complete binding prefix, so the parser decides from source position alone, without type, name-resolution or checker context.
A value form produces a value, and each of its arms or branches meets the delivery judgments [GIVE-1, GIVE-2]; its else branch is grammatically mandatory [GRAM-4], because a missing branch could not deliver.
Statement forms produce no value; their bodies act by effect.
A conditional in return position delivers by returning from its branches; value production is confined to the initializer, so no conditional occupies an arbitrary expression position.
Rejection: none.

[GIVE-1] Every control path of an arm or branch of a value initializer ends in exactly one delivery or cannot reach the initializer's continuation, and at least one of its paths delivers.
A delivery [GRAM-13] delivers its operand as the value of the nearest enclosing value initializer. An else-position value conditional of a chain is part of the chain, not a nested initializer, so its deliveries deliver to the chain's binding; a value initializer bound by its own inner binding delivers only to that binding and never makes an outer arm or branch deliver.
A delivery is admitted only inside an arm or branch of a value initializer: the grammar admits the statement and the checker restricts it, as it restricts a loop exit to an enclosing loop [TYPE-6].
Completeness is a structural recursion on the last statement: an arm or branch delivers when its final statement delivers or diverges relative to the same initializer, as the Control cell of that statement's row [GRAM-13] states. A call with a normal result edge neither delivers nor diverges. A path that continues without a delivery, a statement that follows a delivery in one block, and a second delivery on one path each fail this rule, and so does a value initializer with no delivering path: this is the value analog of match exhaustiveness [ERR-2]. The recursion is strictly simpler than the ownership checker.
A delivery consumes or copies its operand as [OWN-16] states.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [GIVE-1] at the construct, the delivery outside a value initializer, the statement that ends a failing path, or the binding whose initializer has no delivering path, payload the path.

[GIVE-2] Every delivery of one value initializer has one identical exact mode and type, and that pair is the mode and type derived for its binding [TYPE-5].
Derivation is agreement over the closed delivery set, never a join, widening or common-supertype rule. When every delivery delivers a reference, agreement is of the same reference kind and element or referent type [TYPE-8], and the binder's path set is [REF-1]'s union over the delivery set.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [GIVE-2] at the construct, the first delivery whose exact mode or type differs from an earlier delivery of the same initializer, payload both modes and types.

[GRAM-8] Every construction, every arm and struct destructuring binder list, and every call of a function writes the names of its fields or parameters, each name equal to a declared one, in declared order.
A constructor call of a struct or variant type K writes every declared field of K exactly once as `IDENT ":" atom`; a nullary K is written `K()`, and there is no positional construction.
An arm for variant K, and a struct destructuring of K [OWN-13], writes declared fields of K, each at most once as `IDENT ":" IDENT`, the declared field name and then a binder, and a final `..` covers every declared field it does not write; a nullary variant is written `K()`. The binder is an IDENT that the writer chooses, and [TYPE-6]'s inventory judges it: an arm's is distinct from its field name, so that no-shadowing is never engaged by two arms binding fields of one name, and a struct destructuring's is a local binding, which may have its field's name; binder modes are derived [OWN-13], a reference-mode binder naming the scrutinee path extended by its payload step [REF-1].
A call whose callee resolves to an ordinary function, a source function and a prelude function [PRE-1] alike, writes its arguments as a `fieldinit_list`, each `IDENT ":" atom` naming the callee's declared parameters [FN-1]; a call whose callee resolves to a row of the operation table [OP-17] writes positional `atom_list` operands, which are order-intrinsic and unnamed. Callee kind is resolved by name lookup, the same partition that already selects the callee.
Field and parameter names are redundant explicit facts [TYPE-5]: checked, never chosen and never a reordering option, since declared order is the one legal byte sequence [FORM-1]. A spelling that names only the fields two of which share a type would be a context-dependent spelling, and none is admitted [META-2].
This rule is judged in the semantic stage [DIAG-4].
Rejection: [GRAM-8] at the construct, the construction, binder list or call whose names fail, payload the declared field or parameter list.

[GRAM-9] Every operand in an atom-only position is an atom, and a computed value reaches another operation only through a binding.
The atom-only positions are the following production occurrences.

| Production | Atom-only occurrence |
| --- | --- |
| `atom_list` | Every list element |
| `fieldinit` | The value after `":"` |
| `infix_tail` | The right operand |
| `truth_apply` | Every operand |
| `psuffix` | The subscript offset or slice lower endpoint |
| `range_tail` | The slice upper endpoint |
| `for_binding` | Both endpoints |

A call or constructor call in an atom-only position does not derive. A computed value is forwarded to another operation only by binding it, with derived mode and type [TYPE-5], and naming the binding; nesting and binding are not two spellings of one computation, and there is no nesting alternative [FORM-1]. A `borrow_expr` is an atom, so a reference passed as an argument needs no binding [REF-1].
At a no-row frontier [GRAM-1] whose source-EBNF provenance reaches or would next enter an atom-only position, the two actual tokens at the start of that occurrence form a forbidden start when they match a row of the following table; these are exactly the call, constructor call and truth application starts, and the second-token predicates after a call marker are the FIRST set of `callee` [GRAM-5]. In an infix-operand occurrence, a two-token start whose second token is an `infix_op` or `compare_op` token, the nested infix, is a forbidden start too. No name lookup takes part.

| Production or token | Second token |
| --- | --- |
| `IDENT` or `OPNAME` | `"("` or `"::"` |
| `"pkg"` or `"std"` | `"::"` |
| `TYPEID` | `"("`, `"<"` or `"::"` |
| `"musttail"` or `"spawn"` | `IDENT`, `OPNAME`, `TYPEID`, `"pkg"` or `"std"` |
| `truth_row` | `"("` |

This rule is judged in segment judgment's segment derivation step and in the complete derivation stage [DIAG-4].
Rejection: [GRAM-9] at the bytes, the first through the second token of the forbidden start, payload the expected terminals.

[GRAM-12] Each arm header of a match is one that its scrutinee's class admits: for an enum scrutinee a variant TYPEID with its named payload binders [TYPE-6, GRAM-8], and for an integer scrutinee one literal of the scrutinee's exact type, one IDENT naming an integer-typed named const [CONST-2] of that exact type, or the else arm.
A match dispatches on one scrutinee, evaluated exactly once before any arm is entered. An integer scrutinee produces `own T`, where T is an integer type of the operation table [OP-17] or a live type parameter bounded by the integer bound [FN-2]; an enum scrutinee follows [OWN-13]. A reference used as an integer value keeps [TYPE-7]'s rejection, a scrutinee of truth-value type keeps [GRAM-6]'s, and any other scrutinee type is [TYPE-5]'s rejection at its expression.
An integer literal header includes the character-literal forms [FORM-5] of integer type, and the forms `0_T` and `1_T` when T is bounded by the integer bound. The lexical lookup of an IDENT header admits the named-const declaration class alone [TYPE-6]; a const-generic parameter is a different class. A generic body judges its header types and values at its source instance and at each concrete instance [FN-2]; `0_T` and `1_T` are the mathematical integers zero and one.
Coverage is [ERR-2]'s judgment after these header judgments and [GRAM-14]'s succeed. Execution enters the arm whose decoded value equals the integer scrutinee, or the final else arm when its value is absent from the value-arm set; enum selection follows the declared variant. A selected arm executes once, and its normal successor is the match's continuation [GRAM-13], with delivery governed by [GIVE-1].
This rule is judged in the semantic stage [DIAG-4].
Rejection: [GRAM-12] at the construct, the arm whose header its scrutinee's class does not admit, payload the class and the header.

[GRAM-14] The arms of an integer match form one admitted set: at least one value arm, pairwise distinct decoded arm values, and zero or one else arm, which is then the final arm.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [GRAM-14] at the construct, the later arm with a duplicate value, the first else arm that is repeated or not final, or the match when it has no value arm, payload the failed condition and, for a duplicate, the earlier arm and the decoded value.

### Construct table

[GRAM-13] Every construct form that the grammar derives has exactly one row of the construct table, or one row for each condition that selects among rows of one form, and a construct reads, accesses, computes, transfers control and owes exactly what its row states.
A row's first column names its form: a production that the form is, or a production and the text of its alternative. A row of a form that has several rows says, after `where`, what selects it. The three contribution columns hold "from its accesses" when each access contributes what the access table gives its kind, and otherwise state what differs, with the rule that states it where another rule does.

| Construct | Operands read | Value computed or identity created | Accesses (one or more; each a read, write or consumption with its place) | Declared effect | Call interference | Parallel footprint | Control | Obligations | Owning rule |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `ordinary_let_rhs`, written `let` | its expression | the expression's value, bound to a fresh name whose mode and type are derived [TYPE-5] | the expression's; a write of the new binding | from its accesses | from its accesses | from its accesses | an edge to its normal successor [FN-11] | the name is fresh [TYPE-6]; a starting call here meets [WAIT-3] | TYPE-5 |
| `propagate_let_rhs`, written `propagate` | its expression, evaluated once [ERR-3] | on success the payload, bound to a fresh name [ERR-3] | the expression's; a write of the new binding | from its accesses | from its accesses | from its accesses | on success an edge to its normal successor [FN-11]; on failure an edge to the function's return sink, returning the failure [ERR-3] | the operand and the function's result agree [ERR-3] | ERR-3 |
| `value_if` | its condition | the value its taken branch delivers, bound to a fresh name [GIVE-1, GIVE-2] | the condition's and the taken branch's; a write of the new binding | from its accesses | from its accesses | from its accesses, every branch counted as taken | both branch blocks are entered, an empty one by its normal exit [FN-11], and the taken one executes; each delivery's edge reaches the normal successor of this binding, each return's edge the function's return sink, each resolved break the normal successor of its target loop and each continue its target's next-iteration edge; an else-position value conditional of a chain adds its branch edges to this same binding, not to a nested one; it delivers nothing to an enclosing initializer [GIVE-1] | the condition is an exact `own Bool` under [OP-5]'s condition judgment [GRAM-6]; the else branch exists [GRAM-4], and one that is empty or is exactly one else-free conditional statement cannot deliver, which [GIVE-1] judges; delivery [GIVE-1, GIVE-2] | GRAM-7 |
| `value_match` | its scrutinee, once [GRAM-12] | the value its selected arm delivers, bound to a fresh name [GIVE-1, GIVE-2] | the scrutinee's, a dispatch on an enum place reading the storage that holds the tag [OWN-13]; the selected arm's; a write of the new binding | from its accesses | from its accesses | from its accesses, every arm counted as selected | every arm body is entered, an empty one by its normal exit [FN-11], and the arm its scrutinee selects executes [GRAM-12]; each delivery's edge reaches the normal successor of this binding, each return's edge the function's return sink, each resolved break the normal successor of its target loop and each continue its target's next-iteration edge; it delivers nothing to an enclosing initializer [GIVE-1] | the scrutinee is an enum or an integer, a `Bool` scrutinee taking the conditional [GRAM-6]; headers [GRAM-12]; the arm set [GRAM-14]; exhaustive [ERR-2]; binders [GRAM-8]; delivery [GIVE-1, GIVE-2] | GRAM-7 |
| `let_stmt: "(" IDENT ("," IDENT)+ ")" "=" call ";"`, written `let` | its call | each result of the call's ordered result list, bound to its name in order [FN-1] | the call's; a write of each new binding | from its accesses | from its accesses | from its accesses | an edge to its normal successor [FN-11] | the callee declares a result list of as many results, which no other position takes [FN-1]; the names are fresh [TYPE-6] | FN-1 |
| `let_stmt: (TYPEID \| type_path) "(" ( fieldbind_list ("," "..")? \| ".." )? ")" "=" "move"? place ";"`, written `let` | its place | the named fields' values, bound to fresh names [OWN-13] | a consumption of the place for an operand whose type lacks copy, a read for a copy one [OWN-16]; a write of each new binding | from its accesses | from its accesses | from its accesses | an edge to its normal successor [FN-11] | the operand is a place of a source struct type [OWN-13] that is not opaque [TYPE-2]; binder names [GRAM-8]; accessible fields [MOD-5]; a covered field is judged as an arm's covered payload field [OWN-13, PROV-7] | OWN-13 |
| `set_stmt` where the right side is not an in-place update, written `set` | its right side, then the target's offsets [SET-1] | none; the value is stored at the target | the right side's and the offsets'; a write of the target when the target is live where [SET-1] evaluates it, and no access of the target when it reinitializes a complete dead binding [OWN-17] | from its accesses | from its accesses | from its accesses | an edge to its normal successor [FN-11] | the target resolves to a binding in scope [SET-1]; a reference variable target takes a borrow [REF-1, TYPE-7]; over a live owned place the old value is released when its type has drop and refused when it lacks drop [WIN-4] | SET-1 |
| `set_stmt` where the right side is an in-place update: a call whose first argument is the target place itself and whose function meets [OP-12]'s result condition, written `set` | the call's arguments | the callee's result, committed at the target with no program point between [OP-12] | the call's; a write of the target [OP-12] | from its accesses | from its accesses | from its accesses | an edge to its normal successor [FN-11] | [OP-12]'s target and row conditions | OP-12 |
| `expr_stmt` | its call | none; the call's results are released [STOR-3] | the call's | from its accesses | from its accesses | from its accesses | an edge to its normal successor [FN-11] | a starting call here meets [WAIT-3] | GRAM-13 |
| `return_stmt`, written `return` | its expressions, one for each declared result | the function's results, handed to the caller [FN-1] | the expressions'; handing the values over adds no access | from its accesses | from its accesses | from its accesses | an edge only to the function's return sink, after the releases of the scopes it leaves [STOR-3]; it diverges for every enclosing value initializer [GIVE-1] | the values match the declared results [FN-1]; the postconditions this exit selects hold [REL-6] | FN-1 |
| `give_stmt`, written `give` | its expression | the value of the nearest enclosing value initializer [GIVE-1] | the expression's; handing the value over adds no access | from its accesses | from its accesses | from its accesses | an edge to the normal successor of that initializer's binding [FN-11]; it delivers [GIVE-1] | it lies in an arm or branch of a value initializer and ends its path [GIVE-1]; agreement [GIVE-2] | GIVE-1 |
| `if_stmt`, written `if` | its condition | none | the condition's and the taken branch's | from its accesses | from its accesses | from its accesses, every branch counted as taken | its then-block is entered, and its else-block when it has one, an empty block by its normal exit [FN-11], and the taken one executes; each block's normal exit reaches its normal successor, and without an else its false edge reaches its normal successor directly; it delivers when it has an else and both branches deliver, and without an else never [GIVE-1] | the condition is an exact `own Bool` under [OP-5]'s condition judgment; an else block is not empty; an else block holding exactly one conditional statement and nothing else is written as the chained form [GRAM-6] | GRAM-7 |
| `match_stmt`, written `match` | its scrutinee, once [GRAM-12] | none | the scrutinee's, a dispatch on an enum place reading the storage that holds the tag [OWN-13]; the selected arm's | from its accesses | from its accesses | from its accesses, every arm counted as selected | every arm body is entered, an empty one by its normal exit [FN-11], and the arm its scrutinee selects executes [GRAM-12]; each arm's normal exit reaches its normal successor; it delivers when every arm delivers [GIVE-1] | as `value_match`, without delivery | GRAM-7 |
| `loop_stmt`, written `loop` | none | none | the body's | from its accesses | from its accesses | from its accesses | an edge to its body's entry, or to the body's normal exit when the body is empty [FN-11]; the body's normal exit reaches the body entry again, or itself when the body is empty; an edge to its normal successor exactly when some break resolves to it, a labeled break and a break inside a value initializer's arm or branch included; without one it diverges [GIVE-1] | the liveness of each outer binding agrees at the head [OWN-11]; header invariants [REL-6] | GRAM-13 |
| `for_stmt`, written `for` | its lower endpoint atom and then its upper one, each evaluated exactly once under its atom, ownership and source-check judgments | none; the endpoints' mathematical `u64` values are copied, in that order, into a hidden lower and a hidden upper capture, distinct and immutable, and the binder, an `own u64` that only the compiler updates, starts at the lower capture; each update sets the binder once to its value plus one, which the true guard makes representable, a pure compiler step with no trap, wrap, saturation, operation-table call or effect, an upper capture of the greatest `u64` included | the endpoints' and the body's | from its accesses; the captures, the comparison and the update add nothing [EFF-2] | from its accesses | from its accesses; two iterations may overlap under [PAR-2] | a compiler-owned preheader evaluates both endpoints and sets the binder, then reaches the header, and no header test or body operation precedes both captures; at the header one pure mathematical comparison of the binder with the upper capture either enters the body, or its normal exit when it is empty [FN-11], or reaches the loop's normal successor, so a lower endpoint at or above the upper one runs no iteration after both endpoints are evaluated; the body's normal exit and a continue resolved to this loop complete the body's cleanup [STOR-3], then the update, then the header; a break resolved to this loop reaches its normal successor with no update, and a break or continue to an enclosing loop, a return and a failure edge of a forwarding binding each perform their cleanup once and no update; the header keeps both edges even when the captures are constant, so no counted loop is assumed to execute or to diverge; the header carries the bindings carried into the loop, both captures and the binder, and the normal successor, reached by the comparison or by a break resolved to this loop, carries only the bindings carried in, after their path's ownership, cleanup and effect judgments, with the label, the binder and the captures out of scope | the binder is not assigned [SET-1], moved or written by a callee [OWN-11]; liveness agrees at the head [OWN-11]; header invariants [REL-6]; a separation certificate [PAR-3] | GRAM-13 |
| `break_stmt`, written `break` | none | none | none | from its accesses | from its accesses | from its accesses | an edge to the normal successor of its resolved target loop, ordinary or counted, after the cleanup of the scopes it leaves [STOR-3]; it diverges for a value initializer that loop encloses [GIVE-1] | it resolves to an enclosing loop [TYPE-6] | GRAM-13 |
| `continue_stmt`, written `continue` | none | none | none | from its accesses | from its accesses | from its accesses | only the next-iteration edge of its resolved target loop: the body entry of an ordinary loop, or the update of a counted loop, carrying the current values of that loop's carried bindings after cleanup [STOR-3], with no intervening inner counted loop updated; each atomic block the edge leaves completes its ordinary exit, its invariant obligations included [REL-6], and its atomic statement completes there, ending its exclusive access to the states of the objects it names [SHARE-3]; it diverges for a value initializer that loop encloses [GIVE-1] | it resolves to an enclosing loop [TYPE-6]; liveness agrees on the state it delivers [OWN-11] | GRAM-13 |
| `atomic_stmt`, written `atomic` | its handles' places, read in written order as the statement begins, and its guard [SHARE-2] | one binding for each handle, a reference to the whole state of the object that handle names [SHARE-2] | a read of each handle; the guard's and the block's, with every path that starts at one of those states removed [SHARE-2] | from its accesses | from its accesses | from its accesses | a waiting step [WAIT-1]: the guard and the block, taking effect at one point [SHARE-3]; then an edge to its normal successor [FN-11]; it delivers when its block delivers [GIVE-1] | [SHARE-2]'s handle, guard and block conditions | SHARE-2 |
| `invariant_stmt`, written `invariant` | none; it is erased proof syntax | none | none [EFF-2] | from its accesses | from its accesses | from its accesses | an edge to its normal successor [FN-11]; it is erased before lowering | its relation is derived at its REL-3 point [REL-6, DER-1]; a certificate [PRF-1] | REL-6 |
| `proof_use`, written `use` | none; it is erased proof syntax | none | none [EFF-2] | from its accesses | from its accesses | from its accesses | the next step | each step's relation, derived in the certificate's entering state [PRF-1, PRF-2] | PRF-1 |
| `literal` | none | the literal's value [FORM-5] | none | from its accesses | from its accesses | from its accesses | the enclosing evaluation | [FORM-7] | FORM-5 |
| `atom: "move" place`, written `move` | the place's offsets | the place's value | a consumption of the place [OWN-1]; handing the value over adds no other access | from its accesses | from its accesses | from its accesses | the enclosing evaluation | the place's type lacks copy [OWN-16]; its root is a live own-mode binding [OWN-1, OWN-17]; a consumption out of a field consumes the whole owner, and one out of an element is refused [WIN-3]; the parts it leaves behind [PROV-7] | OWN-16 |
| `place` | its offsets, base before offset [SET-1] | the value at the place, copied [OWN-16] | a read of the selected storage; a measure read is a field read [OP-15] | from its accesses | from its accesses | from its accesses | the enclosing evaluation | the root is live [OWN-17]; a value whose type lacks copy is spelled `move` [OWN-16]; reading through a reference is written [TYPE-7] | OWN-1 |
| `borrow_expr`, written `&` | its place's offsets and endpoints, when the reference is formed [REF-1] | a reference naming the place's path [REF-1] | the offsets' and endpoints', and the reads that [REF-1] and [REF-4] state for its formation | from its accesses | from its accesses | from its accesses | the enclosing evaluation | no qualifier [REF-1]; the place is no reference variable [REF-1]; validity and no escape [REF-2, REF-3] | REF-1 |
| `psuffix: "." IDENT` | none | the field place of its base | none of its own: the enclosing construct accesses the place | from its accesses | from its accesses | from its accesses | the enclosing evaluation | the field is declared [TYPE-5] and accessible [MOD-5]; through a reference it follows the referent step [TYPE-7] | TYPE-5 |
| `psuffix: "." TYPEID "." IDENT` | none | the payload field place of the named variant | none of its own | from its accesses | from its accesses | from its accesses | the enclosing evaluation | available only where the enum is known to hold that variant [REF-1] | REF-1 |
| `psuffix: "[" atom range_tail? "]"` where it has no range tail | its offset atom, after its base [SET-1] | the element place at that logical offset [OP-4] | the offset's | from its accesses | from its accesses | from its accesses | the enclosing evaluation | an indexable base and an offset within its length [OP-4] | OP-4 |
| `psuffix: "[" atom range_tail? "]"` where it has a range tail | both endpoint atoms | the run of elements between them [REF-4] | the endpoints' | from its accesses | from its accesses | from its accesses | the enclosing evaluation | admitted as a borrow's complete place or a run's base [OP-4]; endpoints ordered and within the length [REF-4] | REF-4 |
| `psuffix: "^"`, written `^` | none | the referent place of a reference [TYPE-7] | none of its own | from its accesses | from its accesses | from its accesses | the enclosing evaluation | the place's selected kind is a reference [TYPE-8]; a run referent is only a subscript, range or measure base [TYPE-7] | TYPE-7 |
| `infix_tail` | its two atoms | the operation's result [OP-17], a comparison's by [OP-16, OP-17] | the atoms' | from its accesses | from its accesses | from its accesses | the enclosing evaluation | one operation over two atoms [GRAM-6]; the row's domain holds [OP-17] | GRAM-6 |
| `call` where the callee resolves to a function other than the exchange [OP-11] | its arguments, in declared order [GRAM-8] | the callee's results [FN-1] | the arguments'; each entry of the callee's row with the actual paths substituted [EFF-5]; a contract read of each place the callee's contract reads through a reference parameter, and of each key-set place a reference argument depends on [EFF-5, PRE-1] | from its accesses | from its accesses, compared pairwise [EFF-5] | from its accesses | the callee's entry, then the enclosing evaluation; a waiting callee waits [WAIT-1] | the callee's requirements hold [REL-6]; named arguments [GRAM-8]; compared pairs [EFF-5] | EFF-5 |
| `call` where the callee resolves to a row of the operation table | its operands, in order [GRAM-8] | the row's result [OP-17] | the operands' | from its accesses | from its accesses | from its accesses | the enclosing evaluation | the row's domain holds before the step [OP-17] | OP-17 |
| `truth_apply` | its operands, in order [GRAM-8] | the truth row's result [OP-17] | the operands' | from its accesses | from its accesses | from its accesses | the enclosing evaluation | the row takes as many operands as are written [OP-17] | OP-17 |
| `call` where the callee resolves to a struct or variant, a construction | its field values | a new value of that struct or variant [TYPE-5] | the field values' | from its accesses | from its accesses | from its accesses | the enclosing evaluation | named fields [GRAM-8]; accessible fields and no readonly field outside its module [MOD-5]; no opaque struct [TYPE-2]; the type's invariants hold [REL-6] | TYPE-5 |
| `call` where the callee resolves to the exchange, the prelude's `swap` [OP-11] | its two reference arguments | none; the values the two places hold are exchanged [OP-11] | a write of each of the two places [OP-11] | from its accesses | its own two arguments may name one place, and against every other argument from its accesses [OP-11, EFF-5] | from its accesses | the enclosing evaluation | the two targets are equal or disjoint and neither is a proper ancestor of the other; no copy place [OP-11] | OP-11 |
| `call: "musttail"`, written `musttail` | as `call` | as `call` | as `call` | from its accesses | from its accesses | from its accesses | a transfer to the enclosing function's entry, after its releases, without growing the stack [FN-10] | the sole expression of a return, a direct self call, reference arguments rooted at incoming reference parameters [FN-10] | FN-10 |
| `call: "spawn"`, written `spawn` | its arguments, evaluated in the starting strand [WAIT-3] | a started strand that executes the call [WAIT-3] | the arguments'; the started strand's accesses are the storage its arguments moved or copied into it and, for a binding statement, the binding [WAIT-3] | from its accesses | from its accesses | from its accesses | starts a strand that executes the call, then the next statement; the starting strand joins it at the point [WAIT-3] fixes, a wait [WAIT-2] | [WAIT-3]'s position, callee, parameter and result conditions | WAIT-3 |

| Access | Declared effect | Call interference | Parallel footprint |
| --- | --- | --- | --- |
| read of a place | a read of its path | a read [EFF-5] | a read path [PAR-1] |
| write of a place | a write of its path | a write [EFF-5] | a write path [PAR-1] |
| consumption of a place | nothing: handing a value over adds no read or write | a consumption of the place [EFF-5] | a write of the place [PAR-1] |
| contract read of a place | nothing: contracts are erased [EFF-2] | a read by the argument [EFF-5] | nothing [EFF-5] |

Each declared-effect contribution is attributed and projected as [EFF-2] states; allocation and release contribute none [STOR-8].
Rejection: none.

## 5. Modules, packages and programs

This chapter owns the module graph, packages, and the entry of a program.

[PROG-1] A program is a module program, whose graph [MOD-1] registers its modules, or a source bundle [PROG-2], which forms one module, and every language name it uses is declared by one of its modules, by a module of a package its graphs bind [MOD-11], by a standard library module it selects [MOD-10] or by the prelude [PRE-1].
Besides its own package, a module program reads exactly the packages its graphs bind [MOD-11] and the standard library, and a source bundle the standard library alone: there is no source include, glob import, source-path search, dynamic loading or reflection, and a module program reads exactly the records its packages' graphs register [MOD-2] and those of the standard library modules it selects [MOD-10].
Rejection: none.

[PROG-2] A source bundle is one ordered nonempty sequence of logical source records [BUILD-1], and it forms one module, the root module `pkg`, whose every record is an implementation record [MOD-2].
It has no interface record, so no declaration of it is public [MOD-6]; it may name every standard library module, as a module whose graph row lists them all [MOD-5, MOD-10]; and every other module rule applies to it unchanged.
Rejection: none.

[PROG-3] The build-selected entry is the source bundle's `main` or the selected entry of a module program [MOD-9]. A source bundle that declares a function named `main` declares it as an ordinary nongeneric entry. An entry takes either no parameters or one value parameter of type `std::process::Inputs` and returns one value of type `std::process::ExitStatus` [PRE-2]. Execution starts by an ordinary call to the entry. The implementation establishes the arguments' declared types, ownership and requirements before making that call, exactly as any caller must [FN-1, REL-6].
The heap is ambient and has no source spelling [STOR-8].
The ordinary call ABI, result transfer and scope-exit rules apply to Whitefoot and linked definitions alike, and an implementation engine may wait or schedule internally only while preserving this same boundary [BUILD-1].
Resource unavailability before that call and trusted-computing-base termination remain outside the source outcome guarantee [SCOPE-3].
The entry signature is judged in the signature closure stage [DIAG-4].
Rejection: [PROG-3] at the declaration, the entry function, payload its signature and the required signature.

[PROG-4] A heap declaration is written at most once in a program, only in a source bundle, and only as the first item of its first source record, where it states that the program uses no heap; what it withdraws is [PROG-5]'s.
A module program states that requirement on an entry instead [MOD-9], and none of its records writes a heap declaration.
In a source bundle this rule is judged in the declaration placement stage, and in a module program in the module forms stage [DIAG-4].
Rejection: [PROG-4] at the declaration, the heap declaration, payload its record and position.

[PROG-5] A source bundle that carries the heap declaration [PROG-4] writes no type, a type argument included, whose own storage is on the heap, as its row of the type property table states [TYPE-12], and calls no heap-allocating operation.
A heap-allocating operation is a construction record [OP-13] whose declared result type, before any type argument is substituted, is a type whose own storage is on the heap [TYPE-12], or a row that grows a window [OP-10].
The declaration withdraws exactly those types and operations: an object whose storage the runtime holds [SHARE-1] is not on the heap and remains available under it.
Each rejection carries a repair [DIAG-5].
This rule is judged in the semantic stage [DIAG-4].
Rejection: [PROG-5] at the use, the complete written type that is such a type or the complete call of such an operation, payload the type or the operation.

[MOD-1] A module program is selected by one graph record, `modules.wfg`, whose directory is the package root, and each row of that record registers one module of the graph's own package and lists its exact direct dependencies; no other location, working directory or search selects it.
The graph record derives `graph_file` [GRAM-2] and passes the lexical, grammar and canonical stages as every source record does [FORM-2].
Each row registers one module: `pkg` alone registers the root module, and `pkg::a::b` the directory `a/b` below the package root; registering a directory registers none of its ancestors or descendants.
The row's bracketed list is the module's exact set of direct dependencies: every `pkg` dependency is an earlier row, which is what makes the graph acyclic, every `std` dependency a standard library module [MOD-10], and every dependency rooted at a name the graph binds a module of the bound package [MOD-16].
A row that registers an already registered module, a dependency naming the row's own module, a dependency listed twice in one row, a `pkg` dependency that no earlier row registers, and a registered or entry path rooted at an IDENT each fail this rule; a row registers, and an entry names, only modules of the graph's own package.
Written row and dependency order is preserved and never inferred; the meaning of a graph does not depend on it.
Graph formation reads the program's own graph record first and judges each graph record it reads, once that record's own segment judgment, complete derivation and canonical rendering have succeeded [DIAG-4], in this order: the form of its locations and its repeated names [MOD-11]; then its bindings in written order, each binding's reached package, cycle and repeated package [MOD-11], a package that the walk reaches for the first time having its graph record read and judged in this order, its bindings included, before the next binding; and, after the walk, the rows and entries of each graph in package order [MOD-11]. Once every graph has formed, the module records are read in [MOD-2]'s order.
This rule is judged in graph formation [DIAG-4].
Rejection: [MOD-1] at the use, the module path, payload the failed condition.

[MOD-2] A registered module's records are the file `module.wfm` in its directory, its interface record, and the directory's direct regular files whose names end in `.wf`, its implementation records; a child directory's files belong to no ancestor module.
The bound unit orders modules by package [MOD-11] and then by row, and each module's interface record before its implementation records, which follow in byte order of their names; a record's logical path is its path below its package's root [BUILD-1], after the prefix that [MOD-11] gives a bound package's records.
Rejection: none.

[MOD-3] Each module has one declaration inventory, and no lowercase top-level declaration's spelling extends the declaring module's path to the path of a registered module.
Every top-level declaration of the module's interface and implementation records other than an alias enters the inventory. A declaration of the interface record is visible in every record of the module, and a declaration of an implementation record in every implementation record, independently of record and item order, so the interface closes over its own declarations, the public declarations of the modules it may name and the prelude [PRE-1, MOD-8]; local declarations keep their lexical scopes [TYPE-6].
The inventory declares each spelling once in each domain [TYPE-6], and an interface declaration of a function together with its one definition is one declaration of that function [MOD-15].
A lowercase declaration whose spelling extends its module's path to a registered module's path would occupy one qualified name with that module.
Visibility grants no value, proof or layout: constant dependencies, group expansion, finite instantiation and layout are judged by their own rules [CONST-2, FN-3, FN-6, STOR-6].
This rule is judged in the inventory stage [DIAG-4].
Rejection: [MOD-3] at the declaration, the lowercase top-level declaration, payload the module path it would occupy.

[MOD-12] A record's items begin with its heap declaration when it has one [PROG-4], then its alias header, which holds every alias of the record.
This rule is judged in the module forms stage [DIAG-4].
Rejection: [MOD-12] at the declaration, the alias that follows an item that is neither an alias nor the heap declaration, payload that item.

[MOD-4] An alias binds its IDENT or TYPEID, in its own record alone, to the identity that its complete path names in the alias's module, and that identity is one that an alias of its case binds.
The path is rooted at `pkg`, at `std` or at a name its package's graph binds [MOD-16]. A lowercase alias binds a registered module, or a function or named const of one; an uppercase alias binds a struct, enum, interface or binding of one, or a variant of a nongeneric enum of one, written as that enum's path followed by the variant TYPEID.
A path whose registered module the alias's module may not name is [MOD-5]'s rejection at the alias. Of another module's declarations an alias binds only public ones, and an alias of an interface record sees what that record sees [MOD-3]; a path that names nothing an alias of its case binds where the alias is written, or that names a variant of a generic enum, fails this rule.
An alias takes its target's lookup classes and collision domains, and a module alias the lexical-IDENT domain, and it collides as a declaration of its record's scope does [TYPE-6]: with another alias, with a declaration of its module's inventory, with a prelude declaration, and with a local declaration that would shadow it. A lowercase alias whose spelling is a name its package's graph binds fails this rule.
Every use of an alias resolves to its target's own identity. An alias is never public, never another alias's target, and grants no graph edge; an unused alias receives the same checks.
This rule is judged in the inventory stage [DIAG-4].
Rejection: [MOD-4] at the declaration, the alias, payload its path and the failed condition.

[MOD-5] Every qualified path names a module that its record may name and a declaration of that module accessible where the path is written, and every name and field selection is accessible where it is written.
A qualified `type`, `callee`, construction or destructuring target begins with a module prefix: `pkg`, `std`, a name the record's package's graph binds [MOD-16], or a module alias of the record, followed by lowercase path components [GRAM-3, GRAM-5]. The prefix names the registered module with the resulting path, a `std` prefix the standard library module with it [MOD-10], and a bound name the bound package's module with it [MOD-16]; a prefix naming no registered module, or rooted at an IDENT that is neither a bound name nor a module alias of the record, fails this rule.
A record may name its own module and the modules its module's graph row lists; naming any other module, by a prefix or by an alias, fails this rule whatever transitive or ancestral relation connects them.
The final name resolves in the named module's inventory in the grammar-selected domain [TYPE-6]; a name that inventory does not declare fails this rule, and so does a declaration of another module that is not public [MOD-6].
One accessibility rule serves executable code and annotations: every name and field selection in a body, a contract clause or definition, an invariant, a certificate step, an effect row and a function-kind formal is accessible where it is written. A private declaration or field is accessible only in its declaring module, and a public one also in each module whose graph row lists its declaring module; prelude declarations and members keep their ordinary availability.
A construction names every field [GRAM-8], so a construction outside the declaring module requires every field to be public and supplies no readonly field [TYPE-2]; a struct destructuring or an arm outside it binds only public fields and covers the rest with `..`.
This rule is judged in the resolution stage [DIAG-4].
Rejection: [MOD-5] at the use, the prefix, path, selection, binder or construction that fails, payload the name and the module or access it lacks.

[MOD-13] A value position holds no qualified path that continues no call; another module's constant is read through an alias [MOD-4].
At a no-row frontier [GRAM-1] at a decision of a `call` that an `expr` or `affine_factor` derives, or of that call's `callee` or `callee_path`, the path continues no call when the tokens from the call's first token form `("pkg" | "std" | IDENT) "::" IDENT ("::" IDENT)*` through a final IDENT that is either the last token the call consumed or the frontier's first lookahead token, and the actual token after that final IDENT is neither `(` nor `::`. No name lookup takes part. In an atom-only position the same path is [GRAM-9]'s forbidden start.
Either rejection carries a repair naming the alias that binds that IDENT to the path's target in the record's alias header, `alias k = pkg::m::k;` for `pkg::m::k`, with the bare IDENT written in the path's place [DIAG-5].
This rule is judged in segment judgment's segment derivation step and in the complete derivation stage [DIAG-4].
Rejection: [MOD-13] at the bytes, the first token of the path through its final IDENT, payload the expected terminals `::` and `(`.

[MOD-6] `public` is written only in an interface record, on a top-level declaration, on a field of a public struct or on a payload field of a public enum, and `readonly` only on a public field [TYPE-2]; a declaration or field without `public` is private to its module, and a public enum's variants are public.
This rule is judged in the module forms stage [DIAG-4].
Rejection: [MOD-6] at the declaration, the item, field or payload field that writes the modifier, payload the modifier and its place.

[MOD-14] A public function's parameter and result types, bounds, effect row, contract clauses and function-kind formals, a public field's type and a public const's type name only declarations and fields that its module's clients can access: public declarations of the module, public declarations of its dependencies, prelude declarations, and public fields along every written path [MOD-5].
This holds in the declaring module as elsewhere, while a private function's contract and row may name its module's private declarations and fields.
This rule is judged in the signature closure stage [DIAG-4].
Rejection: [MOD-14] at the use, the name or field selection its clients cannot access, payload the name.

[MOD-7] A function item of an interface record is a declaration without a body that ends in its `doc` entry, and a function item of an implementation record or a source bundle writes its body.
A struct, enum, interface, binding or const that an interface record declares has that one definition, used by every record of the module; a declaration of the same name in an implementation record is a redeclaration [TYPE-6].
This rule is judged in the module forms stage [DIAG-4].
Rejection: [MOD-7] at the declaration, the function item of another form, payload its record's kind.

[MOD-15] An interface function declaration has at most one definition among its module's implementation records, and that definition repeats the declaration's complete signature and contract without `public`.
The two have equal parameter order, names, kinds and types; equal result order, names and types; equal generic order, kinds and bounds; an equal effect row; and equal requires and ensures clauses in written order, compared after resolving every alias to its identity and renaming generic and contract-local binders consistently.
A name is compared by the declaration it resolves to where it is written, so a const argument's name is renamed only where it names a generic binder, and no name in a type or an effect row is a use of a contract definition. No binding and no interface application in a type is expanded for the comparison. A range clause's variables are contract-local binders, and its name is compared as written.
`doc` entries are not compared, and a contract definition whose expression is one atom is erased sharing: a use of it corresponds to that atom written in place, while a definition of a compound expression corresponds only to a definition of the same expression at the same position.
This rule is judged in the interface correspondence stage [DIAG-4].
Rejection: [MOD-15] at the declaration, the definition that differs, payload its first difference.

[MOD-8] A module's source verdict covers every judgment on its records and depends only on them, the graph, the prelude and the interfaces of the modules the graph's rows reach from it, directly or through other rows [MOD-1], never on another module's implementation records; a program composes only when every function it declares has a definition.
A module program's source check completes the stages before the semantic stage [DIAG-4], then judges the verdict of every module of its own package and of every package it binds [MOD-11], in the bound unit's module order, and then each named entry's composition; a standard library module's verdict is judged with the library [MOD-10].
An interface function declaration without a definition is pending: callers use its written boundary as they use every callee's [FN-1, REL-6], and it blocks only composition, lowering and publication.
A program composes when every selected module's verdict holds, every declared function has its definition, which is a body in its module's implementation records or the definition the build supplies for a function of a host module [PRE-2, BUILD-1], every required concrete instance checks [FN-2, FN-6] and every target requirement of its entry holds [MOD-9]. After those stages, composition judges the selected modules' verdicts in the bound unit's module order [MOD-2, MOD-10] before its own conditions and reports the first rejection. A rejection raised while checking a required concrete instance is reported at its template's source, in the module that declares the template, and names a call that requested the instance.
A rejection of [FN-12] at a declaration of another module's interface record is a rejection of that module, and the check that finds it gives no verdict on the module it was asked about.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [MOD-8] at the declaration, the declared function without a definition, payload its module.

[MOD-9] Each named entry of a graph takes a fresh entry name and names, by its full path, one public, ordinary, nongeneric function of a registered module of the graph's package.
Each named entry of the program's own graph and the function selected as an unnamed entry [BUILD-1] satisfy the entry signature in [PROG-3].
An entry's path's last component is the function's name, and its other components name the function's module [MOD-1]. The build calls the selected function under [PROG-3], and may select an unnamed entry instead [BUILD-1]. A bound package's entries are judged for a fresh name and a registered module alone, and select nothing in a program that binds the package [MOD-11].
An entry's `no_heap` states the no-heap requirement over that entry's execution closure [MOD-17]; entries of one graph share its modules and proofs and impose no requirement on one another.
Its fresh entry name and registered module are judged in graph formation, and the function it names in the resolution stage [DIAG-4].
Rejection: [MOD-9] at the declaration, the entry, payload the failed condition.

[MOD-17] No component of the call graph of the execution closure of an entry that states the no-heap requirement [MOD-9] introduces a requirement of the heap.
The closure is the entry function and every function its checked body reaches through its calls, in every branch, each as the concrete instance the call selects [FN-2]; an instance's body calls the function-kind actuals it names, and an erased proof annotation calls nothing. Definitions the closure does not reach impose nothing on the entry.
A function of the closure uses the heap on its own when its body calls a heap-allocating operation [PROG-5], or when the concrete type of one of its parameters, its results, or a value its body evaluates, binds or releases holds, as itself, a field, a payload field or an element at any depth, private fields included, a type whose own storage is on the heap [TYPE-12], since releasing such a value frees heap storage [STOR-3]. It requires the heap when it uses the heap on its own or calls a function that requires it.
A component of the closure's call graph introduces the requirement when its functions require the heap and no function of another component that they call does.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [MOD-17] at the declaration, the first function that uses the heap on its own, in a breadth-first walk from the entry, of the first introducing component that walk reaches, payload the call path from the entry.

[MOD-10] The standard library is one package that the toolchain supplies, judged by the rules of this chapter as every package is, and every other package names it `std`.
It is a graph record and the records of the modules it registers, in whose records `pkg` names the standard library itself. In every other package `std::a::b` is the module the standard library's graph registers as `pkg::a::b`, and a standard library record's logical path is its path below the standard library's root after the component `std`.
A `std` prefix in a standard library record, a registered or entry path that begins with `std`, and a `std` dependency that names no standard library module each fail this rule.
The standard library's graph binds no package [MOD-11].
A module program selects the standard library modules its packages' rows list, and a source bundle those its records name by a `std` path; each selected module selects its dependencies in the standard library's graph. The bound unit orders the program's modules first [MOD-2], then its bound packages' modules [MOD-11], then the selected standard library modules in the standard library's row order, so a program record's ordinal never depends on which packages or standard library modules it selects.
A standard library module's verdict depends only on the standard library's records and graph and the prelude [MOD-8], never on the program that selects it, and a check or composition reads a standard library module's records only when it selects that module.
The host modules are the standard library modules that appendix B gives [PRE-2]; every other standard library module is written in Whitefoot and checked as every module is.
Its graph paths and dependencies are judged in graph formation, and a std prefix in a standard library record in the resolution stage [DIAG-4].
Rejection: [MOD-10] at the use, the path, payload the failed condition.

[MOD-11] A package binding binds its IDENT, in its graph's package alone, to the one package its relative location reaches, and a graph binds each IDENT and each package at most once, with no cycle of bindings.
Its STRING's value is a relative location: one or more components separated by exactly one `/`, each `..` or a logical path component [BUILD-1]. The bound package's root is the directory the host reaches from the binding graph's package root by following those components in order, a symbolic link on the way being followed as the host follows it, and its graph record is the `modules.wfg` in that directory. A STRING whose value is not a relative location fails this rule.
A package is its root directory: bindings whose locations reach one directory, from whichever graphs they are written in, bind one package, whose modules, declarations and types are the same whichever name each binding gives it.
The package order of a module program is its own package and then each bound package in the order a depth-first walk first reaches it. The walk starts at the program's own package, visits each graph's bindings in written order, and on reaching a package it has not reached before reads its graph record and walks that graph's bindings before returning.
A binding that repeats an IDENT or a package of its graph fails this rule, and so does a binding that reaches its own graph's package or a package whose bindings the walk is still visiting, since it closes a cycle of bindings.
A bound package's graph is judged by the rules of this chapter as every graph is, its entries as [MOD-9] states.
A bound package's record's logical path is `package/`, the package's label, `/` and the record's path below the package's root [MOD-2]. Labels are given in binding order, the bindings of each graph in package order and within a graph in written order: a package takes the IDENT of its first binding, or, when a package labeled before it already has that label, the IDENT followed by `.` and the least decimal integer from 2 that no label given before it uses. A label names the package in no source record, and `package` is a fixed grammar atom [FORM-3], so no module directory of a program's own package has that name.
This rule is judged in graph formation [DIAG-4].
Rejection: [MOD-11] at the declaration, the package binding, payload the failed condition.

[MOD-16] A name that a graph binds to a package [MOD-11] is visible in that graph's package alone, never in a package the binding reaches, and a dependency rooted at it names a module of the bound package.
In that graph a dependency rooted at it, `name::a::b`, names the module the bound package's graph registers as `pkg::a::b`, and `name` alone names its root module; a dependency rooted at an IDENT the graph binds to no package, or naming no module of the bound package, fails this rule. In that package's records the name is a module prefix [MOD-4, MOD-5].
This rule is judged in graph formation [DIAG-4].
Rejection: [MOD-16] at the use, the module path, payload the bound name and the path.

## 6. Types and type properties

This chapter owns types, the type property table, name resolution, generics and constants.

### Types

[TYPE-1] A primitive type is one of the eleven types that a keyword of the grammar names [GRAM-3], each of the class and the width in bits that the table below gives.

| Production keyword | Class | Width in bits |
| --- | --- | --- |
| `i8` | signed integer | 8 |
| `i16` | signed integer | 16 |
| `i32` | signed integer | 32 |
| `i64` | signed integer | 64 |
| `u8` | unsigned integer | 8 |
| `u16` | unsigned integer | 16 |
| `u32` | unsigned integer | 32 |
| `u64` | unsigned integer | 64 |
| `f32` | float | 32 |
| `f64` | float | 64 |
| `unit` | unit | none |

An integer type is a primitive type of a signed or an unsigned integer class, and a float type one of the float class; the range of each integer type and the format of each float type are those of its rows of the operation table [OP-17].
A primitive type is named by its lowercase keyword, the convention by which the unit keyword also names the unit type's one value [FORM-5].
The truth-value type and the prelude's other enums are prelude declarations [PRE-1], not primitive types.
Rejection: none.

[TYPE-2] A struct or enum declaration [GRAM-2] declares one nominal type, whose value holds, for a struct, one value of each declared field in declaration order, and, for an enum, exactly one of its variants with one value of each of that variant's payload fields; its modifiers state the properties below.
A declaration carries at most one capability modifier: `nodrop` removes drop and copy from its type, so that no scope drops a value of it [PROV-6], and `nocopy` removes copy alone, even where every part could be copied; neither changes a part, a layout or a construction, and the Copy and Drop cells read them [TYPE-12].
The variants of one enum are the values that one storage holds, one at a time.
A struct declaration may carry `opaque`, written before its capability modifier [GRAM-2]: an opaque struct has fields, and no construction or destructuring that a program writes names it. Its fields follow the ordinary field, ownership and release rules, and a consumption of a field it owns consumes its owner, as every such consumption does [WIN-3].
A value of an opaque struct is formed only by a definition the build supplies: a construction record [OP-13] or another prelude function [PRE-1] forms the prelude's opaque structs, and a function of a host module those of the host modules [PRE-2], so an opaque struct that a program declares has no value.
A field may carry `readonly`, and a source field carries it only together with `public` [MOD-6]. Inside the module that declares a source struct its readonly field is an ordinary field; outside that module, and everywhere for a field the prelude declares, no place that ends at or passes through a readonly field or a measure [MSR-1] is written, neither as an assignment's target [SET-1] nor as an argument at a reference parameter whose callee's row writes it [EFF-5].
A construction gives a readonly field its value as it gives every field [GRAM-8], a construction outside the declaring module supplying none [MOD-5], and an assignment of the whole value that holds the field replaces it; its value otherwise changes only through a prelude function whose row writes it [PRE-1, OP-10], and a row may name a readonly field among its writes, since a row reports every change its callees make [EFF-2]. `readonly` states that a field is not assignable, not that its value is constant.
A nominal type is never among its own proper owned parts [OWN-15] other than below a part whose Layout ceiling cell is a pair, whose parts enter no sequence [OP-9], since the pair of its Layout ceiling cell [TYPE-12] would otherwise be read from itself, an element type's pair being read at a constant capacity of zero too. Such a cycle is the chain of fields and payload fields that reaches the type from itself, and it is judged at each instance [FN-2], so a generic nominal written with the declaring type as its argument is judged at that instance. In the declarations below the cycle passes through `x` and `p`, and condition 4 is reported at `p`, whose written type names `S`, while `x`'s names only a type parameter:

```
struct P<T> { x: T; }
struct S { p: P<S>; }
```

The rejected conditions, each judged in the semantic stage [DIAG-4]:

1. a construction whose type name names an opaque struct, at the construction;
2. a struct destructuring whose type name names an opaque struct, at the destructuring statement;
3. a place through a readonly field that is not ordinary where it is written, or through a measure, written as an assignment's target or as an argument at a reference parameter whose callee's row writes it, at that target place or that argument;
4. a nominal type among its own proper owned parts other than below a part whose Layout ceiling cell is a pair, at the first field or payload field, in source order, on that cycle whose written type names a nominal type of the cycle.

Rejection: [TYPE-2] at the failed condition's site, payload the condition and the opaque struct, the field or measure, or the cycle's nominal types in order, with a repair [DIAG-5].

[TYPE-3] Every type, reference kind and effect row has one canonical, finite source spelling, and writing it requires no compiler execution [GRAM-3, EFF-1].
A capability modifier and a capability bound are properties of a declaration, not parts of a type's name: two instances of one nominal have one name whether or not its declaration carries a modifier, and no name spells a capability, which a type's row gives [TYPE-12].
Rejection: none.

[TYPE-4] No value converts implicitly: every value has one exact type, and a value of one numeric type becomes a value of another only through an explicit call of a conversion row of the operation table [OP-17].
Rejection: none.

[TYPE-8] A reference kind is no type: a parameter whose type the grammar writes after the reference marker is of a reference kind [GRAM-3], and a form whose Placement cell is `none` [TYPE-12] is written only as the referent of such a parameter's kind.
The three reference kinds are distinct: to one referent, to a contiguous run of elements, written in brackets, and to a run of elements that may cross page boundaries, written with the name of the form whose Placement cell is `none` and whose Reference origin cell is `run` [REF-4]; two references agree in kind exactly when they are of one kind with one referent or element type.
That name is a prelude declaration of the nominal-type domain [PRE-1, TYPE-6] that denotes no type and declares no constructor, and it is written with exactly one type argument, an ordinary type.
A reference kind is a parameter's, a function parameter's signature included, and a binding whose initializer forms a reference takes that kind [REF-1]; no field, payload field, element, entry, content of a cell, result or type argument is of a reference kind, at any depth and after substitution [FN-2], since the grammar writes none there and no type argument is one [GRAM-3].
So every aggregate holds only owned values and no reference hides in a stored or generic part [EXEC-1], and the escape of a reference is [REF-3]'s.
A form whose Placement cell is `none` written in any other position, a field's, a payload field's, a result's, a value parameter's or a type argument's, is rejected in the semantic stage [DIAG-4].
Rejection: [TYPE-8] at the complete type that writes the form, payload the form and the position it is written in, with a repair [DIAG-5].

### The type property table

[TYPE-12] Every type form has one row of the type property table, and a rule names a type only through a property in that row.
A row's Type form cell names type forms, each written in code with its arguments, or names a class of types in words, and a row may name several forms whose other cells are the same.
A type a row names takes that row, and a type no row names takes the row of its class, so every type has exactly one row; the fieldless opaque structs of the host modules are named by the row of appendix B, whose table has this table's header.
In a form, `T` and `V` stand for its type arguments and `N` for its const argument; a form written with `N` has constant capacity, and the same form written without it has the capacity its construction gives it [OP-13].
Each other cell is one value of its column or several joined by `; `, and the table of values gives each column's values and the one meaning of each; in a value, `N` stands for a decimal number. A cell holds a value when it is that value or has it among its values, and a shared-access cell is filled when it holds `shared handle`, `one-word cell` or `host handle`.
A cell of a generic form is read at the form's arguments, so each instance takes the cells its own arguments give it.
A property given by parts holds of a type exactly when the row and the declaration of every type reached through its parts, the type itself among them, admit it, a type met again adding no condition.
A type's element type is the type its Parts cell names as elements, and a cell is a type whose Parts cell is `content owned`.

| Column | Value | Meaning |
| --- | --- | --- |
| Parts | `none` | No step is below a place of the type, so the type is its one owned part [OWN-15]. |
| Parts | `fields owned` | Each field step selects that field's type, an owned part [OWN-15]. |
| Parts | `payload fields owned` | Each payload step selects the type of that payload field of its variant, an owned part [OWN-15]. |
| Parts | `elements owned` | The index steps of its Subscript cell select its element type `T`, an owned part [OWN-15]. |
| Parts | `content owned` | The field step `inner` selects its content type `T`, an owned part [OWN-15], held in its cell's storage. |
| Parts | `entries owned` | Each index step selects the entry under one key, of type `Option<V>`, an owned part [OWN-15]. |
| Parts | `state reached` | The handle names a shared object, whose state of type `T` is a root of its own [EXEC-2] and no owned part. |
| Parts | `value reached` | The handle names a frozen object, whose value of type `T`, read as the readonly field `inner`, is a root of its own and no owned part, and which nothing writes [SHARE-1]. |
| Parts | `entries reached` | Each index step selects an entry, of type `Option<V>`, of the keyed collection whose subscript formed the reference [PRE-1], which is no owned part of the reference. |
| Parts | `elements reached` | Each index step selects an element of type `T` of the storage the reference names [REF-1], which is no owned part of the reference. |
| Parts | `by argument` | Its argument's, in each instance [FN-2]. |
| Copy | `yes` | The type has copy. |
| Copy | `no` | The type does not have copy. |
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
| Subscript (slot map injective; contiguous) | `entry offset` | A subscript takes a `u64` offset, owes that it is below the base's `len`, and selects the entry under the key at that offset of the key set whose place formed the reference [PRE-1], a place of type `Option<V>`. |
| Subscript (slot map injective; contiguous) | `key` | The type holds an entry under every key: a subscript takes as its offset a byte-run reference `&[u8]` or a key-set place [OP-4] and owes nothing; a byte-run reference selects the entry under the bytes it names, a place of type `Option<V>`, and a key-set place forms a reference of kind `&Entries<V>` to the entries under the set's keys [PRE-1]. |
| Subscript (slot map injective; contiguous) | `segment offset` | A subscript takes a `u64` offset, owes that it is below the base's `len`, and selects one segment, a run of its elements [REF-4]; a second index step, a subscript of that run, selects an element. |
| Subscript (slot map injective; contiguous) | `page` | Its slots are kept in pages of B slots, B being the page length of [OP-13]: slot i is slot i mod B of page i div B. The selector `pages` and a `u64` offset, which owes that it is below the page count, select one page, a run of its elements [REF-4]. |
| Subscript (slot map injective; contiguous) | `injective` | Distinct offsets below `len` select distinct slots, or, for entries, the entries under distinct keys, a key set's keys being distinct [PRE-1]: the slot map [WIN-1] is injective there, a definition proved from what the Measures cell states of `len` in every state, so disjoint ranges of offsets select disjoint storage and no occurrence owes it. |
| Subscript (slot map injective; contiguous) | `contiguous` | Consecutive offsets select adjacent slots, so a range of offsets selects one contiguous extent of storage. |
| Measures | `none` | The type has no measure. |
| Measures | `len constant` | The readonly field `len`, the number of its elements, which equals its const argument in every state. |
| Measures | `len exact` | The readonly field `len`, the number of its elements, of its segments or of the entries it names, in every state at most the capacity of the same value where the type's row gives a `cap` measure; exact: every operation that writes it publishes its value [OP-17]. |
| Measures | `len bounded` | The readonly field `len`, the number of its keys; bounded: an operation that writes it may publish only a two-sided range of it [PRE-1]. |
| Measures | `cap constant` | The readonly field `cap`, the number of its slots, which equals its const argument in every state. |
| Measures | `cap exact` | The readonly field `cap`, the number of slots its construction or its last growth gave it; exact. |
| Measures | `head bounded` | The readonly field `head`, its window origin [WIN-1], in every state at most the capacity of the same value; bounded: the Result facts of the operations at its front give only a two-sided range of it, and the value it holds after one is the one that row's Result value cell gives [OP-17]. |
| Measures | `bytes bounded` | The readonly field `bytes`, the heap bytes its storage holds, unused capacity included, which its release gives back; bounded: an operation that grows that storage may publish only a two-sided range of it [PRE-1]. |
| Measures | `run len` | The length of the run, the number of its elements; exact, and declared by no field. |
| Measures | `page count` | `pages.len`, the number of its pages that hold an element: `len` divided by the page length B of [OP-13], rounded up; in every state zero where `len` is zero, above zero where `len` is above zero, and at most `len`; declared by no field. |
| Release does work | `no` | Its release does no work [EXEC-6]. |
| Release does work | `parts` | Its release does work exactly when that of one of its proper owned parts' types does and a value of it can hold that part, a form of constant capacity zero holding no element; the walk of [STOR-3] releases its parts, and it has no action of its own. |
| Release does work | `parts, then cell` | Its release does work: after the walk of [STOR-3] has released its content, its action frees its cell unless the content is in static storage. |
| Release does work | `parts, then pages` | Its release does work: after the walk has released its elements, its action frees each allocated page. |
| Release does work | `parts, then storage` | Its release does work: after the walk has released the value each entry holds, its action gives back the storage the runtime holds for it. |
| Release does work | `storage` | Its release does work: its action gives back the storage the runtime holds for it. |
| Release does work | `handle` | Its release does work: its action ends the handle [EXEC-2], and the walk never enters the object the handle names. |
| Release does work | `by bound` | Its release does work unless its bound grants copy [FN-2]. |
| Release does work | `-` | The column does not apply, as for Copy. |
| Settles once | `yes` | The state of a shared object of the type changes at most once, and only by a function of the host module that declares the type, so an atomic statement may name the object beside another [SHARE-2]. |
| Settles once | `no` | Nothing bounds how often such a state changes. |
| Settles once | `by host table` | The `yes` or `no` that the table of the host module declaring the type gives it [PRE-2], and `no` for a type no such table names; the cell holds that value. |
| Settles once | `-` | The column does not apply, as for Copy. |
| Shared access (shared handle; one-word cell; host handle) | `none` | The cell is not filled: no value of the type is a handle through which another strand or the host changes what it names. |
| Shared access (shared handle; one-word cell; host handle) | `shared handle` | The value is a handle to a shared object, whose state the atomic statements on that object write [SHARE-2]. |
| Shared access (shared handle; one-word cell; host handle) | `one-word cell` | The value is a handle to a one-word cell, whose verdict its claims write, each a shared effect [SHARE-3]. |
| Shared access (shared handle; one-word cell; host handle) | `host handle` | The value is a handle to an object of the host, which the host functions given it read and write [HOST-2]. |
| Shared access (shared handle; one-word cell; host handle) | `by argument` | Its argument's, in each instance. |
| Shared access (shared handle; one-word cell; host handle) | `-` | The column does not apply, as for Copy. |
| Layout ceiling | `(N, N)` | Its size ceiling and its alignment ceiling, in bytes; its parts enter no sequence [OP-9]. |
| Layout ceiling | `fields in sequence` | The sequence rule [OP-9] over its fields' pairs in declaration order. |
| Layout ceiling | `tag then payloads` | (1, 1) when no variant has a payload field and there are at most two variants, (4, 4) when none has one and there are more, and otherwise the sequence rule over a (4, 4) tag followed by every variant's payload fields in variant and field declaration order. |
| Layout ceiling | `elements repeated` | Its element type's pair repeated once for each slot of its constant capacity, that pair being read at every capacity, zero included. |
| Layout ceiling | `elements repeated, then a word` | The sequence rule over that repeated block followed by one (8, 8) word, its length. |
| Layout ceiling | `elements repeated, then two words` | The sequence rule over that repeated block followed by two (8, 8) words, its length and its window origin. |
| Layout ceiling | `by argument` | Its argument's, in each instance. |
| Layout ceiling | `-` | The column does not apply, as for Copy. |
| Reference origin | `none` | No range step forms a reference over a place of the type [REF-4]. |
| Reference origin | `range` | A range step over a place of the type forms a contiguous range reference `&[T]` [REF-4]. |
| Reference origin | `run` | A range step over a place of the type forms a run reference `&Run<T>`, which may cross page boundaries [REF-4]. |

| Type form | Parts | Copy | Drop | `==` | Placement | Storage | Subscript (slot map injective; contiguous) | Measures | Release does work | Settles once | Shared access (shared handle; one-word cell; host handle) | Layout ceiling | Reference origin |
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
| an opaque struct with fields that no row names | fields owned | by parts | by parts | by parts | any but const item | inline | none | none | parts | by host table | none | fields in sequence | none |
| a fieldless opaque struct that no row names | none | by parts | by parts | by parts | any but const item | inline | none | none | no | by host table | none | (32, 16) | none |
| `Array<T, N>` | elements owned | by parts | by parts | by parts | any | inline | offset; injective; contiguous | len constant | parts | no | none | elements repeated | range |
| `Array<T>` | elements owned | no | by parts | no | cell content | in a cell; static at capacity 0 | offset; injective; contiguous | len exact | parts | no | none | (16, 8) | range |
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
| `Entries<V>` | entries reached | by parts | by parts | by parts | any but const item | runtime | entry offset; injective | len exact | no | no | none | (24, 8) | none |
| `DecisionCell` | none | by parts | by parts | by parts | any but const item | runtime | none | none | handle | no | one-word cell | (8, 8) | none |
| the run a `&[T]` names | elements reached | - | - | - | none | - | offset; injective; contiguous | run len | - | - | - | - | range |
| the run a `&Run<T>` names | elements reached | - | - | - | none | - | offset; injective | run len | - | - | - | - | run |
| a type parameter | by argument | by bound | by bound | by bound | by argument | by argument | none | none | by bound | no | by argument | by argument | none |

Rejection: none.

[TYPE-9] A value takes only a place its type's Placement cell admits [TYPE-12], and a type argument takes, in each instance, every place its parameter takes in the instantiated declaration's signature and body [FN-2].
The places are a binding, a value parameter, a result, a field, a payload field, an element, an entry, the content of a cell, the state of a shared object, the value of a frozen object, an operand of an exchange [OP-11] and a const item [CONST-2], and a form's type parameter takes the place its Parts cell gives the part of that type [OWN-15]: a field, a payload field, an element, an entry, the content of a cell, the state of a shared object or the value of a frozen object.
A reference kind takes no place [TYPE-8], so a reference may name a referent of any type.
A move of a value whose type takes only the content of a cell is refused at the consumed place, since the moved value would take a place that is not a cell's content.
The type reported is the type itself where its own cell refuses the place, and otherwise the first refused part, its parts taken in declared order and each part's own parts before the next part.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [TYPE-9] at the complete `type`, at the complete `targ` for a written type argument, at the complete `call` for a type argument its operand supplies, or at the complete consumed `place` for a move, payload the type, the place it would take and the places its Placement cell admits, with a repair [DIAG-5].

[MSR-1] The measures of a type are those its Measures cell names [TYPE-12], each read by value at a place of the type [OP-15], and a measure of a place is a term of the relation language [REL-1].
A measure that a readonly field declares is that field; a measure that no field declares, a run's length or a page count, is read in the same form and is no place, so a borrow whose complete place selects one is refused and the measure is read by value.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [MSR-1] at the complete `place` of the borrow, payload the measure, with a repair [DIAG-5].

[TYPE-10] A window part and the page selector are names that rules read, not declarations: each occupies no declaration domain, reserves no spelling, and is admitted only where a rule that reads it states.
The window parts are the four that [WIN-2] names, selected by the window type of the place they follow; effect rows and the overlap judgment read them [EFF-1, OWN-7], and a binding, a field of another type or a label may carry the same spelling.
The page selector `pages` follows a place whose Subscript cell holds `page` [TYPE-12]: its length is a measure read [MSR-1], it is the base of a page subscript [OP-4], and it is a step of a page-selection effect path [EFF-1].
A read, a borrow and a write of a window part, and every other use of the page selector, are rejected in the semantic stage [DIAG-4].
Rejection: [TYPE-10] at the complete `place` that names the part or the selector, payload the name and its use, with a repair [DIAG-5].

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
Both operands have one exact type, the operand-derived type the operation table's agreement selects [OP-7], which for a nominal type is that nominal type and never another of equal representation, and for a type parameter is that one live parameter; a pair whose type is not an equality type has no row [OP-7], and the repair [DIAG-5] names the first field, payload field or element type, in declaration order, that is not one. A place operand is read without being consumed, as every equality type is copy.
Both operations are pure and total: after normal operand evaluation they read only the two values, evaluate no function, trap never and convert nothing. The order in which the parts of the two values are compared is not specified and is not observable.
Lowering compares the held variant and then the fields, payload fields or elements this rule names. It never reads padding or storage no variant of the held value owns [STOR-6]. A comparison of whole representations is a lowering of a type only where it gives this rule's answer on every value of that type.
The ordering operations compare integers only [OP-17].
Rejection: none.

### Typing and assignment

[TYPE-7] A read through a reference is written: the referent step after a place whose selected kind is a reference [TYPE-8] denotes the place that reference names, and no other construct reads, consumes or writes through a reference [TYPE-4, META-2].
After a reference to one referent of type T, the step denotes a place of type T [GRAM-5], which a use copies when T has copy and consumes when it does not [OWN-16].
After a reference to a run, the step denotes the run of elements that the reference names [REF-4], which is admitted only as the base of an element subscript [OP-4], of a range step [REF-4] or of its length measure [MSR-1].
The rejected conditions, each judged in the semantic stage [DIAG-4]:

1. a reference binding used where a value of its referent type is required, at the place that names it;
2. a run referent used other than as one of those three bases, a borrow of the complete run included, at the complete place;
3. a referent step after a place whose selected kind is no reference, a cell included, at the complete place;
4. an assignment whose target is a reference variable and whose right side forms no reference, at the target place, since only a reference that the right side forms rebinds a reference variable [REF-1].

Rejection: [TYPE-7] at the failed condition's site, payload the condition and the place's kind or type, with a repair [DIAG-5].

[TYPE-5] Every expression produces exactly the mode and type that its position fixes, with no conversion [TYPE-4], and every binder's mode and type are derived within its statement from its initializer alone, never written and never inferred.
A binder takes its initializer's mode and type: an ordinary initializer's expression is self-typed, since an operand is a typed atom, a call is typed by its callee's boundary [FN-1] or by its row of the operation table [OP-17], a literal carries its suffix [FORM-5], and a construction names its nominal and writes the nominal's arguments; a forwarding initializer gives the owned success payload [ERR-3]; a value initializer gives the mode and type its deliveries agree on [GIVE-2]; a binder list takes its call's results, binder i the mode and type of result ordinal i [FN-1]; and a struct destructuring's binders take their fields' declared types after substitution, with owned mode [OWN-13]. A binder whose initializer forms a reference takes that reference kind instead [REF-1].
This is reconstruction, not inference: no binder's mode or type depends on a later statement, an expected type or a use, and no two derivations disagree [FORM-1].
A call whose callee resolves to a struct or a variant [TYPE-6] is a construction, which gives a new value of that struct or variant holding the value written for each field. It writes a generic nominal's type, const and function arguments directly after the nominal's name, a prelude enum's included, because a construction never consults an expected type [TYPE-6], and it is an expression, never the call that an expression statement or a binder list requires.
A boundary states what it fixes, and nothing at a use infers it: a signature its parameters' kinds and its results' modes and types [FN-1], a construction and a call their field and parameter names [GRAM-8], a call of a generic function its arguments [FN-2], and a call of a row of the operation table whose types no operand gives, a conversion's source and destination types among them, those types as its written arguments [OP-7]. Field and parameter names are redundant explicit facts, checked and never chosen.
A field suffix selects a field that its base's type declares, a measure that its Measures cell names included [MSR-1], and its place has that field's declared type after substitution [FN-2].
An argument takes its parameter's declared mode and type after substitution, a construction's field value its field's declared type, an assignment's right side the owned mode of its target's selected type [SET-1], a counted loop's endpoint the owned unsigned integer type of width 64 [TYPE-1], which is its binder's mode and type [GRAM-13], a range's endpoint that same type [REF-4], a match's scrutinee an enum or an integer type [GRAM-12], and an operand to which its family's rows give one type the exact type of the first such operand in written order, the agreement that [OP-7] requires; a returned value and a delivery are judged by [FN-1] and [GIVE-2].
The lookups of a type name and of a place base are this rule's [TYPE-6]: a type name admits a primitive type or an ordinary type of the nominal-type domain, and a place base a runtime value binding, a contract definition, an admitted result binder [REL-3], a named const or a const generic, so an absent const generic is a place base's failed lookup [MSR-6].
The rejected conditions:

1. a type name whose lookup fails, in the resolution stage, at the use, with [TYPE-6]'s lookup payload;
2. a place base whose lookup fails, in the resolution stage, at the use, with [TYPE-6]'s lookup payload;
3. a field suffix that names no field of its base's type, in the semantic stage, at the use;
4. an expression whose mode or type differs from the pair that its position fixes, in the semantic stage, at that expression, payload the expected and the actual mode and type; where [TYPE-7] rejects a reference binding used as a value, this condition forms no rejection;
5. a binder list whose count differs from its call's result count, or whose callee declares one result, in the semantic stage, at the call, payload the written count and the callee's results;
6. a construction whose nominal's arguments are written after the `::` with which a call of a generic function writes its arguments, are absent where the nominal is generic, or, after expansion [FN-3], differ from the nominal's parameters in count or in kind at any corresponding position, in the semantic stage, at the construction;
7. a construction where an expression statement or a binder list requires a call, in the semantic stage, at the construction;
8. a construction that writes a variant after a type name, where the name is no source enum's or its enum declares no variant of that spelling, in the semantic stage, at the construction, payload the type name and the variant's spelling.

Rejection: [TYPE-5] at the failed condition's site, payload the condition and the fields that the condition names.

[SET-1] An assignment evaluates its right side, then its target place, and then stores the right side's value into that place once, and it is admitted exactly when its target is a writable place of a binding in scope.
The right side is evaluated first, on the normal continuation of the statement's entry, under its ordinary judgments [TYPE-5]. The target is then resolved and evaluated in the state the right side left, from its base outward, each subscript's base before its offset atom, without reading or consuming the value stored there [OWN-1]; a field step evaluates nothing. The one store then commits.
At run time the right side is evaluated once, then each target component once, then the store, and nothing evaluated for the target is carried across the right side.
Every judgment of target evaluation is made in the state that the right side leaves: the conditions below, each subscript's bound [OP-4] and the validity of each reference the target is reached through [REF-2]. An assignment that is no in-place update [OP-12] therefore means exactly binding its right side to a fresh name and assigning that binding, consumed, or copied when its type has copy.
The target resolves to a binding in scope by the lookup of its base [TYPE-5], and an assignment declares nothing.
This rule judges a target that holds a value, of selected type T, whose right side is of owned mode and type T [TYPE-5]; an assignment to a reference variable rebinds it when its right side forms a reference [REF-1] and is rejected otherwise [TYPE-7], and this rule forms no rejection for it.
A target is writable-rooted when it is rooted in an owned value binding or in the state of a shared object [SHARE-1], or is the referent of a reference parameter whose declared row writes that place, or a place below it [EFF-1, EFF-5], or the referent of a local reference variable whose named path is writable-rooted; a field step or a subscript keeps the condition of its base.
A writable-rooted target is writable exactly when its root is live or it is the complete owned binding, which the store reinitializes [OWN-17].
A place rooted at a const item is never writable [CONST-2], a place through a readonly field or a measure is [TYPE-2]'s, and where either rule rejects the target this rule forms no rejection. A counted loop's binder is never a target.
On a successful target evaluation the store writes the value once into the target. The old value's disposition at the store is [WIN-4]'s, and the store derives no other release, finalizer or cleanup edge [STOR-3]; the new value occupies the same place, the target's root is live after the store, and a live target keeps its previous value until the store.
The checked program keeps the right side, the target's exact path with each check its evaluation needs and its liveness and writability judgments, made after the right side, and the one store [DIAG-2].
The rejected conditions, each judged in the semantic stage [DIAG-4]:

1. a target rooted at a counted loop's binder;
2. a target that is not writable-rooted;
3. a writable-rooted target whose root is dead and that is not the complete owned binding.

Rejection: [SET-1] at the target place, payload the condition, the class of the target's root and the classes that are writable.

### Name resolution

[TYPE-6] Every name a program writes resolves, by its grammar role alone, to the one declaration that role admits in the one domain it selects, visible where the name is written; no inferred type or expected result takes part.

| Domain | Declarations | Uses |
| --- | --- | --- |
| lexical name | top-level functions, named consts and prelude functions [PRE-1]; a generic list's function parameters and const parameters; parameters, result binders, local bindings, binder-list binders, destructuring and arm field binders, counted-loop binders, atomic-statement binders [SHARE-2], contract definitions and range-clause variables [REL-3] | a callee name; an unqualified function argument and a binding entry's function; a const argument's name; a const value's name; an integer arm header's name; a place base; a certificate's multiplicity name |
| nominal type | source struct and enum names; interface and binding group names; prelude nominal types and the name of the form whose Placement cell is `none` [TYPE-8]; type parameters, which overlay this domain while live | a type name; a generic numeric literal's suffix; a written type argument; a group use |
| constructor | each source struct's constructor, under its struct's spelling, an opaque struct's included [TYPE-2]; prelude variants, each a struct constructor or an enum variant | the type name of a construction, of a const value's construction and of a struct destructuring |
| built-in bound | the integer, float and equality bounds [PRE-1] | a type parameter's bound |
| label | the label of a loop or of a counted loop | the label of a break or a continue |
| invariant name | the names of header invariants, local invariants and range clauses other than a type's [REL-3] | a named certificate step's lexical lookup [PRF-2] |

A source struct's declaration is one declaration event that adds its nominal type and its constructor under one spelling, and the two do not collide, since the grammar tells a type position from a construction.
An enum adds only its nominal type, and each source variant belongs to its enum: a variant construction writes the variant after its enum, as `E::V(...)` or `E<args>::V(...)`, directly, behind a module prefix [MOD-5] or through an alias [MOD-4], and a prelude variant is written alone.
Each of the nominal-type, constructor and built-in-bound domains holds a spelling once, and spellings do not collide across them; interface and binding group names share the nominal-type domain's collisions and are neither types nor constructors.
Construction and matching never consult an expected type: a construction names its struct, its prelude variant or its variant's enum, and an arm's or a route's variant name reads the type that its scrutinee or its result already has, after substitution.
A declaration is visible as the table below gives; a declaration's type parameters, parameters, fields, payload fields and variants are owner-local and enter only their owner's tables.

| Declaration | Visible |
| --- | --- |
| a top-level declaration of a module: a function, a struct with its constructor, an enum, an interface or binding group, a named const | throughout the records of its module that [MOD-3] selects, independently of record and item order |
| an alias | throughout its own record [MOD-4] |
| a prelude declaration | in every module, its records contributed in the order [PRE-1] gives, with no source event or node |
| a type parameter | from its name through the rest of its declaration's generic list, header and body |
| a const parameter | after its complete parameter, through the rest of its declaration |
| a function parameter of a generic list | after its complete signature, through the receiving declaration's remaining header and body; its own parameters and relations stay in its signature |
| an interface member | nowhere by an unqualified name; a qualified member call selects it [FN-5] |
| a function's parameter | after its complete parameter, through the function's contract and body |
| a parameter of a function parameter's signature | after its complete parameter, through that signature's effect row and contract, never in a sibling member or in the receiving body |
| a result binder | in its signature's postconditions [REL-3] |
| a contract definition | after its complete definition, through the later definitions and clauses of its contract [REL-3], never in the body |
| a local binding, a binder list's binder and a struct destructuring's binder | after the complete statement that declares it, through the end of its block |
| an arm's field binder | in its arm's body, after the complete binder list |
| a counted loop's binder | after its complete binding, both endpoints included, through the loop's header invariants and body |
| an atomic statement's binder | in its guard and its block [SHARE-2] |
| a loop's label | in that loop's body, a counted loop's label not in its binding or its header |
| a header invariant's name | throughout its loop's body, every name of one header at once, never in the header or before the loop |
| a local invariant's name | after its complete statement, through the rest of its block and its nested blocks |
| a range clause's variable and its name | as [REL-3] gives |

So a contract definition names parameters, named consts, live type and const parameters and earlier definitions, never itself or a later one; a body binding may take a result binder's spelling, which is not visible in the body; and adding, removing or changing a loop label changes no invariant's binding.
An invariant name never denotes a runtime value, a place, an ownership object, a label or a callable.
The lexical name domain has two use classes: callables, which are top-level functions, a generic list's function parameters and prelude functions, and values, which are its other entries; a module alias is in both, and any other alias in its target's class [MOD-4]. Every other domain is one use class.
Two declarations compete when they have one spelling and one domain and either share a use class or both enter one module's inventory [MOD-3], so a binding may take a function's spelling and each use selects the declaration its role admits. A type parameter competes with every live entry of the nominal-type domain, interface and binding groups included, and constructor and built-in-bound spellings take no part.
Two competing declarations in one module's inventory, in one record's alias header or in one scope are a redeclaration of the later one, the names of one loop header being one scope, and so are two fields of one struct, two payload fields of one variant and two variants of one enum with one spelling; declarations of unrelated owners never compete.
A nested declaration may not shadow a competing declaration live where it is declared, a whole-module declaration or an alias whose item comes later in the source included, while disjoint expired scopes may reuse a spelling. Within one module, logical paths and record boundaries create no namespace: a module and a record's alias header are the only scopes above a declaration [MOD-3, MOD-4].
An occurrence of a name in one grammar position is a role of one class: a declaration, a result reservation, a lexical use or a deferred use.
A role is owned by the lowest production node whose selected right side directly contains the terminal that carries it, and a role reached only through a child production node is owned by that child, a terminal predicate such as a literal being no node.
A role occupies a complete name or literal terminal, or the suffix that names T in a generic numeric literal [FORM-5], whose spelling excludes the underscore and whose coordinate is the suffix's byte interval; that suffix is a lexical use of a type, and the literal's value stays the literal's judgment.
Within one owner node, the carriers of its roles are ordered left to right by their complete coordinates, carriers with identical coordinates in the class order declaration, result reservation, lexical use, deferred use, and a role's zero-based place in that order is its role ordinal.
The subtoken ordinal is zero for a role that covers its complete carrier and numbers an embedded name role from one in byte order, so the generic numeric suffix has subtoken ordinal one; no production gives one carrier both.
A role's coordinate is its complete token's interval, a sigil included, or the suffix's. Every role has exactly one owner, class, role ordinal and subtoken ordinal, and each role is one event, whose key is [DIAG-4]'s.
Each declaration event and each result reservation forms an inventory candidate for each of conditions 1 to 5 below that it meets, and the inventory stage reports, at the event with the least key [DIAG-4], the first condition it meets.
A field's and a payload field's declaration is one event that conditions 1 and 4 judge within its owner and that enters no lookup inventory; a function parameter's signature declares its parameters as declarations of that signature.
A result binder is a result reservation that conditions 1, 4 and 5 judge, one scope with its function's parameters, its other result binders and its contract's definitions, and a root only where [REL-3] admits it; a route's field binder is a result reservation that condition 1 alone judges, its freshness and its route's admission being [REL-5]'s, and a root only within its one postcondition [REL-3].
When the inventory stage succeeds, the resolution stage forms one lexical-use event for each lexical use, which fixes only the declaration or the operation family that the use names [OP-7]; the type and the bound of what it names are judged later.
The declaration classes, in this closed order, are function, function parameter, named const, const generic, value, generic type, nominal type, struct constructor, enum variant, built-in bound, interface, binding, label, invariant and operation family, and each use admits the ordered subset of them that the rule whose text states its role's lookup gives.
Where no other rule's text states a role's lookup, its admitted classes are these: a generic numeric literal's suffix admits what a type name admits [TYPE-5], and a written type argument that, an interface and a binding; a constructor-domain use admits a struct constructor and an enum variant; and a label a loop's label.
A use's candidates are the declarations of its spelling in its domain at the compilation root, together with the other declarations of its declaration-owner chain: every scope of its function, sibling and expired scopes included, so that a declaration out of scope is told from an absent one; for a parameter of a function parameter's signature, that signature and its enclosing declarations, never a sibling member's; a struct's, enum's, interface's or function's parameters only for that declaration and its descendants; never a local, parameter, generic or label of an unrelated declaration, and never a prelude declaration's owner-local parameter or field. A label's candidates are the labels of its function.
A lookup succeeds with exactly one visible admissible candidate, and a label's with exactly one enclosing loop that carries it; a use's spelling includes any sigil, and the generic numeric suffix's is the bare parameter name. This is resolution of declaration classes, not type checking.
A failed lookup is the rejection of the rule whose text states that role's lookup as its own condition, at the stage, site and payload that rule states, and for every other role this rule's conditions 6 to 8, a construction's and a route's type name, a label, a generic numeric literal's suffix and an integer arm header's name among them.
A collision whose judgment another rule's text states, as [REL-5] states the distinct invariant names of one type, is that rule's and forms no candidate here; this rule judges every other collision.
A deferred use resolves once its owner's type is known, and no domain's lookup judges it: an arm's or a route's variant name, a binding entry's member name, a qualified callee's member name, a field label of a construction, an arm or a destructuring, a field suffix's name, a payload suffix's variant and field names, a variant atom's variant name and each field named below an effect path's root, each judged by the rule that states its owner's member [GRAM-8, GRAM-12, TYPE-5, FN-3, FN-5, REF-1, REL-5, EFF-1].
A variant name in an admitted variant arm [GRAM-12] or a route resolves among its enum's variants, a source variant by its enum's owner-local lookup and a prelude variant by its constructor declaration; the route's variant and owner are [REL-5]'s, and a function parameter's expansion keeps its written declaration and application identities and forms no second spelling.
An unlabeled break or continue resolves to the nearest enclosing loop, ordinary or counted, and a labeled one by its label's lookup, past inner loops where need be. A loop label is an optional name, never the loop's identity: every loop has one structural identity, which the checker keeps as the resolved target.
The rejected conditions, conditions 1 to 5 judged in the inventory stage, conditions 6 to 9 in the resolution stage and condition 10 in the semantic stage [DIAG-4]:

1. a declaration in a role that [OP-7] covers whose spelling is a reserved name, at the declaration, payload the spelling, its role, its reserved class, operation name or mode word, and its ordinal in that class: an operation name's is the zero-based first occurrence among the distinct dotless spellings of the operation table [OP-17], read by rows from top to bottom and each row's spellings from left to right, and a mode word's is its place in the order wrap, defined, checked, sat, strict, nearest;
2. a field binder of an arm that is not fresh, its spelling being its paired field's, that of an earlier binder of the same list, or that of a competing lexical declaration live where the arm begins [GRAM-8], at the binder, payload its spelling, the field's, the earlier binder's origin and those declarations' origins in event order;
3. a declaration that competes with a prelude declaration, at the source declaration, reporting only its prelude conflicts when it also competes with a source declaration;
4. a redeclaration, at the later declaration;
5. a nested declaration that shadows a competing declaration live there, at the nested declaration;
6. a lookup whose candidates include one of an admissible class but no visible one, at the use, payload the spelling, the role, the admissible classes and every invisible admissible origin in event order;
7. a label lookup whose function has labels of its spelling but none on an enclosing loop, at the use, payload the spelling, the role and those labels' origins in event order;
8. a lookup with no visible admissible candidate where neither condition 6 nor 7 holds, at the use, payload the spelling, the role, the admissible classes and the available classes, those of the visible candidates of its spelling in the class order, possibly none;
9. an unlabeled break or continue outside every loop, at the construct;
10. an arm variant whose enum is not its scrutinee's, at the use.

The payload of conditions 3 to 5 is the spelling and its ordered conflicts, each conflict its domain, its declaration class and the conflicting origin, in the domain order lexical name, nominal type, constructor, built-in bound, label, invariant name, and within one domain the prelude declarations by their ordinal first and then the source declarations by event key; a struct's event may report nominal-type and constructor conflicts, in that order.
Rejection: [TYPE-6] at the failed condition's site, payload the condition, the spelling, the origins and the classes, where classes, this rule's field, holds the conflicts' domains and classes or the admissible and the available classes.

[MSR-6] A const generic is a value wherever a named const is: a place base admits an in-scope one [TYPE-5], and a relation admits it as a constant [REL-2].
A read of a const generic is a place base with no suffix, of its parameter's written integer type and owned mode, so [TYPE-5] judges each use as it judges every read, with no widening of another judgment; reading one performs no operation, allocates nothing and has the empty effect row.
A const generic is fixed at instantiation [FN-2], so a concrete instance reads a mathematical constant and the symbolic instance a symbolic constant [REL-2]; this rule adds a spelling and no fact.
It adds no shadowing hazard, since a const generic is a lexical declaration and a later binding of its spelling is a redeclaration judged before any use resolves [TYPE-6], and the absence of one is a place base's failed lookup [TYPE-5].
Rejection: none.

### Constants

[CONST-1] A const argument, the const alternative of a type argument [GRAM-3], is written by the production of the fence below, and it is admitted exactly when each of its names is declared with the integer type of the parameter it is written for and its value lies in that type's range.

```wf-ebnf CONST-1
const := ("[0-9]+" | IDENT) (infix_op ("[0-9]+" | IDENT))?
```

A const argument is written for a const parameter [GRAM-2], a constant capacity among them, the argument of a form whose Measures cell holds `len constant` or `cap constant` [TYPE-12]; P names that parameter's type, an integer type [TYPE-1] by condition 5.
A decimal literal in it is bare and read as a value of the unsigned integer type of width 64 [TYPE-1], and a name in it is an in-scope const generic, an interface's const binder [FN-3] or a top-level named const [CONST-2]: its lookup admits those classes and is this rule's [TYPE-6].
It is at most one operation over two terms, the shape that [GRAM-6] fixes for expressions, so composition is by a named const or a forwarded const parameter, with no precedence, associativity or parentheses; its operator is one of the five bare arithmetic spellings, since constant evaluation has no runtime overflow mode.
It is evaluated exactly over the unsigned integer type of width 64, each judgment at the place that condition 4 gives it, under the policy named `const-reject`: a term or an operation whose mathematical value lies outside that type's range, or whose divisor is zero, is rejected. The policy creates no obligation [DER-1], admits no `defined` mode word [OP-7], executes no runtime check and contributes no effect.
Inside a generic template an unevaluated const argument is symbolic, and two symbolic ones are identical exactly when their operation and ordered terms are identical, with no commutation, folding or reassociation; so a const parameter forwards through the one operation, as a capacity `n` or `n * 2` forwarded as a type argument, and each concrete instance evaluates it to one value.
A const generic's value therefore lies in its written type's range at every instance, and no instance wraps or truncates it.
The rejected conditions:

1. a name whose lookup fails, in the resolution stage, at the use, with [TYPE-6]'s lookup payload;
2. an operator with a mode word, in the semantic stage, at the operator;
3. a name declared with another type than P, in the semantic stage, at the const argument;
4. a value outside the range of the unsigned integer type of width 64, a zero divisor, or a value outside the closed range of P [FORM-7], in the semantic stage, where `const-reject` judges it: the value of a literal or a named const at the const argument that writes it, and an operation's value, its divisor and the range of P at the const argument for one that names no const generic and no interface const binder, and at the type argument of the concrete instantiation [FN-2] that evaluates a symbolic one;
5. a const parameter declared with a type other than an integer type, in the semantic stage, at the parameter's declaration, whether or not an argument is written for it;
6. a derivation that fails at a production of the fence above, in segment judgment's segment derivation step and in the complete derivation stage [DIAG-4], at the bytes, the failure boundary [GRAM-1], with the expected terminals.

Rejection: [CONST-1] at the failed condition's site, payload the condition, the spelling, for a parameter its written type, for a value the value and the range it leaves, and for condition 6 the expected terminals.

[CONST-2] A `const IDENT: type = cvalue;` item declares an immutable, program-lifetime, read-only static value, with the `cvalue` production of the fence below.

```wf-ebnf CONST-2
cvalue := literal | STRING | IDENT | "[" cvalue ("," cvalue)* "]"
        | (TYPEID | type_path) targs? ("::" TYPEID)? "(" (IDENT ":" cvalue ("," IDENT ":" cvalue)*)? ")"
```

Its type is admitted exactly when none of its owned parts [OWN-15], the type itself among them, has a Placement cell that excludes a const item [TYPE-12], and its value is immutable static storage, which no release frees [STOR-3].
The `cvalue` totally defines the value: a const of a type whose Parts cell is `none` takes a numeric or unit literal [FORM-5] of that exact type, or an IDENT naming a const of that exact type; a const of a type whose Measures cell is `len constant` takes `[cvalue, ..., cvalue]` with exactly `len` entries, each a cvalue of its element type, or, where its element type is the unsigned integer type of width 8 [TYPE-1], a STRING [FORM-5] whose value is the UTF-8 encoding of its scalar values in order, one entry per byte, and whose byte length must equal `len`; a const of a type whose Parts cell is `fields owned` takes the construction form `TYPEID(field: cvalue, ...)` naming its exact type and writing every declared field in declared order [GRAM-8], each field value a cvalue of the declared field type; and a const of a type whose Parts cell is `payload fields owned` takes the variant construction [TYPE-6] naming its exact enum instance and one of its variants, writing every payload field of that variant in declared order, each field value a cvalue of the declared field type.
The const-dependency graph is acyclic: consts are visible throughout their module [MOD-3], and a const whose value depends on itself through any chain of consts is refused at the first const in item order on that cycle. Evaluation follows the dependencies and is substitution and layout only.
A const item is never moved or set, and no declared row may write a path rooted at one [EFF-1, EFF-5].
A type whose declaration carries `nodrop`, or whose owned parts are linear, is admitted on the same terms: a const is never moved or released, and a linear type is never copy [OWN-1], so no reading of the const yields an owned value of that type and no scope holds one to consume [PROV-6].
A const is read via a subscript, a measure [OP-15], a field suffix, or a reference to it [REF-1], so a const table may be passed to a consumer, and, when its type is copy [OWN-1], as a whole value, which reads a copy of it as a bare place of a copy type reads one.
A const whose type has fields is additionally read via its field suffixes exactly as subscript reads: a copy-scalar selection copies out, and a composite selection keeps the whole-composite read rules.
A const is laid out as one read-only static value in its type's ordinary representation.
This rule adds no use of a const: an arm label [GRAM-12] and a relation [REL-1] each state which consts they admit.
An IDENT `cvalue` whose lexical lookup [TYPE-6] finds no visible const of its spelling fails this rule at the use, the IDENT, payload its spelling, its role, the const class, and either the origins of the consts of that spelling not visible there or, where there is none, the classes of the visible declarations of that spelling.
The rejected conditions, condition 2 judged in the resolution stage, conditions 1 and 3 to 5 in the semantic stage and condition 6 in segment judgment's segment derivation step and in the complete derivation stage [DIAG-4]:

1. a type that is not admitted, at the const item;
2. an IDENT `cvalue` that its lookup does not resolve, at the use, with the lookup payload above;
3. a `cvalue` that does not define a value of the type, a STRING of another byte length among them, at the `cvalue`, with a repair [DIAG-5] that states a STRING's byte length;
4. a dependency cycle, at the first const in item order on it;
5. a write of a const item, at the target or argument that writes it;
6. a derivation that fails at a production of the fence above, at the bytes, the failure boundary [GRAM-1], with the expected terminals.

Rejection: [CONST-2] at the failed condition's site, payload the condition and the fields it names.

### Generics

[FN-2] A generic function or nominal is instantiated only by monomorphization: every type, const and function argument is written explicitly, and each concrete instance, its arguments substituted, is checked again as concrete code.
Interface and binding groups abbreviate those written parameter and argument lists, and [FN-3] expands them before any instance is formed.
Every relation a declaration carries, its contract's definitions, requirements and postconditions and its type invariants, is formed and judged at each instance with that instance's arguments substituted, as its contract is, and which declarations may carry a type invariant is [REL-5]'s.
Whether an instance is uninhabited [STATE-1] is judged at that instance alone, and it never carries to the instance's template or to another instance.
Every type parameter of a function or of a nominal carries at most one bound, never inferred: a built-in bound, the integer, float or equality bound [PRE-1], or a capability bound, copy or drop [GRAM-2]; an interface or binding group is no bound and takes a position of its own [FN-3].
A bound states what it requires of an argument and what it grants the body: no bound requires nothing and grants nothing, so its parameter is linear at the symbolic instance [PROV-6]; the drop bound requires and grants drop; the copy bound requires and grants copy and drop; the integer or the float bound admits only the integer or the float types [TYPE-1] and type parameters so bounded, selects their rows of the operation table [OP-17] and grants copy and drop; and the equality bound admits only equality types [OP-16], selects the value-equality rows and grants copy and drop.
A type parameter has the capabilities its bound grants, so a generic nominal's capabilities are decided at each instance from its arguments [TYPE-12]; a bound selects no behavior and supplies no function argument, which function parameters supply [FN-3].
The template is the spelling authority: a generic body is judged at the symbolic instance of its own parameters, each read at its written bound, and a judgment that its rule makes of the written body, as [OWN-16] judges how a consumption is spelled, [OP-5] whether a branch condition is decided, and with which disposition, and [PRF-1] whether a certificate is redundant or repeats a step, is made there once and not again at a concrete instance, so a consumption of a value whose parameter was bounded by drop or left unbounded denotes a copy at an instance whose argument has copy; every other judgment is made at each instance, since each is a property of the instance and not of the spelling.
A generic numeric literal's type [FORM-5] is a type parameter bounded by the integer or the float bound.
The rejected conditions, each judged in the semantic stage [DIAG-4]:

1. a written instantiation of a generic function or nominal whose arguments differ from its parameters in count or in kind, a construction's excepted, which [TYPE-5] judges, at the call or the type that writes it;
2. an argument that its parameter's bound does not admit, a forwarded type parameter being judged by its own bound, at the call or the type that writes the instantiation, payload the parameter, its bound and the argument;
3. a generic numeric literal whose type parameter has no numeric bound, at the literal, payload its spelling and the parameter's bound;
4. a call of a nongeneric ordinary function that supplies generic arguments, at the callee, payload the callee and the written generic arguments in order.

Rejection: [FN-2] at the failed condition's site, payload the condition and its specified fields. For conditions 1 to 3 the payload identifies the parameter, its kind or bound, and the argument or the literal, and the rejection carries a repair [DIAG-5].

[FN-3] A function parameter of a generic list is one function signature [GRAM-2], an ordered callable signature with its own effect row, requirements and postconditions, and an interface or binding group abbreviates an ordered list of such parameters with type and const parameters, expanded hygienically before instantiation and the IR.
A function parameter is a compile-time parameter, never a value, field, receiver or implicit argument.
An interface declaration names one ordered parameter group: its header declares type and const parameters with their ordinary bounds [FN-2], and its body declares function parameters in source order, with distinct member names; its header holds no group and no function parameter, since groups are flat abbreviations, not functions that build interfaces.
A member's parameters, results, effect row and relations are formed as an ordinary callable declaration's, with no body and no trusted proof, and its relations constrain the admissible actuals [FN-4] and are used only after those bindings are checked.
A group introduction, written with the interface marker in a function's or a nominal's generic list, names an interface and writes one fresh type or const binder for each header parameter in order, a const binder of its header parameter's integer type; it declares those binders with the interface's bounds and then one function parameter for each member. So `fn find<interface Key<K, E>>` declares K and E with Key's bounds and one function parameter for each member of Key, and one interface may be introduced more than once with distinct written applications.
The marker is written at every introduction, an interface with no header parameters included, and nowhere else: a group's name in a generic list without it declares an ordinary type parameter [TYPE-6] and never falls back to the group by lookup.
A forwarding use names binders and function parameters already declared and declares nothing: `Key<K, E>` in a call's or a nominal's argument list forwards the complete expanded list. An interface application in an argument list or as a qualified member's callee names, in order, the binders that one in-scope introduction of that interface declares; concrete arguments are supplied by naming a binding, and no expected type or omitted argument supplies a behavior.
The generated member identities are indexed by the receiving declaration, its written application and the member ordinal, and they are hygienic, introducing no unqualified name and capturing no local spelling; a group's name does not survive in type identity, so two nominal applications with one expanded type, const and function list are one instance.
A binding declaration names one ordered argument group for its written interface application and declares no type, value, conformance or implementation attached to a type. For each member in source order it writes one entry, in that order, with the member's name and an explicitly selected function, and no function is selected by name similarity, signature search, expected result or a type's implementation.
All entries of a binding are checked together at its declaration [FN-4], and no partial group is published; a zero-member interface and its empty binding are admitted.
A binding's name in a written argument list, as in `find::<SeedKey>` or `Map<SeedKey>`, expands to its complete argument list. A raw function argument, `fn seed_hash` or `fn helper::<T, n>` with every argument supplied, denotes a fully instantiated ordinary function or an in-scope function parameter, never a row of the operation table, a constructor, a runtime expression or a partially applied generic function.
A binding's member may be forwarded by its qualified name, and the dependency graph of the bindings is acyclic.
The lookups of a type parameter's bound, of a group use's interface or binding and of an unqualified function argument's or binding entry's function are this rule's: a bound admits the built-in-bound domain, a group use an interface or binding group, and a function argument an ordinary function or a function parameter [TYPE-6].
After resolution this rule judges the complete interface and binding tables in source order before [FN-4] publishes any binding; a name that fails to resolve keeps its resolution rejection, and a failed group publishes no partial interface or binding list.
The rejected conditions:

1. a bound, a group use or a function argument whose lookup fails, in the resolution stage, at the use, with [TYPE-6]'s lookup payload;
2. a repeated member of an interface, in the semantic stage, at the later member's signature;
3. a group introduction that names a binding, a malformed interface application, a literal or a concrete type among its arguments included, or an argument of the wrong kind, in the semantic stage, at the introduction or the application, with a repair naming a binding;
4. a binding entry that is unknown, repeated, extra or out of order, in the semantic stage, at that entry;
5. a member with no binding entry, in the semantic stage, at the binding declaration;
6. a raw function argument that denotes no fully instantiated ordinary function and no in-scope function parameter, in the semantic stage, at the argument;
7. a cycle of binding expansions, in the semantic stage, at the binding or the application that supplies it, payload the cycle;
8. an interface header parameter that is a group introduction or a function parameter, in the semantic stage, at that parameter;
9. a raw function argument or binding entry that supplies further generic arguments to a nongeneric ordinary function, an in-scope function parameter or an already bound member, in the semantic stage, at the argument or entry, payload the resolved target and the additional written arguments in order.

Rejection: [FN-3] at the failed condition's site, payload the condition and its specified fields. Conditions 1 to 8 give the spelling and the origins with the payload that the condition names.

[FN-4] Every function argument and binding entry is checked against its instantiated formal signature before it is used, a group's entries at its declaration and a raw argument where it is written, and the supplied function may refine the formal.
Parameter and result counts, modes and exact types agree in order, and parameter and result binder spellings take no part.
The actual's declared row is a subset of the formal's after parameter-ordinal and path normalization, a proper subset or the empty row included, since a row states exactly what a body does [EFF-2], and the actual's own declaration satisfies [EFF-1] and exhibits exactly its own row [EFF-2].
An actual that waits [WAIT-1] needs a formal that waits, and a formal that waits admits an actual that does not.
A repeatable formal [REP-1] needs a repeatable actual, and a formal that is not repeatable admits either.
The formal's relations bind each actual bound to it [REL-6], and each actual keeps its own formation and verification, prelude and host declarations included.
Each place the actual's requirements and postconditions read through a reference parameter [EFF-5] lies at or below a path that the formal's row or contract-read footprint names at the same parameter ordinal, after the same normalization.
A call through the formal compares only the formal's row and its contract-read footprint [EFF-5], and that suffices for the actual's own proof: that proof knows the referents of its parameters only along the paths that [STATE-6] names, the formal names every place its contract reads, its row is a subset of the formal's and its parameter types are the formal's, so every place whose value it depends on is one that the call compares. For the same reason the judgment of the binding itself [REL-6] compares no two of those paths: it holds for every call that keeps them apart, and each call through the formal is one.
No reflexivity, transitivity, ordering, agreement of hashing with equality or other algebraic law follows from a binding, and ownership, range proofs, initialization and cleanup hold even for inconsistent supplied behavior.
The rejected conditions, each judged in the semantic stage [DIAG-4] at the offending binding entry, or at the raw function argument where no binding supplies it:

1. a parameter or a result whose count, mode or type differs from the formal's;
2. a declared row that is no subset of the formal's;
3. an actual that waits for a formal that does not;
4. an actual that is not repeatable for a formal that is;
5. a place that the actual's requirements or postconditions read and no path that the formal names covers.

Rejection: [FN-4] at the failed condition's site, payload the condition, the member or the raw argument, and the differing parameter, result ordinal, row entry or read place, with a repair [DIAG-5].

[FN-5] A program has no function values, methods, receivers, implicit receiver type, dictionaries or dynamic dispatch: a call names its function statically, and closed-set runtime dispatch is a match [GRAM-12].
An unqualified callee name may name an in-scope function parameter [OP-7].
A qualified member call such as `Key::hash(...)` names the member of that spelling of the one in-scope application of the interface, and where two applications of it are in scope it writes the full application, as `Key<K1, E1>::hash(...)`. Selection uses the written applications before substitution, even where their concrete types coincide, and two identically written applications need separately named function parameters instead of a group.
A member call names its arguments by the formal's parameter names in declared order, not the actual's. The selected function's arguments were written at the binding or at the group's instantiation [FN-2], so a bound member takes no further argument.
The relations, the effect attribution, the waiting and the repeatability of a bound call are the instantiated formal's [REL-6, EFF-5, WAIT-1, REP-1]: a concrete instance uses the formal's contract and its authoritative row at each bound call, while the selected actual is checked on its own against them [FN-4], and a bare measure rooted at a reference parameter whose row writes it denotes the exit version, the entry former the entry version [MSR-3].
Every concrete function binding resolves to one ordinary function instance before the IR, and lowering emits a direct call to that instance with its ordinary signature, ownership and calling convention; group expansion emits no adapter call, storage, dispatch, dependency or runtime proof check.
Function-kind instantiation keeps the source identity of each written parameter, group application and member, its complete concrete substitution, the selected instance and its [FN-4] checks, and each bound call has one direct target and its instantiated formal [DIAG-2].
A symbolic template may assume a function parameter's formal contract while its spelling is judged; that hypothesis proves no actual body and is never published in a concrete checked program, whose bound calls use the formal's postconditions, which the binding derived from what the actual gives [REL-6], and no algebraic law yields an optimization.
The rejected conditions, each judged in the semantic stage [DIAG-4] at the callee:

1. a qualified member call that names no member of its interface;
2. a qualified member call whose interface has two in-scope applications and that does not write the full application;
3. a call to a function parameter or a bound interface member that supplies further generic arguments to the callee.

Rejection: [FN-5] at the callee, payload for conditions 1 and 2 the condition, the written application and the in-scope applications of its interface. For condition 3 the payload is the condition, the callee and the additional written generic arguments.

[FN-6] Recursion is permitted, and a program has finitely many instances of its functions and of its nominal types: instantiation is finite by a structural rule over the finite written dependency graph, never by executing compile-time code or by a work, depth or time budget.
The graph's nodes are the source function and source nominal templates. A template's declaration writes an application of a template wherever it calls it, constructs it, names it as a type or supplies it as a function argument, at any depth of the declaration, its body and the arguments of another application included; and a declaration that introduces a group [FN-3] writes the applications in the signatures of the members it introduces.
The graph's edges are these applications and, for each call through a function parameter, one edge to each function supplied for it once their written bindings are resolved; group abbreviations are expanded before the graph is judged [FN-3], and every edge keeps its complete type, const and function argument list.
Within every recursive component, each argument that an edge supplies at position i is either the calling declaration's own parameter at position i, of the same kind and forwarded unchanged, or a closed term: a type, const or function argument in which no type, const or function parameter of the calling declaration occurs at any depth. For a caller with the type parameter T:

```
closed:     u64   Box<u64>   fn helper::<u64>   fn inner
not closed: Box<T>   fn helper::<T>   fn nested::<fn work>
```

The criterion rejects some finite permutation cycles. Every component of an instance key reached through a cycle comes from the entry key's component at the same position or from the finite set of closed terms that the program writes, so the instance set is finite; acyclic expansion is finite, and checking visits each admitted instance once, assuming no behavior law and using no search, depth, fuel or work budget.
An argument on a cycle that is neither, a term built from a caller parameter or a caller parameter at another position or of another kind, is rejected in the semantic stage [DIAG-4].
So no recursion forms ever more instances. In the declaration below the edge from P to P supplies an argument built from T, so P would have a new instance at each depth of nesting, and this rule rejects the type of the field that writes it:

```
struct P<T> { item: T; rest: Option<Box<P<Option<T>>>>; }
```

The rules that walk a type's owned parts [OWN-15] compare nominal types as instances, and they end because the instances are finite: the walk of the invariants a type carries stops before a part whose nominal type is already on its path [INV-2], and a layout cycle is a nominal type among its own proper owned parts [TYPE-2]. With ever more instances, every step of such a walk could reach a nominal type not yet on its path, and the walk would not end.
Rejection: [FN-6] at the call or the type that supplies that argument, payload the cycle of functions and nominals and the changed argument, with a repair [DIAG-5].

[FN-12] From each judged declaration to each declaration it leads to, the distinct argument lists that arrive number at most 16 times the distinct open applications on the way.
The declarations are the nodes of [FN-6]'s graph, and the applications are the applications that [FN-6] says a declaration writes, each with its writer, its target and its complete argument list. Applications with equal writer, target and arguments are one application. An application is open when a parameter of its writer occurs in its arguments at any depth.
From a judged declaration g, read at its own parameters, only open applications are followed, each with the arguments that arrived at its writer in place of the writer's parameters. An argument list arrives at d when one or more such steps reach d with it, and the applications on the way from g to d are those on the paths from g to d whose applications are all open.
In the declarations below two argument lists arrive at third from first, over three open applications:

```
fn first<T: drop>() -> result: u8 pure {
  let left = second::<Option<T>>();
  let right = second::<Box<T>>();
  return left;
}

fn second<T: drop>() -> result: u8 pure {
  let next = third::<T>();
  return next;
}

fn third<T: drop>() -> result: u8 pure {
  return 0_u8;
}
```

Where every level applies the next level twice, as first does, each level doubles the lists and adds two applications: after eight levels 256 lists arrive over 16 applications, whose allowance is 256, and after nine levels 512 lists arrive over 18 applications, whose allowance is 288, and this rule rejects the first declaration.
Argument lists are equal when their arguments are equal in order: types and functions by their declaration and arguments, and const arguments by their operation and ordered terms, a named const by its identity and an operation over two decimal literals by its value where [CONST-1] admits that value.
The check of a module [MOD-8] judges this rule after [FN-6] and before it forms any instance: first for the declarations of the other modules' interface records that it reads, then for those of the module's own interface record, both on interface records alone, and then for all the module's declarations, on the module's own records and those interface records. A program's composition does not judge it, so growth through the bodies of different modules has no bound here.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [FN-12] at the declaration, g, payload d, the allowance, the applications on the way, each with a site that writes it, and one argument list more than the allowance, each as the sequence of applications that leads to it, with a repair [DIAG-5].

## 7. Places, ownership and references

This chapter owns the one overlap relation on places [OWN-7], liveness, the derivation of releases, and the validity of references.

### Owned parts

[OWN-15] The owned parts of the value at a place are that value and, at any depth, the value each place under that place holds [EXEC-2, EXEC-3]; the owned parts of a type are that type and the types the steps below a place of that type select.
A step that reaches a root of its own [EXEC-2], as the state of a shared object and the value of a frozen object are, selects no owned part, so no handle owns the value its object holds. A reference variable holds no storage [REF-1], so no place is under it.
The owned parts of a value or a type other than itself are its proper owned parts.
Every rule that follows a value or a type through what it holds, at any depth, follows its owned parts.
Rejection: none.

### Places and overlap

[OWN-7] Two resolved places of different roots do not overlap, and two of one root overlap exactly when no position of their two paths separates them by the judgment below; every access, effect, validity, fact and permission judgment that asks whether two places overlap asks this one.
A resolved place is a root and the ordered steps below it: field steps, payload steps, index steps, range steps and page steps, with each referent step [TYPE-7] through a reference variable replaced by the path that variable names [REF-1]. The referent of each reference parameter [STATE-6] and each state an atomic statement opens [STATE-3] are each a root of their own: wherever a row writes a path of one of two reference parameters, every caller has proved it disjoint from each path the row or the contract-read footprint names under the other [EFF-5], two reads need no separation, and no reference parameter names a state that a statement of the function opens [SHARE-1, SHARE-2, WAIT-1].
Two steps are identical when they are of one kind and select by the same field, the same variant and field, captured offsets and endpoints that are the same values, or the selector `all` [REF-4]. Two `all` steps are identical across formations. This identity establishes no equality of the captured endpoints or lengths. Captured offsets and endpoints are immutable values fixed at formation [REF-1], so a later write of a binding that supplied one changes no existing place and retargets no proof about it.
The two paths of one root are compared position by position from the root. A position is transparent when its two steps are identical, or when both are index steps on bases whose subscript is injective [TYPE-12]. Below a sequence of transparent positions the two places either select one storage, when every pair of index offsets in it is equal, or already select disjoint storages.
Two places are disjoint when, at a position all of whose predecessors are transparent, the two steps provably select different storages: two field steps of different fields; two payload steps of one variant that select different fields of its payload; two index steps on bases whose subscript is injective [TYPE-12], or two page steps, whose offsets the one derivation proves distinct [DER-1]; two range steps proved disjoint; or an index step and a range step proved apart.
Two range steps are disjoint when the state proves one of `left.end <= right.start`, `right.end <= left.start`, `left.end <= left.start` and `right.end <= right.start`; either empty range suffices because formation already proved each start no greater than its end [REF-4]. An index step and a range step are apart when the state proves one of `index < range.start`, `range.end <= index` and `range.end <= range.start`.
Two payload steps that name different variants of one enum [TYPE-2] select the same storage and overlap.
Every step below a range step is relative to its range, and every step below a page step is relative to its page, so steps below two range steps, or two page steps, are compared only past an identical pair, while a proved separation of two containing ranges, of an index from a containing range, or of two pages separates all their descendants.
A page step of p [REF-4] is contained in `p.filled`, overlaps `p.last`, and is separated from `p.next` and `p.free` while its captured extent stays filled [OP-10]. A page step and an element index or range step at one paged origin overlap, together with every descendant, since no fact relates an element offset or range endpoint to a page index. A window part is judged by [WIN-2]'s fixed answers. A step that selects a measure [MSR-1] selects a word of its value's descriptor and overlaps no index, range, page or window-part step of that value.
The relation is over complete paths: with `k < l` proved, `rows^[a][k]` and `rows^[b][l]` are disjoint whatever `a` and `b` are, since the first index position is transparent and the second separates them; with only `k <= l` proved they overlap; and `grid[k]` and `grid[i][j]` are decided at `k` against `i`.
Two places are equal or disjoint when they have one length and at every position of their paths the two steps are identical or are both index steps, as `&rows^[i].b` and `&rows^[j].b` are; the exchange [OP-11] reads this judgment.
For [REF-1]'s unknown-depth descriptions, a cover `R.**` overlaps R, every ancestor and every descendant. Two covers, or a cover and an ordinary path, are disjoint only when their known prefixes separate before the unknown tail. When both accesses share a captured current-target identity, their finite relative suffixes are compared by the judgment above. Different suffix fields below unrelated targets in one cover separate nothing. Equal place, possible overlap and possible proper ancestry are distinct judgments, and an unknown tail cannot prove the absence of a destructive prefix.
A pair this rule does not separate overlaps. A call's substituted effect paths are compared with one another in the pairs [EFF-5] selects, and with every live reference's path [REF-2], by this relation; a write's new version is defined by cases over this relation [STATE-3]; and overlap permission compares footprints by it [PAR-1].
Rejection: none.

[WIN-1] A window is the value of a type whose row in [TYPE-12] gives the measures `len` and `cap`: a run of `cap` logical slots whose initialized storage is exactly the `len` slots beginning at `head` modulo `cap`, every other slot holding nothing, where `head` is zero for a type whose row gives no `head` measure.
A type whose row gives the measure `len` and no `cap` has no window: each of its `len` slots always holds a value.
No slot carries a tag, an occupancy bitmap or a runtime discriminant; the window is the complete typestate, and no program point can observe a slot inside the window as empty.
`len` is a runtime number stored with the window's storage and is changed only by the operations of [OP-10] and [OP-13].
A subscript `r[i]` selects the element at logical offset `i` and carries [OP-4]'s obligation `i < r.len`, stated against `len` and never against `cap` or `head`; the slot that offset selects is given by the subscript cell of the type's row [TYPE-12].
Rejection: none.

[WIN-2] Besides its slots, a window has four named parts that paths and effect rows may name, each read at call entry: `r.next` is the append slot at index `r.len`, `r.last` is the last filled slot at index `r.len - 1`, `r.filled` is every slot below `r.len`, and `r.free` is every slot from `r.len` up.
Their overlap is fixed data for [OWN-7], read in the state where the two places are compared: an `r[i]` live there, `i < r.len` being proved there, never overlaps `r.next` or `r.free`; any other `r[i]` overlaps both; a range `r[lo..hi]` does not overlap `r.next` or `r.free` when `hi <= r.len` or `hi <= lo` is proved there, and overlaps both otherwise; every `r[i]` and every range overlap `r.last` and `r.filled`, because a row's `r.last` stands for every slot its callee's successive removals from the end reach, one write of `r.last` covering them all [EFF-2]; `r.filled` and `r.free` do not overlap; `r.next` is contained in `r.free`; and `r.last` is contained in `r.filled`.
A row's `r.next` stands likewise for every slot from `r.len` up that its callee's successive appends fill, one write of `r.next` covering them all [EFF-2].
A subscript formed in that state is live there by its discharged [OP-4] obligation, a range formed there ends at or below `r.len` there by its discharged [REF-4] obligation, and a reference into a window stays valid only while that bound holds [OP-10]; a place that a write's new version is compared with [STATE-3], and an index or range position an effect row takes from other arguments [EFF-5], is live, or ends at or below `r.len`, exactly where the one derivation proves that bound in the state before that write or call [DER-1].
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
This rule forms no rejection [DIAG-4] at the consumed operand of an atomic update, whose target [OP-12] judges; at a place whose path is read-only by the authority of an atomic binding [SHARE-2], whose consumption [SHARE-2] refuses; or at a window slot or an array element, whose consumption [WIN-3] refuses.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [OWN-1] at the complete consumed `place`, payload the place and the kind of its root, with a repair.

[OWN-16] A use of an owned place is written as a consumption exactly when the place's type lacks copy.
A bare place used as an owned value of an affine or linear type, and a consumption written on a value of a copy type, are each the rejection: a copy value is used bare, one spelling for one meaning [FORM-1].
The spelling is judged once per written body: at a concrete instance of a generic template it is not judged again, and a consumption of a value whose type parameter was bounded by the drop capability or left unbounded denotes a copy there [FN-2].
This rule is judged in the semantic stage [DIAG-4].
Rejection: [OWN-16] at the complete `place`, payload the place's type and the spelling its class needs, with a repair.

[OWN-17] A binding is live from its initialization until a consumption of a place rooted in it, and dead from then until an assignment of the complete binding reinitializes it [SET-1].
Any consumption of a place rooted in a binding, of a proper part of it included, kills the whole binding [WIN-3]. Nothing but a reinitializing assignment revives a dead binding, and that assignment's target is judged after its right-hand side, under the liveness [LIV-1] gives at that point.
A use of a dead binding, consuming or not, and a write of a place projected, dereferenced or subscripted from a dead root, are each the rejection.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [OWN-17] at the later use or the target `place`, payload the dead binding.

[OWN-13] A selection whose scrutinee is not a place takes an owned temporary, and a selection's binder modes are derived by this rule, stated once and never written.
An integer selection copies its integer value and introduces no payload binder [GRAM-12]; the payload and reference-mode judgments below apply to enum scrutinees.
An own-place scrutinee follows [OWN-1] and [OWN-16]: a copy place is copied and any other place is consumed; binders receive owned payloads, a payload field the arm's final `..` covers takes its derived release [STOR-3] or, lacking drop, refuses the arm by [PROV-7], and a consumed root dies [OWN-17]. A selection through a reference leaves the scrutinee live and binds each payload as a reference naming the scrutinee's path extended by that payload step [REF-1]; its selected place follows [REF-2], while a newly written payload selection needs the state's current variant [STATE-2].
Sibling binders are judged by [OWN-7].
A value selection binds its value from what its arms deliver [GIVE-1]; scrutinee treatment and binder modes are unchanged, and each delivering arm delivers a value of the binding's derived mode and type [TYPE-5], so on the taken arm an owned result is consumed exactly once.
A struct destructuring [GRAM-4] is the struct form of the same destructuring: its operand is a place of a source struct type, and it binds declared fields of that type in declaration order to fresh names, its field names judged exactly as [GRAM-8] judges an arm's. Its binders are ordinary binders of the enclosing block, fresh under [TYPE-6], each receiving its field's declared type and owned mode [TYPE-5].
For a copy operand each bound field is copied, and the source stays live and keeps the fields it does not bind. For an affine or linear operand the destructuring is the destructuring consume: one consumption of the operand [OWN-1], with no surviving residual and no derived release of the consumed value's own storage [STOR-3]; a field its final `..` covers is judged as an arm's covered payload field is.
Rejection: none.

[OWN-11] The body of an ordinary or counted loop is an ordinary block whose own bindings begin and end with one iteration, and a binding declared outside the body has the same liveness on its backedge as on its entering edge.
A binding declared outside the body may be consumed inside it, and the per-iteration judgment is [LIV-1]'s agreement read at this loop's head: a body that consumes such a binding and reinitializes it before the backedge [SET-1] agrees, and a body that leaves it dead does not.
Every edge that continues the loop owes this agreement on the state it delivers to the loop's head, after the scope-exit reference invalidations of [REF-2].
The backedge read here is the structural one [FN-11]: it carries the state the body reached whether or not the body's own fallthrough is executable, so a body that consumes such a binding and then leaves the loop is judged on that state exactly as a body that falls through is.
A counted binder may be copied and may have a reference formed to it [REF-1], but it may not be consumed and may not be passed to a callee whose row declares a write of it [EFF-1]; source writes of it are refused by [SET-1].
These restrictions are checked for each enclosing loop, so nesting never grants an outer binding to an inner body.
A binding declared outside the body whose liveness on the backedge differs from its liveness on the entering edge is the rejection, since one iteration would start in a state the previous one did not leave.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [OWN-11] at the loop, payload the binding and its liveness on each edge.

[LIV-1] A binding's liveness is a property of a program point, not of a path: at every join of the conservative structural normal-control graph [FN-11], every predecessor agrees on the liveness of every binding in scope.
The loop-head instance is [OWN-11]'s judgment, which owns its violation and reads the structural backedge; every other join is judged here and takes the predecessors that reach it.
This agreement is judged before any capability limit of a conforming checker reports an unsupported join, so a disagreeing pair of predecessors is a source rejection and never a stop.
Because liveness agrees at every join, whether a derived release runs on an edge leaving a scope is not runtime state: on every edge that leaves a scope [GRAM-13], every binding of that scope live on that edge takes its derived release there unconditionally, and a dead binding takes none [STOR-3]. Which release runs inside a live value may still be selected by that value's own discriminant.
This rule states the liveness premise that [SET-1] judges at target evaluation, after a right-hand side, and that [OWN-11] reads at a backedge; it adds no scope-exit action and removes none.
A join at which two predecessors disagree on a binding's liveness is the rejection.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [LIV-1] at the join, payload the binding and the two disagreeing predecessors.

### Values that cannot be dropped

[PROV-6] A value whose type lacks drop leaves a scope by exactly two routes: consumed whole, or destructured whole [OWN-13].
Lacking drop is a property of the type, given by its row [TYPE-12], and never of a scope; a value whose type has drop keeps exactly the disposition [OWN-1] and [STOR-3] give it.
An affine value has those two routes and also the one derived release [STOR-3] carried on every edge that leaves its scope [LIV-1]; an affine value is released early by consuming it into a function that consumes its parameter and ends, which the prelude supplies.
No operation releases an element whose type lacks drop: a window [WIN-1] of such elements lacks drop itself, and the program takes every element out and consumes it, and then, with the window's length proved zero, consumes the empty window by the operation that consumes an empty window [OP-14]. A window whose row places it only as the content of its owner [TYPE-12] is consumed by that operation together with its owner, which frees it.
A binding whose value's type lacks drop and that is live on an edge leaving its scope is the rejection.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [PROV-6] at that edge's statement, payload the binding and the declaration that removes drop or the written bound that withholds it, with a repair offering exactly the routes that remain.

[PROV-7] A consumption [OWN-1] that ends the owner [WIN-3] requires that every proper prefix of the consumed place, starting at the binding, has a type whose declaration carries no `nodrop` [TYPE-2]. Each owned part left behind by a consumption must have drop [TYPE-12].
A consumption of a proper owned part [OWN-15] leaves every owned part of the binding's value that is neither on the path to the consumed place nor under that place. An own-place arm or a destructuring consume [OWN-13] also leaves the fields its final `..` covers.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [PROV-7] at the complete consumed `place`, payload the first enclosing type declared `nodrop` in that order or, when all prefixes pass, the remaining owned part that lacks drop, with a repair. For a part covered by `..` the site is the arm or destructuring that covers it.

[WIN-3] There is no take operation and no hole: a consumption out of a field consumes the whole owner, and a consumption out of an element is refused.
When a field or variant payload field is consumed under [PROV-7] the owner ceases to exist and each owned part left behind takes its derived release [STOR-3].
A destructuring consume and an own-place arm bind the fields they name and cover the rest with `..` [OWN-13], a covered part that lacks drop refusing them by [PROV-7].
A value leaves a window slot, or a slot of a type with no window, only by a window operation that moves a boundary or relocates slots [OP-10], by the atomic in-place update [OP-12], by the exchange [OP-11], or by an assignment over it [SET-1], whose old value [WIN-4] disposes of; a consumption out of such a slot is the rejection.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [WIN-3] at that `place`, payload the slot's storage and its element type, with a repair.

[WIN-4] An assignment over a live owned place releases the old value [STOR-3] exactly when the old value's type has drop, and is refused when it lacks drop.
The write of the new value displaces the old value, and the release that follows is of the displaced value and not of the target: the target holds a value throughout, and the release adds no access of it to those [GRAM-13] lists.
A dead binding holds no old value, and its reinitialization [SET-1] releases nothing.
An assignment over a live owned place whose type lacks drop is the rejection.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [WIN-4] at the target `place`, payload the place's type.

### Release

[STOR-3] Deallocation and resource release are derived by the compiler and explicit in the checked program [DIAG-2]: every release is represented before lowering, and runs exactly once on every source control-flow edge that leaves its owner scope.
Release actions on an edge that leaves scopes run innermost scope first and in reverse declaration order within each scope; [FN-10] places a guaranteed self-tail transfer's releases before that transfer.
Host termination caused solely by unavailable external resources under [SCOPE-3] is not a control-flow edge, and this specification makes no source-level cleanup promise for it.
A binding's value is released at points the checked program fixes; the state of a shared object and the value of a frozen object belong to no binding, and [SHARE-1] fixes their release.
Every edge that leaves one entered body of a counted loop normally carries exactly once every derived release for the body scopes it leaves, innermost scope first and in reverse declaration order within each scope. On the body's fallthrough and on an edge that continues that loop, those actions complete before the hidden counted update [GRAM-13]. The header's false edge never enters the body and carries no body-scope cleanup, and no exit duplicates an action an inner scope edge already carries.
The release action of a type is given by its row [TYPE-12], not by a fixed enumeration of memory-reclamation actions. The derived release of a value is one walk over its owned parts [OWN-15] whose type's release does work: the fields of a struct [TYPE-2] in declaration order, the payload fields of an enum's active variant selected by its discriminant, and the initialized slots of a window, or every slot of a type with no window, in ascending logical index order, and the value each entry of a keyed collection holds, in the order the collection's declaration states [PRE-1]; each owned part is released before the value that holds it, and each visited part runs its type's release action.
The walk never enters the object a handle names, since that object's value is no owned part of the handle [OWN-15]: a handle's release is its row's action.
A release of a full storage needs no emptiness premise.
A type that is one of its own proper owned parts [OWN-15] makes the walk's depth a runtime quantity and is admitted: its derived release is one release action per type, entering itself where its owned parts close, and every compile-time judgment of this rule reads each type once, so its traversal terminates on cyclic type descriptions.
No source declaration, annotation, attribute, contract or binding attaches a finalizer or any other user-defined action to a value's release.
A successful assignment [SET-1] derives no finalizer, no cleanup edge and no release but the old value's, which [WIN-4] states.
Rejection: none.

### References

[REF-1] A reference is a local name for a path, and a reference variable holds no storage of its own.
A path starts at a local binding, a parameter, a named constant [CONST-2] or the state of the object an atomic statement's target names [SHARE-1], and continues through field steps, referent steps [TYPE-7], index steps, range or page steps [REF-4], and payload steps.
A payload step is available only while the state holds that the enum holds that variant, which a selection arm establishes [STATE-2] and which any write to the enum ends [REF-2].
The storage a reference variable names is reached only through a referent step [TYPE-7]: every place, subscript, field step, payload step and measure read through a reference variable `p` is written under that step, as `p^`, `p^.field`, `part^[i]`, `part^.len` and `p^.Some.value`.
Binding a name to a reference variable makes that name an alias of the same path, not a copy of the referent, and passing a bare reference variable where a parameter of that reference kind is expected passes that reference.
Resolving a place whose referent step names a reference variable replaces that step with the path the variable names, recursively, and every [OWN-7] judgment reads resolved places.
An index inside a path is evaluated when the reference is formed; the path records that value, and later writes of the bindings it read do not change it.
Forming a reference with a `borrow_expr` reads the place the reference names when a subscript written in that `borrow_expr`'s place has a base whose type's Measures cell [TYPE-12] gives `head`, since that measure decides the slot the subscript selects.
A binder whose initializer forms a reference, or is a value selection every arm of which delivers a reference, takes that reference kind [TYPE-8] rather than a type [TYPE-5, GIVE-1], and is itself a reference variable.
An assignment whose target is a reference variable and whose right-hand side forms a reference rebinds that name and writes no storage, so [SET-1]'s value-target judgment does not apply to it.
At a control-flow join, the join of a value selection's delivering arms included, a reference variable's target is the union of the path sets its incoming edges may name, and every check on it holds for every member of that set. A loop-carried rebinding may extend its path through itself, and its finite checking description is the loop-header summary below, not an enumeration of runtime path depths.
For each loop header and reference holder that a structurally continuing body path may rebind, the checker retains one possible-location description per ultimate root, joined from the locations its entering and continuing edges give the holder.
A static path shape is a root and the sequence of step kinds below it, where a step's kind is the step without its captured values, so paths that differ only in captured values have one shape. A description is either one static path shape with opaque captured offsets, or a known prefix R followed by an unknown descendant cover, written `R.**` in this specification only. The cover includes R and all its finite owned descendants; it is not writer syntax. Distinct roots are never dropped.
A potentially rebound index, page index or range endpoint of a holder's description, in a shape and in a cover's known prefix alike, has one finite opaque identity for each loop, holder, root, endpoint and sequence of step kinds from the root down to the step that holds it.
The alternatives of one holder that share a root and these kinds share the identity, whatever their order, since at a header the holder names one target and the identity stands for that target's one value.
One rule joins each location, entering or continuing, to the description for its root. The first location of a root gives its static path shape or, when it is a cover with known prefix R, `R.**`. A location of the described shape keeps that shape. Any other location gives the cover of P, the longest common prefix, by step kinds, of the description's shape or known prefix and the location's. Every cover of a description has the receiving holder's current target identity at this header and an empty relative suffix. A summary contains no nested `**`; further descent is absorbed by the cover. Once introduced, a cover's prefix may only shorten. A reset can add a root or shorten an anchor, and does not narrow the settled header.
The places of the key sets a holder depends on [PRE-1] are described at the header by the same rule, one description per ultimate root, with captured and current-selection identities of their own.
Entry and continuing rebinding contributions propagate in source order, through aliases, joins and nested loops, until no header description changes, and every final judgment uses those settled descriptions. There are finitely many roots and headers, the static path shape of one root can become a cover once, and a cover's finite prefix can only shorten, so the procedure runs to completion without a pass count, timeout or acceptance budget. Validity and writability meet over all entering and executable backedges, with owner-distinct header dependencies solved simultaneously; an invalid alternative is never discarded because its path is covered. This is an ownership analysis, not an iteration of the state's facts [STATE-1] or an inferred loop invariant.
A reference variable is not valid at a loop header where the locations its continuing backedges contributed to its settled description include one rooted at a local binding that is not live there.
A summarized description separately retains the referent type, every readonly restriction crossed at formation, and the identity of its current selected target. Each rebound header holder has a distinct target identity for the arbitrary iteration. Straight-line aliases snapshot that target, and checked projections retain their finite relative suffix. Equal covers alone establish neither equal nor disjoint targets. A formation must still check every newly written payload selection, index, range and other partial operation; a cover provides no refinement or numeric fact. Loop exits retain their path-specific post-event state rather than restoring the entering target.
There is no permission marker on a reference; whether a callee may write through a reference parameter is stated by its effect row [EFF-1].
A reference formed to a reference variable is the rejection, since the variable names a path and is not storage.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [REF-1] at that `borrow_expr`, payload the reference variable, with a repair.

[REF-2] Reference validity is a fact about a reference, established where it is formed, and a reference is used only while it is valid.
"p is valid" is invalidated when a proper prefix of its selected path is written, or when that path or a prefix is consumed or released, by a statement, a call [EFF-5] or a derived release [STOR-3]; when its ultimate root leaves scope; or by the window-selection invalidations of [OP-10].
Formation checks that the selected place exists. An already selected payload remains that place when its selecting arm ends; the end of the lexical variant fact alone does not invalidate its reference. Selecting that payload again needs a current variant fact [STATE-2]. Replacing its enum or any containing owner invalidates the existing reference as usual. No selected-place witness publishes a variant or arithmetic fact.
Writing the storage at `p`'s path or below it is a content write and does not invalidate `p`.
For a summarized path [REF-1], a potentially overlapping structural write invalidates its witness unless the written place is proved at or below its captured target, or disjoint from its cover. A write through one cursor therefore preserves that cursor and proved aliases, but invalidates unrelated possibly overlapping descendant cursors. An ordinary store to an existing primitive leaf [TYPE-1] cannot remove a selected path and preserves its witness; this excludes measures, window boundary operations, consumptions and releases. A read through it after the write reads the write's new version [STATE-3]; facts about the old contents stay facts about the old values only. Ancestor events above the cover's anchor count, and compound actions apply every member's invalidation; preservation by one write does not exempt a reference from another.
The scope-exit invalidations on an edge that continues a loop [STOR-3] take part in the target header's validity meet [REF-1] before a reference is used in the next iteration.
Prefix and overlap are judged by [OWN-7], conservatively: two index positions on one storage overlap unless proved distinct, and a write through one reference parameter writes no prefix of a path below another.
Validity is re-established only by forming the reference again, and a consumption never re-roots an existing reference: after a value is consumed into another binding, references formed from the old binding are invalid and are not reinterpreted as references into the new one.
A reference-validity fact is an ownership judgment and not a fact of the state that the one derivation reads [DER-1].
A use of an invalid reference is the rejection.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [REF-2] at the offending `place`, payload the invalidating event, with a repair.

[REF-3] A reference never escapes the function that formed or received it: it may be bound to a local, passed as a call argument and used within that function.
It may not be stored into any aggregate [TYPE-8] and may not be returned, and no function value exists that could capture it [FN-5].
A function that finds something returns an index or other owned data, with its bounds relation in its postcondition [REL-1], and the caller forms the reference.
A reference stored, returned or captured as above is the rejection; a `return_stmt` whose selected expression is a reference is that rejection.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [REF-3] at the offending `expr`, payload the reference and where it escapes, with a repair.

[REF-4] A range step `[lo..hi]` over a base `x` forms a range reference exactly when the row of `x`'s type in [TYPE-12]'s reference-origin column gives a range kind, under the obligation `lo <= hi` and `hi <= x.len` proved in the state before the step [DER-1].
That row gives the resulting reference kind [TYPE-8]: a contiguous range for a contiguous base, and the run kind, which may cross page boundaries, for paged storage and the referent of a run. Element subscripts of either kind use [OP-4].
Every formation, wherever it is written, a call argument included, captures its endpoints once, and the one measure `len` of the reference it forms equals their difference `hi - lo`; its resolved place is the base extended by that range step [OWN-7]. A range step over the referent of a range reference uses this same rule and keeps the origin's kind. Reference storage and escape are governed by [TYPE-8, REF-3].
A segment index `&s[i]` over a run of segments forms a range reference over segment i, the elements from boundary i to boundary i + 1 that [OP-4] selects, and the selector `&s.all` forms one over every element of `s` in segment order, whose `len` is their total; `all` is not a field and occupies no declaration domain, and in both forms the segment index or `all` is the last step of the reference. After evaluating i, forming the reference `&s[i]` reads `s[i].len` [OP-15], and forming the reference `&s.all` reads `s.len` [OP-15], to determine the length it captures. As a resolved place [REF-1], `&s[i]` names `s` extended by an index step capturing i, so two segments of one run are separated exactly as two elements are, and `&s.all` names `s` extended by a range step whose captured endpoints are values no relation names, so it overlaps every segment [OWN-7].
A page selection `&p.pages[k]` over paged storage forms an ordinary contiguous range over page k's initialized elements, selected by [OP-4]. After evaluating k, page selection reads `p.len` [OP-15] to determine its extent, and with B from [OP-13] it captures the logical extent `[k * B, min((k + 1) * B, p.len))` in mathematical integers at formation; its `len` is that extent's length and does not grow when the window grows. Its resolved place is p extended by a page step capturing k [OWN-7], and the captured extent is retained for reference validity [OP-10].
A range or page reference ends with the bound that formed it, exactly as any other reference does [REF-2, OP-10].
A range step over a base whose row gives no range kind is the rejection: a wrapped window is two extents, while a range reference has one `len`, and entries of a map are each where their own key keeps them, in no run of storage.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [REF-4] at the complete `psuffix`, payload the base's type, with a repair.

[OWN-9] For the duration of a live call, a place its substituted row declares written is reached only through the reference parameter whose entry names it, a statement that overlaps the call touches only storage proved disjoint from the call's writes [PAR-1], a place the call only reads is read-only for that duration, and an owned value is unaliased except by the references formed from it [REF-1]; this is a consequence for the optimizer and adds no judgment.
Rejection: none.

[OWN-8] The checker rejects every program it cannot prove conformant, and the rejection of a sound but unprovable program is not a defect; the diagnostic names the rule and carries a repair [DIAG-5].
Rejection: none.

## 8. Operations

This chapter owns the operation table, the interval of a value, the domain predicate of each row of the table, and the window operations, each defined as a transformation of the store.

### Operation table

[OP-17] Every operation is one row of the operation table, a function of values: at operand values its Domain admits it gives its Result value, and once its domain is proved in the state before the step it publishes its Result facts about that value.

| Operation | Operand types | Result type | Domain (proved in the state before the step) | Result value | Result facts (published once the domain is proved) | Domain predicate | Accumulation identity |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `+` | (T, T), T integer | T | m <= a + b <= M | a + b | r == a + b | `+defined` | |
| `-` | (T, T), T integer | T | m <= a - b <= M | a - b | r == a - b | `-defined` | |
| `*` | (T, T), T integer | T | m <= a * b <= M: a relation when an operand is constant; when none is and the value of one is, at a symbolic instance, a const generic or a const expression that names one [CONST-1], derived when that relation over their product [REL-2] is or when the four products of a's and b's interval endpoints [OP-18] lie in [m, M]; and otherwise derived when those four products do | a * b | the corner hull of a * b; when an operand is the constant c, or its value is such a const generic or const expression c, and x is the other: r == c * x | `*defined` | |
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
| `reinterpret` | (Src), written <Src, Dst>: `i32` or `u32` and `f32`, or `i64` or `u64` and `f64`, either way | Dst | always | to an integer type: the value of Dst with the bits of a's encoding, NaN's being `0x7FC00000` for `f32` and `0x7FF8000000000000` for `f64`; to a float type: the value a's bits encode | none | none | |
| `fadd.strict` `fsub.strict` `fmul.strict` `fdiv.strict` | (F, F), F float | F | always | the IEEE 754 sum, difference, product or quotient, rounded once | none | none | |
| `fsqrt.strict` | (F), F float | F | always | the IEEE 754 square root, rounded once | none | none | |
| `ffma.strict` | (F, F, F), F float | F | always | the IEEE 754 fusedMultiplyAdd of a, b and c: a * b + c, rounded once | none | none | |
| `fneg` | (F), F float | F | always | a with its sign bit flipped, and NaN for NaN | none | none | |
| `fabs` | (F), F float | F | always | a with its sign bit cleared, and NaN for NaN | none | none | |
| `fcopysign` | (F, F), F float | F | always | a's magnitude with b's sign, a NaN b counting as positive; NaN when a is NaN | none | none | |
| `fmin` `fmax` | (F, F), F float | F | always | the IEEE 754-2019 minimum or maximum: NaN when either operand is NaN, and -0 below +0 | none | none | |
| `ffloor` `fceil` `ftrunc` `froundeven` | (F), F float | F | always | a finite a rounded to an integral value of F toward -infinity, toward +infinity, toward zero, or to nearest with ties to even, a zero result having a's sign; an infinity for itself; NaN for NaN | none | none | |
| `frem` | (F, F), F float | F | always | NaN when a or b is NaN, a is infinite or b is zero; a when a is finite and b infinite; otherwise a - b * t, exactly, t being a / b truncated toward zero: the remainder with a's sign, a zero result's included, not the IEEE 754 remainder | none | none | |
| `feq` `flt` `fle` `fgt` `fge` | (F, F), F float | Bool | always | ordered: False() when either operand is NaN, and otherwise True() exactly when a = b, a < b, a <= b, a > b or a >= b | none | none | |
| `fne` | (F, F), F float | Bool | always | unordered: the negation of `feq` at (a, b), so True() when either operand is NaN | none | none | |
| `finf` `fnan` | (), written <F>, F float | F | always | positive infinity; NaN | none | none | |
| `band` `bor` `bxor` | (Bool, Bool) | Bool | always | the conjunction, disjunction or exclusive disjunction of a and b | none | none | `true` for `band`; `false` for `bor` and `bxor` |
| `bnot` | (Bool) | Bool | always | the negation of a | none | none | |
| `cvt` | (Src), written <Src, Dst>: one numeric type twice | Dst | always | a | when Dst is an integer type: r == a | `cvt.defined` | |
| `cvt` | (Src), written <Src, Dst>: two distinct integer types | Dst | min(Dst) <= a <= max(Dst) | a's integer in Dst | r == a | `cvt.defined` | |
| `cvt` | (Src), written <Src, Dst>: an integer type and a float type | Dst | a is exactly representable in Dst; derived when -2^p <= a <= 2^p, p being 24 for `f32` and 53 for `f64` | a's value, integer zero giving positive zero | none | `cvt.defined` | |
| `cvt` | (Src), written <Src, Dst>: a float type and an integer type | Dst | a is finite and integral, and min(Dst) <= a <= max(Dst) | a's integer, either zero giving zero | none | `cvt.defined` | |
| `cvt` | (Src), written <Src, Dst>: `f32` and `f64` | `f64` | always | a's value with its zero sign; an infinity with its sign; NaN for NaN | none | `cvt.defined` | |
| `cvt` | (Src), written <Src, Dst>: `f64` and `f32` | `f32` | a is an infinity or a NaN, or its value is exactly representable in `f32` | a's value with its zero sign; an infinity with its sign; NaN for NaN | none | `cvt.defined` | |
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
| `clear`, called through its record | (W), W left: the window w; W as for `place_back`, the record's drop bound on its element type being judged by [PROV-6] | unit | always | each element of w consumed in ascending index order, each taking its release [STOR-3]; w' holds none and keeps w's storage, capacity, ring head and pages, allocating nothing [STOR-8] | len(w') == 0; cap(w') == cap(w); a ring's head(w') == head(w) | none | |
| `free_empty`, called through its record | (W), W consumed: the window w; W is `Slots<T, n>`, `Ring<T, n>`, `Box<Slots<T>>`, `Box<Ring<T>>` or `Box<Paged<T>>`, w being a box's content | unit | len(w) == 0 | the window consumed and its storage released [STOR-3], a box's cell with it | none | none | |

In the table, a, b and c are the operand values in order and r is the result.
An integer T is an integer type [TYPE-1], or a type parameter whose bound admits only integer types [FN-2], of width K and range [m, M]: [-2^(K - 1), 2^(K - 1) - 1] when signed and [0, 2^K - 1] when unsigned.
A float F is a float type [TYPE-1] or a type parameter whose bound admits only float types, and a conversion's written endpoints Src and Dst are numeric types or type parameters so bounded [TYPE-5].
The endpoints of a's and b's intervals [OP-18], read in the state before the step, are a0, a1 and b0, b1; for a shift, s is [b0, b1] when b1 <= K - 1 and [0, K - 1] otherwise; bitlen(x) is the number of binary digits of x >= 0, with bitlen(0) = 0; and wrap_T(z) is the value of T congruent to z modulo 2^K.
An operand is constant when the state holds it as one value [STATE-1]: an integer whose interval is one value, or a float the state maps to one float value, which denotes its exact value.
In a window row, a window marked left is read before the step and holds the row's content after it, and a window marked consumed is consumed by the step; w, dst and src are the windows' contents before the step and w', dst' and src' after it; len, cap and head are their measures [TYPE-12]; w[i] is the element at logical index i, and w[i..j) the elements from index i up to j - 1 in order.

Integer rows compute over mathematical integers, never by a host language's overflow or undefined behavior, and float rows compute in IEEE 754's binary32 and binary64 formats in the default environment, rounding to nearest with ties to even, which no program changes.
A float type's values are its finite values, both zeros among them, its two infinities and one NaN: every encoding of a NaN encodes that one value, so no row tells two of them apart, and a row whose IEEE 754 operation gives a NaN gives NaN.
Every row's Result value is defined at every operand value its Domain admits, and a row whose Domain is always is total.
A row is pure: it reads its operand values and gives its result, and a window row's reading of the window and writing of its content are the accesses of the construct that applies it [GRAM-13].
A row executes with no test of its domain: no runtime test, trap or fallback is added, and a proved domain may be stated to lowering as a fact [DIAG-2].
Evaluating a domain query or a checked row applies no row outside its Domain.
The table is the complete inventory of operations.
A row applied to operand values gives one value [EXEC-1], whether or not the program applies it there: a result fact may name the value of a row at given operands, and every application of that row to equal operands gives that value.

The Domain cell states the condition under which the row is defined, and the Domain predicate cell names the domain query whose value is that condition.
An occurrence of a row with a domain predicate owes its positive domain atom [REL-1]: that predicate, the row's selected type arguments in order and its operand values in order.
An occurrence of a row with no domain predicate owes the Domain cell's relation over its operands, which a Domain of always makes no obligation.
The Domain of an operation called through its record is that record's requirements [PRE-1], which the call owes [REL-6] in place of the row.
The obligation is derived in the state before the step by the one derivation [DER-1], never from the row's own result facts.
A positive domain atom is derived from a positive fact with the same components [REL-1], or by deriving the row's Domain cell over the operand values, a cell that is no relation being derived by the relation or the products it names.
When every operand is constant in the state at an obligation's point, a domain atom has its predicate's value at those values, of either sign, wherever the atom stands in that obligation's problem, in a fact as in the relation to derive.
A conversion whose written endpoints include a type parameter is judged at every pair of types the parameters' bounds admit, each occurrence of one parameter receiving the same type and distinct parameters varying independently: its Domain is always when it is always at every pair, and a domain atom over a constant operand is derived when it holds at every pair, refuted when it fails at every pair, and otherwise unproved.
This judgment inspects at most the 100 ordered pairs of numeric types and invents no numeric capability for an unbounded parameter.

A result fact is a relation [REL-1] about r and the operand values, in one of four forms.
A fact written plainly holds of every application.
A fact after "when C:", C being over interval endpoints, is published only when C holds at the step.
A fact after "when G:", G being over operand values, is the clause that the fact holds where G holds: it is published at the step, and the derivation judges G wherever the clause is read [DER-1].
A fact "for each integer j >= 0" is a family, which the derivation instantiates at each j that a literal of the problem compares the fact's value with [DER-1].
A fact holds from its step on [STATE-1], and at a point whose facts are contradictory by the theory step of the one derivation [DER-1] with no case tried a row publishes nothing, every relation being derivable there already.
The corner hull of an expression is the least and greatest of its values at every combination of interval endpoints, published as lo <= r and r <= hi, each limited to the range of the Result type, as an interval [lo, hi] in a cell is; where a cell says that x is split, x's interval is first divided into its negative part and its nonnegative part, a divisor's nonnegative part starting at one, and the hull is taken over the nonempty parts.
Each corner hull is exact for its expression, which is monotone in each operand while the others are fixed, and each bit row's bounds hold for nonnegative operands, whose two's-complement bits are their binary digits.
When every operand's interval is one value, the hull of an integer result is the row's value at those values.
Every hull, interval and condition is computed over mathematical integers with i128 arithmetic, and a fact any of whose computations does not fit i128 is not published.

The rounding of a finite value v to a float format selects among candidates: the format's finite values together with -2^(E + 1) and 2^(E + 1), E being the format's largest exponent, 127 for binary32 and 1023 for binary64.
A candidate is even when the least significant bit of its encoding is zero, and -2^(E + 1) and 2^(E + 1) are even.
The rounding is the candidate nearest v and, of two equally near, the even one (IEEE 754 roundTiesToEven, with gradual underflow); a selected -2^(E + 1) or 2^(E + 1) gives the infinity with v's sign, and a selected zero the zero with v's sign.
Where a conversion into a float format falls outside its Domain, its operand is finite: an integer, or a finite value of the wider format.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [OP-17] at the occurrence's node, payload its obligation, the positive domain atom or the Domain relation, and its disposition [DIAG-1], with a repair [DIAG-5].

### The interval of a value

[OP-18] The interval of an integer value v at a program point is [lo, hi], where lo is the greatest integer c for which the facts of the state at the point together with v <= c - 1 are contradictory by the theory step of the one derivation [DER-1] with no case tried, and hi is the least integer c for which they are contradictory together with v >= c + 1.
The range of v's type is among those facts [STATE-2], so lo and hi lie in it.
At a point whose facts are contradictory with no case tried no interval is read, since no row publishes a fact there [OP-17].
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
A reserved name in a covered role is rejected by [TYPE-6]'s inventory, judged before freshness ownership; the reservation keeps the resolution of operations and functions context-free [META-2] and keeps a field-access place from being read as a dotted operation name.
A spelling that names no family is judged in the resolution stage, and every other failed resolution in the semantic stage [DIAG-4].
Rejection: [OP-7] at the occurrence's call or infix node, or, for an extra operand or an operand of a type no row of the family takes, at the first such operand in source order, payload the spelling and the failed resolution: no family, a wrong argument count or kind, a written argument the row does not take, or agreeing operands with no row whose Operand types cell their types or the written type pair meet.

[OP-3] A float row whose result is rounded carries the mode word strict, a float row whose result is exact or selects one of its operands carries no mode word, and a conversion that rounds into a float format carries the mode word nearest, which names its rounding.
A strict row computes its IEEE 754 operation with no reassociation and no contraction [OP-17].
Rejection: none.

### Places, conditions and measures

[OP-4] A subscript selects one element place of a base whose type's Subscript cell [TYPE-12] admits it, its offset has that cell's offset type, and the place it selects has the cell's element type.
The element type is derived from the base place's already-fixed type [TYPE-5] by the declared-type selection that types a field suffix, written where the binding carries an annotation and derived at a body binding, never from an expected type or cross-statement inference.
A base that a cell holds is the place that the field step selecting the cell's content names [TYPE-12], subscripted as every base is, and a constant array item is subscripted on the same terms [CONST-2].
A run selector, whose Subscript cell selects a run of elements [REF-4], is admitted exactly as the complete place of its borrow, as the base of its length measure [TYPE-12], or as the base of a further element subscript, whose element place is an ordinary element place.
The run a range step selects is also admitted as the base of another range step [REF-4].
A run selector denotes exactly the place its borrow resolves to [REF-1], with the same overlap judgment [OWN-7] and parallel permission [PAR-1, PAR-2], and the bounds and offset judgments below apply to it as to an element subscript.
Evaluating a run selector makes the reads [REF-4] states for its selection wherever it is written, and forming a reference to the run adds those [REF-4] states for the formation.
A base whose cell holds an entry under every key [TYPE-12] takes as its offset the byte-run reference or the key-set place its cell names, a key-set place admitted only as the complete place of a borrow; such a subscript owes no obligation and reads or writes with no runtime check in every build mode.
Evaluating such an offset reads the bytes the reference names or the key set at that place. The offset a byte-run reference gives is the value of the bytes it names, over their whole run, at that evaluation; a key-set place gives the selection of entries that [PRE-1] states. Two offsets that byte-run references give are the same value [OWN-7] exactly where the two reads of their bytes are one value without a proof, which [STATE-3] judges across a write between them as for any other read.
A subscript whose base's cell bounds it by the base's length owes the bounds obligation that its offset is less than that length [TYPE-12]: the offset is a logical offset whose storage slot WIN-1 fixes, so the obligation is against the length, the runtime length for a runtime-capacity or paged base, and never against the capacity.
The slot map's injectivity [TYPE-12] carries that logical conclusion to storage, its premise that the length is at most the capacity standing in every state, so no subscript owes a separate obligation for it, and a chain owes one obligation per subscript.
The obligation is derived by the one derivation [DER-1], and this rule grants no route of its own; a derived subscript reads or writes with no runtime bounds check in every build mode, and the checked program records the derivation [DIAG-2].
A subscript in an assignment target forms the selected place without reading its value: its base and offset are evaluated during target evaluation, and its obligation is the same in target position [SET-1].
A derived bound neither narrows nor authorizes narrowing the offset or its scaled byte offset, and address formation also obeys [STOR-6].
This rule is judged in the semantic stage [DIAG-4].
Rejection: [OP-4] at the subscript's selector, or at its offset for a condition on the offset, payload the condition that fails: a base whose cell admits no subscript, a run selector in another use, an offset outside its cell's offset type or exact value mode, or the bounds obligation with its disposition [DER-1], with a repair [DIAG-5].

[OP-5] Every branch condition has exact own value mode and the Result type of the operation table's comparison rows [OP-17], and a branch condition that its basis already decides [DER-3] is rejected, as redundant or as decided.
No integer, other enum or implicit truthiness conversion is admitted [TYPE-4], and the implicit-read case is exclusive: a use of a reference binding where its referent's value is required is rejected by [TYPE-7], and this rule forms no candidate.
A branch condition is executed control flow [GRAM-6], and the type judgment alone creates no runtime check or effect.
The redundancy judgment applies to the condition of every branch statement and branch value, each further conditional link included [GRAM-6, GRAM-7].
Its query point is after the condition's own evaluation, obligations, effects and facts and before the facts its edges publish [STATE-2].
A nongeneric body is judged at its own instance, and a generic body once at the symbolic instance of its own parameters under their written bounds [FN-2], which a concrete instance does not judge again.
In a state whose facts and type ranges the basis finds contradictory [DER-3], the condition is admitted, structural reachability being judged by [FN-11].
Otherwise the condition is decided true when its basis [DER-3] at the query point decides the relation its true edge publishes [STATE-2], and false when it decides the relation its false edge publishes; no certificate takes part and the judgment publishes nothing, true is tried first, and a condition that neither decides is admitted.
Deleting a decided test and its dead branch therefore removes no fact of its edges that a later obligation could use.
A condition so decided is redundant when deleting its test and its dead branch, with nothing written in their place, leaves an admitted form that does what the program did; the form counts as admitted when, with every statement the deletion leaves unreachable [FN-11] deleted too, only rejections whose disposition is redundant or decided remain. The deletion does so when all of these hold: the condition calls no function, whose effects, waits and published facts would go with the test; every started strand that was joined before an executable statement the deletion leaves is still joined before that statement [WAIT-3], a statement whose delivery it binds counting as left; and the deletion leaves the selected branch a block or a link of its chain, or leaves the selected branch's statements in the enclosing block with all of these holding: no value is bound, or the selected branch delivers nothing, or only its last statement delivers and that statement is a delivery or a form the binding can take [GIVE-1, GRAM-7]; no binding of the branch's block is released at its end by a release that does work [TYPE-12, STOR-3], which the deletion would delay; and no name the branch's block declares competes [TYPE-6] with the binding its delivery gives a value to, or with a declaration of a reachable later statement of the enclosing block, nested ones included. Otherwise its disposition is decided [DIAG-1].
This rule is judged in the semantic stage [DIAG-4].
Rejection: [OP-5] at the condition's expression, payload its value mode and type, or the disposition redundant or decided [DIAG-1] with the condition, its truth and the deciding facts, and a repair [DIAG-5] that removes the test, its dead branch and every statement this leaves unreachable [FN-11], and keeps the selected branch's execution and delivery [GIVE-1]; for a decided condition the repair also ends the selected branch in one delivery, or, where the program released or joined, calls the release [PRE-1] or names the started strand's binding, or, where the condition calls a function, binds that call's result before the test, or, where a name of the selected branch would compete, renames it.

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
Both growth rows keep their whole-cell effect rows [PRE-1], their reference validity governed by REF-2, their parallel permission by PAR-1 and their facts by the places they change [STATE-3] and their Result facts [OP-17].
Clearing ends the lifetime of every filled element, each taking its release in ascending logical index order by the walk of [STOR-3]; for an element type whose release is empty it visits no element and its cost is independent of the length and the capacity, and otherwise it visits each of the old elements once, its cost growing with their number and their own release work.
Clearing ends every reference into the window formed before it, whatever bound it was formed under: each element, range and page reference, an empty range included, becomes invalid [REF-2], and no later placement makes it valid again, while a reference to the window itself names the window and stays valid.
A reference into a window is formed under a bound and is valid only while that bound holds: an element reference under its index being below the length, a range under its end being at most the length, and a page reference while its captured initialized extent stays filled [REF-4].
An end placement keeps such a reference valid, and an end take or a removal at an index, each the window row itself, ends every such reference formed before it, including one whose bound still holds after it [REF-2].
A split, the window row that hands a window's elements from an index on to another window, and a call of a user function, or through a function parameter, whose row writes the window's last or filled part [WIN-2] each end every such reference whose bound is not proved in the state after it, the row's result facts or the call's postconditions included [OP-17, CALL-6, DER-1], and end one whose bound is proved there only by REF-2's other invalidations.
Writing one element is no window row: it is the ordinary assignment [SET-1], whose old value takes the disposition of [WIN-4].
This rule is judged in the semantic stage [DIAG-4].
Rejection: [OP-10] at the call, payload the argument's shape and the row's admitted shapes, with a repair [DIAG-5].

[OP-11] An exchange [GRAM-13] of two owned places of one type writes the second place's old value into the first and the first place's old value into the second in one step, and every possible pair of its two targets is equal or disjoint, neither possibly a proper ancestor of the other.
When the two places are one place the store is unchanged, so an exchange of two elements of one window needs no test that their indices differ [EFF-5].
Equal captured targets, and slots of equal depth under containing paths that are identical step for step or differ only in index steps as [OWN-7] reads them, meet the equality allowance; equal descendant covers alone do not.
That admission concerns its own two arguments: against any other statement an exchange is judged by the ordinary pairwise rule on its two write paths [PAR-1, EFF-5], so an adjacent statement touching either path denies overlap permission.
At every program point each place holds exactly one valid owner, with no hole, vacancy or second owner [WIN-3], and neither root is consumed: both bindings stay live.
The exchange is built in because no source body can write it without a hole [WIN-3], and its record gives its signature and its two write paths [PRE-1].
An exchange over a copy place is refused once at the written bound, as the spelling judgment of [OWN-1] is, and is not judged again at a concrete instance [FN-2].
This rule is judged in the semantic stage [DIAG-4].
Rejection: [OP-11] at the exchange, or at its first operand for a copy place, payload the unproved proper-ancestry exclusion with its two targets, or the copy place, with a repair [DIAG-5].

[OP-12] An in-place update [GRAM-13] of an owned place p by a call of a function f whose first argument is p itself is atomic, p's old value entering f by value and f's result being committed to p with no program point between, exactly when f returns p's type with no failure exit and f's declared row writes, moves out of and frees no prefix of p.
The first argument carries the spelling [OWN-1] gives p's class and no other.
The place p is any owned place named by a path [REF-1] and writable under SET-1, a place reached through the referent of a reference parameter whose declared row writes that path included, and the update's effect is a write of p [SET-1].
The function f has no failure exit when every declared result ordinal has p's type and no routed postcondition removes a normal return.
The row of f may read anything and write disjoint storage [EFF-5]; the first argument reads every place an offset of p reads, and EFF-5 refuses a row that writes one of them, so p is located once, at the call's first argument, and the place SET-1's target evaluation names after the call is that same place.
Nothing is said about termination, and a failure is a variant held in the place, not a second result.
A call whose function fails the result condition is no in-place update and is judged as an ordinary assignment [SET-1], in which the consumed argument would end the target root, a rejection of OWN-17.
The overlap permission of an in-place update is judged, as every member's, by [PAR-1, PAR-2].
This rule is judged in the semantic stage [DIAG-4].
Rejection: [OP-12] at the call, payload the substituted path of p that the row of f writes, moves out of or frees.

[OP-13] A construction record [PRE-1] gives a new value with new storage, whose size it computes at run time from its own count as [OP-9] states, and allocation is total [STOR-8], so no construction has a failure for exhausted storage.
A construction writes its type arguments at every call [FN-2]; there is no type-qualified constructor spelling and no element-list literal in expression position [FORM-5].
A construction at count 0 of a runtime-capacity shape or of paged storage places its content as the type property table states for capacity 0 [TYPE-12].
The construction of segments from a list of lengths builds one segment for each length, segment k holding as many elements as the list's k-th length; its element total, the sum of the lengths, is a runtime sum that no term states, and its run's block holds one more boundary than the list has lengths and that total of elements, its size computed as OP-9 states, its result being the cell itself.
The construction from a full array consumes it into a full window, and the construction into an array consumes a window whose length equals its capacity.
The result of a construction that is given a value or elements holds them: a box and a frozen object hold the value as their content `inner`, a window made from an array and an array made from a window hold at each index the element given at that index, and a filled array or run of segments holds the value at every index.
The page length B of paged storage of an element type is the largest power of two whose product with the element's stride ceiling [OP-9] is at most 4096, or 1 when that stride ceiling exceeds 4096; it depends on the element type alone and is the same on every qualified target, and the record that returns it publishes only its declared postcondition, so B supplies no acceptance fact.
A paged storage of positive capacity allocates ceil(cap / B) pages: page 0's allocated length is the least power of two at least the capacity when the capacity is below B, and B otherwise, and each later page has allocated length B; the logical capacity remains the requested count, and the element coordinates remain the page-and-offset map of [WIN-1].
Rejection: none.

[OP-14] The window row whose Operand types cell consumes its window frees an empty window: it admits an argument exactly when the argument's shape is in that cell, of an affine and of a linear element type alike, consumes it and runs its storage release [STOR-3], freeing a box's cell with it; that its length is zero is its record's requirement [PRE-1, REL-6].
Its shape parameter is compiler-owned and admits more shapes than OP-10's window parameter; at a boxed argument the row's length reads the box's content, as any content is reached [TYPE-12, OP-4].
A linear element type stays linear [PROV-6]: the proof is about the runtime length and never about the class.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [OP-14] at the call, payload the argument's shape and the row's admitted shapes, with a repair [DIAG-5].

## 9. Functions, calls and effects

This chapter owns the callable boundary and function completion, effect rows and their exactness, the interference of a call's arguments, recursion and guaranteed self-tail calls, waiting functions, failures as values with match coverage and the forwarding of a failure, the host call model, and host execution events: a context starts a host call, the host produces its outcome, the context resumes with that outcome, a context ends the execution, or the host terminates it. Each event names its source, its context, the outstanding call it concerns and its change of state.

[FN-1] A function's callable boundary is everything a caller reads of it: its parameters' modes and types, its ordered results' modes and types, its effect row [EFF-1], whether it waits [WAIT-1], whether it is repeatable [REP-1], and its ordered requirements and ordered postconditions [REL-1].
Every caller, a recursive one included, reads the callee's boundary and never its definition, so a call is checked through the boundary and never by unfolding a body.
A function returns owned values only [GRAM-3, REF-3]; a position found by a search is returned as an index with its bounds relation as a postcondition.
A function writes one result or a list of two or more [GRAM-2]. Each result is one result ordinal, numbered from zero in written order, and the binder spellings of a list are distinct [TYPE-6]; every result judgment applies to each ordinal on its own. A binder's spelling is required, takes no part in the equality of callable signatures, and denotes no runtime storage.
A list's ordinals are handed back together, and a caller names them only through a destructuring binding [GRAM-4]; no expression position produces a result list.
The requirements and postconditions are interface propositions: a Whitefoot definition proves its postconditions [REL-6], and a definition the build supplies satisfies its boundary [SCOPE-3].
The row states which state supplied through reference parameters the function observes or changes, and it is checked both ways against what the body exhibits [EFF-2].
Strengthening a requirement or a postcondition changes the interface every caller sees.
A generic function carries the same boundary over its written type, const and function parameters, and each concrete instance substitutes them before its calls and its body are checked again [FN-2].
A function parameter's signature carries the same parts and is formed as a callable declaration's [FN-3]; an actual's refinement of it is checked at the binding [FN-4], and the selected actual satisfies its own boundary.
The visibility of a function's signature is the [TYPE-6] table.
A return statement writes one expression for each declared result, and expression i produces exactly result ordinal i's mode and type, with no conversion [TYPE-4].
A use of a reference binding where its referent's value is required is [TYPE-7]'s judgment, and a returned reference is [REF-3]'s, so neither forms a return candidate here.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [FN-1] at the return statement, or at the extent of its expression whose mode or type differs, payload the declared result list, the written one, and which of count, mode or type differs.

[FN-11] A function completes only by an edge to its return sink: on one structural normal-control graph over its resolved body, every statement is reachable from the body's entry and the body's normal exit is unreachable.
The graph's edges are those the Control cells of the construct table give [GRAM-13]. A statement's normal successor is the entry of its next sibling statement in its block when one exists, and otherwise that block's normal exit; a block's entry reaches its first statement, or its normal exit when it holds none.
The body's normal exit has no successor. The edges are structural: no constant evaluation, proof or backend reachability removes one.
A call with a normal result edge keeps that edge, so it never proves divergence and never stands for a return, even though whether an outside resource is available lies outside the guarantee [SCOPE-3].
Every function completes by a written return whatever its result type; there is no implicit return.
Of several unreachable statements, the one reported follows the deterministic traversal of [DIAG-4]; a statement after a value delivery in the same block is [GIVE-1]'s judgment and adds no rejection here.
An unreachable statement is rejected before any invariant of the function is judged, and only a reachable loop header or invariant statement is judged as one [REL-6].
The graph, its reachability, and every call and invariant identity of the source are kept for audit even when one concrete instance is proved uninhabited [STATE-1]; that proof changes only the instance's checked disposition and lowering authority, and never erases a source node or narrows the written row.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [FN-11] at the extent of the unreachable statement's production, or at the function declaration with the extent of its body's closing brace, payload which of the two conditions fails.

[FN-7] A program's entry is an ordinary function, which the build selects and calls with ordinary arguments [PROG-3].
Its effects, contracts and source calls follow the ordinary function rules. A module program names its entries in its graph [MOD-9]. Outside entry selection the name `main` has no special meaning.
Building and binding the arguments and reading the normal result belong to the build invocation.
Rejection: none.

[FN-10] A call marked as a guaranteed self-tail transfer [GRAM-5] transfers to the enclosing function without keeping the current activation or growing the stack for the transfer, and it is admitted exactly when these three conditions hold:

1. It is the sole expression of a return statement, and its callee resolves directly to the enclosing source function at that function's own generic arguments [FN-6]; a call to another function, a mutual-recursion edge and a call through a function parameter each fail this condition.
2. After the actual arguments are evaluated in their declared order, each path in a reference argument's path set [REF-1] and each path of a key set the argument depends on [PRE-1] has a reference parameter of the current function as its root.
3. Every still-live owned binding, the parameters included, admits its ordinary scope release [PROV-6], and no live valid reference binding has a path rooted at a binding whose release is nonempty, since that release runs before the transfer. A release is nonempty when its type's release graph [STOR-3] can perform an action, a type parameter read at its written bound [FN-2].

Every ordinary call and return judgment still applies, contracts, effects, ownership and reference validity included; the marker supplies no proof and changes no result shape [FN-1].
The checked program represents every remaining release [DIAG-2]. After all actual values are captured, those releases run in their ordinary order, then every parameter receives its captured argument, all together, and execution restarts at the function's entry; no caller continuation, result copy or release remains after the transfer.
The transfer leaves the current activation, so before it the activation joins every context its spawns started and has not yet joined [WAIT-3]; a started context holds only the values moved or copied into it, so no reference reaches the replaced activation.
An unmarked call carries no transfer guarantee. The guarantee bounds only the stack the marked transfer keeps, not the stack or heap that argument evaluation, release or the rest of the program uses, and it does not prove termination.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [FN-10] at the marked call, payload the failed condition and the offending argument or owner.

[WAIT-1] A function that declares that it waits [GRAM-2] is a waiting function, and a waiting call or an atomic statement [SHARE-2] is admitted only in the body of a waiting function.
The declaration is part of the callable boundary [FN-1] and is not an effect entry [EFF-1].
A call is a waiting call when its callee resolves to a waiting function, directly, through a named interface member, or through a function parameter whose signature waits [FN-3, FN-5].
A waiting step is a waiting call, an atomic statement, or the join of a strand that a starting call began [WAIT-3], which that call admits.
A waiting function is an ordinary function in every other judgment: its parameters, results, row, contracts, ownership and proofs are checked as any other function's, and a waiting call executes as an ordinary call in its caller's context unless it is spawned [WAIT-3].
The entry [FN-7] may be a waiting function, and a waiting entry runs in the root context [WAIT-2].
This rule is judged in the semantic stage [DIAG-4].
Rejection: [WAIT-1] at the waiting call or atomic statement in a function that does not wait, payload the callee or the atomic statement, and a repair [DIAG-5].

[REP-1] A function that declares that it is repeatable [GRAM-2] is a repeatable function: a call of it with the same argument values, made where every place it reads holds the same value, gives the same results and writes the same values, or runs without end alike, however often it is made.
The declaration is part of the callable boundary [FN-1] and is not an effect entry [EFF-1]; a function that does not declare it may be one whose calls repeat all the same, and no judgment infers that it is.
An evaluation is repeatable when it takes no input of the execution [EXEC-7], makes no host call [HOST-2] and starts no strand, reads, claims and makes no one-word cell [SHARE-3], and makes, grows and releases no storage of the heap, no object and no handle [EXEC-2, STOR-8]. The storage of its own bindings is not the heap's, and it may read and write what the heap already holds.
The body of a repeatable function has none of these, on any path:

1. a call whose callee's boundary is not repeatable, a call of a function parameter reading the instantiated formal's boundary [FN-5] and a recursive call the declared one;
2. a write of an entry of a keyed collection [PRE-1], or of the entries a key set selects, by an assignment [SET-1] or by an entry of a call's substituted row [EFF-5], where the written path is that of the whole entry or is known only to lie at or below a place that holds a keyed collection;
3. a release that does work [TYPE-12], of a value an assignment replaces [SET-1] or of one an edge or a statement releases [STOR-3];
4. a move out of a box's content, which frees the box's cell [WIN-3].

A repeatable function does not wait [GRAM-2, WAIT-1], so its body has no atomic statement and no starting call [WAIT-3].
A definition the build supplies for a repeatable declaration satisfies it as it satisfies the rest of the boundary [SCOPE-3]. No host function is repeatable, each call of one being an event whose outcome is an input of the execution [HOST-2, HOST-3].
This rule is judged in the semantic stage [DIAG-4].
Rejection: [REP-1] at the call, the written place, or the statement that releases or moves, payload the condition and the callee or the released type, and a repair [DIAG-5].

[EFF-1] An effect row is written by the productions of the fence below, and each of its entries names one path rooted at a reference parameter of the same callable, appears once in its category, is covered by no other entry of the row, and names a part or a page of a window only where the row names that window's length.

```wf-ebnf EFF-1
effects := "pure" | effect ("," effect)*
effect := "reads" "(" effect_path ")"
        | "writes" "(" effect_path ")"
effect_path := epbase epsuffix*
epbase := IDENT
epsuffix := "." IDENT | "." TYPEID "." IDENT | "[" IDENT erange? "]"
erange := ".." IDENT
```

A row lists read entries and write entries, each naming exactly one path, which is the one spelling of an entry [FORM-1]. A category may appear more than once in a row, and the canonical order is every read entry before every write entry, the entries of each category in the order of their reference parameters, and those of one parameter in the byte order of their paths. The empty row has the one spelling the first production gives it.
A path's root names the storage its reference parameter refers to, so a path never dereferences [FORM-1].
Frame residency is not an allocation, and allocation and release carry no effect entry [STOR-8].
The spellings `external`, `blocks`, `memory`, `world` and `capability` are not grammar atoms, effects or reserved words; they are identifiers wherever any other lowercase identifier is.
A path continues from its root through field selections, enum payload steps, measure names [MSR-1] and window-part names [TYPE-10, WIN-2], page selections [REF-4], and whole-index or range positions supplied as arguments. A by-value parameter has no entry: the call records the consumption or the read of its argument [EFF-5]. A signature holds no index expression; an index, a range endpoint or a page number enters a path only through a name that resolves to a value parameter of the same callable, its type the offset type that the value `offset` of the Subscript column states [TYPE-12], and stands for the value that parameter has at the call, so a place formed at a later value of the parameter is not that path. A bare parameter names the whole state that parameter supplies, and a field path only that substate.
For a parameter of either range-reference kind [TYPE-8], the bare root names its element storage, its length measure the captured length, and subscript and range suffixes select within that run [REF-4]; neither kind supplies a capacity, a head, window parts or pages. A measure path names the descriptor word that supports it [OP-15], so a path to a window's page count and the path to its `len` name one word, and they are one path where a path is repeated or covered below.
The row describes observations and changes of ordinary Whitefoot state. It does not tell memory from outside state, describes no scheduling mechanism and carries no capability category; every type follows the same path, exactness, substitution and ownership rules.
A read entry states every observation at its path and below it. A write entry states that the operation writes, replaces, moves out of or frees the storage at its path and below it, so it states every access there.
An entry is covered by another entry of the row when it is a read entry and the other is a write entry whose path followed by zero or more suffixes is its path, or when both have one category and the other's path followed by one or more suffixes is its path.
A step of an entry's path that names a window part [WIN-2] or a page selection [REF-4] names a part or a page of the window whose path is the steps before it. The row names that window's length when an entry of either category names the window's measure `len` or its page count, or has a path that followed by zero or more suffixes is the window's path. An operation that reaches a part or a page observes the length that bounds it.
A write entry whose path ends in a measure names the measure `len` of a window [WIN-1], and neither its page count nor the length of one of its pages, which change only with that `len`. An operation that changes a measure other than these writes the value that has the measure, or, where the measure is fixed when the content of a cell is allocated, as a capacity and the length of a segment are, the whole cell.
The rejected conditions, conditions 1 to 9 judged in the semantic stage and condition 10 in segment judgment's segment derivation step and in the complete derivation stage [DIAG-4]; the semantic stage judges the entries in written order, each for conditions 1 to 7 in turn, once every entry meets those, in written order for condition 8, and, once every entry meets that, in written order for condition 9:

1. a read entry after a write entry, at the complete `effects`;
2. an entry whose root is no reference parameter of the callable, at the entry;
3. an entry with a step its type does not supply, at the entry;
4. an entry with an index, range or page position whose name resolves to no value parameter of the callable with that offset type [TYPE-12], at the entry, with the first such name and a repair [DIAG-5];
5. an entry that an earlier entry of its category comes after in the canonical order, at the complete `effects`;
6. a write entry that names a measure other than the `len` of a window, at the entry, with a repair [DIAG-5];
7. an entry whose path is repeated in its category, at the entry;
8. an entry another entry covers, at the entry, with the first covering entry in written order, the disposition redundant [DIAG-1] and a repair [DIAG-5] that deletes the covered entry;
9. an entry that names a part or a page of a window whose length the row does not name, at the entry, with the path of the first such window along its path and a repair [DIAG-5];
10. a derivation that fails at a production of the fence above, at the bytes, the failure boundary [GRAM-1], with the expected terminals.

Rejection: [EFF-1] at the failed condition's site, payload the condition and the fields it names.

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
This rule is judged in the semantic stage [DIAG-4].
Rejection: [EFF-2] at the exhibited access no entry covers, or at the declared entry no access exhibits, payload which of the two directions fails and the path, and for a declared entry no access exhibits the disposition redundant [DIAG-1] and a repair [DIAG-5] that deletes the entry from the row and from the row of the declaration that corresponds to the definition [MOD-7].

[EFF-3] A call licenses deduplication with, and reordering past, an equal call with equal arguments when its row is empty, its boundary reaches no one-word cell [SHARE-3], it is not a waiting call [WAIT-1], it creates no new storage identity, neither an allocation nor an object [EXEC-2], and executing it reads no input of the execution [EXEC-7] and executes no starting call [WAIT-3].
The ground is that the heap a call takes from is finite and a duplicated take is a different program [STOR-8], that two creations give two objects, each with storage of its own that a write to it or its release reaches apart from the other [SHARE-1], that a waiting call's changes to shared objects, like the reads and claims of a one-word cell, take effect in the execution's order and appear in no row [SHARE-3], that two reads of an input, every outcome of a host call among them [EXEC-7], may give two values, and that a started context has effects and an end of its own.
A member that an implementation overlaps [PAR-1, PAR-2] is no starting call, so that choice does not change whether a call is licensed.
Eliminating an unused licensed call also needs a proof of termination, and the language has no termination checker, so an unused call is not eliminated.
The empty row excludes state reads and state writes and does not promise termination.
A call that exhibits a write may remain observable when its result is unused, and a call on fresh local state keeps that instantiated effect even though it frames out of the enclosing row. No optimization erases, duplicates, speculates or reorders either call unless ordinary effect-path overlap, closed-state, escape, ownership, control, result, release and surviving-observer proofs establish that exact transformation.
Rejection: none.

[EFF-5] At a call, the callee's row with the actual arguments substituted is compared in pairs: every compared pair of overlapping paths of which at least one is a write is proved disjoint, and every path of the callee's contract-read footprint rooted at a reference parameter of the enclosing function is named by that function as clause 1 states.
A call's accesses are its substituted row's reads and writes and its argument evaluations as stated in clause 2; its definition, a Whitefoot body or one the build supplies, adds none and is never inspected.
Each path rooted at reference parameter i takes actual argument i's path, and each index or range endpoint name takes the value its own argument supplies [EFF-1].
The substituted effects are compared in pairs: every two that different arguments supply, and every two that one reference argument supplies whose declared paths do not overlap at every position.
The callee's contract-read footprint is every place read through a reference parameter by the requirements and postconditions the call is checked against [REL-1]. After definitions expand it includes range clauses with their binder bounds, guards and conclusions, entry-state reads [MSR-3], measures, and the type invariants its parameters take.
The length of a parameter of either range-reference kind is no place read there: its formation captured it [REF-4], so no write changes it.
A subscript or range position on a footprint path is either kept, standing for its value at the call, or widened, standing for the whole run at that position. A position is kept when it depends on neither a clause-bound variable nor the result and either lies in a requirement or is formed by arithmetic from literals, named constants, const generics and whole by-value parameters; every other position is widened, a postcondition reading the state its return leaves. So a footprint path through element k of a field, with k bound by the clause, contributes the whole field.
Each footprint path rooted at reference parameter i takes actual argument i's path and joins the comparison as a read supplied by argument i, compared only with effects other arguments supply. The footprint serves only this comparison and the naming clause 1 asks for; the declared row and its exactness [EFF-2], reference invalidation, the caller's facts and scheduling use the call's accesses above.
At a call other than the built-in swap [OP-11], each key-set place on which reference argument i depends [PRE-1] joins the comparison as a read supplied by argument i, compared with every effect of the call, argument i's own included, since an entry an argument reaches may hold the set that selects it. It serves only this comparison.
Two declared paths rooted at one parameter overlap at every position when one is the other followed by zero or more suffixes, or when the first pair of steps at which they differ is one that [OWN-7] and [WIN-2] fix as overlapping whatever values the positions take: two payload steps naming different variants, an index, range or page position and a window's last or filled part, a page position and an element index or range position, a window's next and free parts, or its last and filled parts. Steps compare as written, so two positions of one index, range or page kind are one step exactly when they name the same value parameters. A read of element i and a write of element j of one parameter are therefore compared, and so are a read of a range and a write of an element, while a read of the whole parameter and a write of one of its elements are not, nor are a read of one variant's payload field and a write of another variant's.
Two effects one argument supplies whose declared paths overlap at every position reach that storage through that one parameter, and the callee's body is checked against both [EFF-2]; their writes still act on the caller's facts and invalidate references under clause 3.

1. Two compared effects on overlapping paths [OWN-7], at least one a write, are proved disjoint: by different roots, by index and range positions proved apart, by page positions proved distinct, or by an index, range or page position proved apart from a window's next or free part [WIN-2]. A footprint path that the substitution roots at a reference parameter of the enclosing function is admitted only where that function's row or contract-read footprint names a path at or above it [STATE-6]; every other compared path rooted at one is an access of the body, which the row covers [EFF-2]. Read/read overlap is admitted. The built-in swap [OP-11] is the one operation whose two arguments may name the same place.
2. An argument contributes the reads of the places its offset and endpoint atoms read, compared with effects other arguments supply. A by-value argument adds a consumption of its owner for a move [WIN-3] or a read of its place for a copy.
3. Every live reference, an actual argument included, receives the invalidations of every substituted write under [REF-2]. A content write at or below its captured target preserves it; being an argument does not protect it from another actual's destructive ancestor write.

A function body is checked against its own row: every statement's effect and every callee's substituted row are exactly covered by the declared row [EFF-2]. A call through a function parameter uses the formal's row, each instance is a direct call, and a supplied function may refine the formal signature [FN-4].
This rule is judged in the semantic stage [DIAG-4].
Rejection: [EFF-5] at the call, payload both substituted paths of the pair, or the footprint path that is not named, and a repair [DIAG-5].

[ERR-1] A recoverable failure is an ordinary value of one of the two prelude enums that carry a failure or an absence [PRE-1], dispatched by a match [GRAM-12]; there is no exception, unwinding or panic value.
Rejection: none.

[ERR-2] A match is exhaustive: after [GRAM-12]'s arm judgments, each value of its scrutinee's type is selected by exactly one arm.
A labeled arm selects the values its label names [GRAM-12]. An else arm, at most one and the last, selects every value no labeled arm names, and it selects at least one value.
The values of an integer type are its decoded values, max(T) - min(T) + 1 of them counted as a mathematical integer, so a match without an else arm over an 8-bit type names 256 values and one over a 64-bit type names 18446744073709551616.
For a type parameter, coverage holds for every concrete type its bound permits [FN-2].
This rule is judged in the semantic stage [DIAG-4].
Rejection: [ERR-2] at the match, payload the values no arm selects, the value two arms select, or the else arm that selects nothing, with a repair [DIAG-5], and every other match the same check reaches that leaves a variant unselected, each with the variants it misses.

[ERR-3] The forwarding construct [GRAM-4] is admitted when its operand is an owned value of the prelude's success-or-failure enum [PRE-1] and the enclosing function's result is an owned value of the same enum with the same failure type, with no conversion [TYPE-4]; the binding it introduces is the owned success payload [TYPE-5].
Operand evaluation follows [OWN-1]: an owned place takes that rule's copy or explicit-move spelling, and an operand that is not a place supplies its owned temporary.
A place reached through a reference, a reference binding used without dereference, a dead root, and an outer affine root consumed inside a loop keep their [REF-2], [TYPE-7], [OWN-1] and [OWN-11] judgments; forwarding grants no read-through, move through a reference, revival, copy or loop escape.
The operand is evaluated once before its variant is dispatched. On success the payload is bound and control goes on; on failure the function returns the failure, and the checked program attaches a derived context record, the function and the node path, to that edge, with nothing written at the site.
That failure return is an exit of the function, where its postconditions are owed as at every exit [REL-6].
Forwarding is not an exception construct or a scope in which an exception may be thrown.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [ERR-3] at the forwarding construct, payload the operand's type and the enclosing function's result type.

[HOST-2] An execution's external history is the sequence of its host execution events, and appendix B gives the histories each host module permits; each event has a source, a context, the outstanding call it concerns and a change of state:

| Event | Source | Change of state |
| --- | --- | --- |
| call | a context | the context's host call becomes outstanding |
| produce | the host | the outstanding call's outcome is fixed; a deadline or a cancellation produces an outcome only while none has been produced, and an outcome once produced does not change |
| resume | a context | the context takes the produced outcome and goes on: a waiting host call completes once its outcome is produced |
| context end | a context | the return of the entry [PROG-3], once it ends the execution as [EXEC-8] states, or a waiting host call whose permitted histories end with it, ends the whole execution with a status [EXEC-8] |
| host termination | the host | ends the whole execution [EXEC-8], also at a point where no host call is outstanding |

A host call that does not wait completes without waiting for an outstanding outcome.
A host call that ends the execution does not complete; what holds after either end, the status reported and the first of several ends included, is [EXEC-8]'s.
Only a waiting host call ends the execution by a call, so no overlapped strand holds one [WAIT-2] and overlapped execution never moves one before an earlier statement.
Rejection: none.

[HOST-3] A host function, one an appendix B module declares and gives no body [PRE-2], is called by the ordinary call rules through its declared boundary alone, its type parameters included [FN-1, FN-2], and no call inspects or classifies the definition the build supplies for it [SCOPE-3].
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
clause_op        := compare_op | "+defined" | "-defined" | "*defined" | "/defined" | "%defined"
range_clause     := "forall" IDENT "(" range_binder ("," range_binder)* ")"
                    ("when" relation ("," relation)*)? ":" relation ("," relation)*
range_binder     := IDENT "in" affine_expr ".." affine_expr
affine_expr      := affine_term (affine_add_op affine_term)*
affine_term      := affine_factor ("*" affine_factor)?
affine_factor    := atom | call | "(" affine_expr ")"
affine_add_op    := "+" | "-"
```

The productions above are this chapter's; `atom`, `call`, `compare_op`, `place`, `fieldbind`, `proof_use` and the terminals belong to chapter 4's grammar, which names the four `truth_row` spellings as terminals of their own and admits none of them as the callee of a `call`, so a relation that begins with a truth row is a `truth_call`.
A comparison compares the mathematical values of its two sides. A domain atom is written as one infix `defined` row between two values, or as one domain query row [OP-17] applied to values; a domain atom written in a relation has positive polarity, and `bnot` of it has negative polarity.
A variant atom `e is V` compares the variant tag of the value e, whose type has variants, with V's number in the declaration order of those variants, and `e is not V` holds where they differ. `==` between two values of an equality type [OP-16] that is not an integer compares their corresponding integer parts and variant tags, each part through a payload of variant V compared where both values hold V, and `!=` is its negation. `P unchanged` is the comparison of versions [MSR-3] states.
The parts of a type are its integer parts and variant tags, those of every variant's payload included. An array of more than 512 parts, or whose number of parts the instance does not fix, is one part of a value equality, compared whole: the equality of the two arrays is one domain atom whose components are the two values in either order, which holds where they are one value [STATE-3]. No equality of elements is derived from such an atom, nor such an atom from the equalities of the elements or from two other such atoms. Any other array is compared element by element, and an array whose elements have no parts has none.
A truth row [OP-17] applied to relations combines them: `band`, `bor` and `bxor` take two relations and `bnot` one, and a combination nests to any depth.
A definition names the relation or the value its right-hand side states; its name stands for that right-hand side, substituted before formation, in each later definition and clause of its block.
A range clause `forall NAME(x in a..b, ...) when g1, ...: c1, ...` holds when, for every tuple of integers each within its half-open range, each conclusion c holds wherever every guard g holds and the reads that conclusion depends on are defined [REL-4].
This rule is judged in segment judgment's segment derivation step and in the complete derivation stage [DIAG-4].
Rejection: [REL-1] at the bytes, the failure boundary [GRAM-1], payload the expected terminals.

[REL-2] A value in a relation is a constant, a read, or the result, applied to values, of an operation table row that is no domain query row and whose domain holds for every operand of its operand types; an affine expression combines values with `+` and `-`, and with `*` where at least one of its two factors is a constant expression.
- A constant is a typed integer or float literal, a named const [CONST-2] or an integer const generic [MSR-6]. A constant expression is an affine expression whose values are all integer constants; it folds to one mathematical integer, exactly, with no bound on its size.
- At a symbolic instance a const generic is a constant whose integer nothing fixes, so a constant expression that names one folds to no integer there, and a product by it is formed from its two factors, each written as a sum of terms, a term being an integer times values that are no integers. Where one factor is a single term, the product is the sum of its products with the terms of the other, the integers multiplied and the other values kept as the factors of one value; where neither is, it is one value whose factors are the two sums. Two such values are one exactly where their factors are the same, in any order and grouping. A const expression in a type [CONST-1] is read in the same way, a quotient or a remainder in it being a value of its own, and no other nonlinear relation is derived.
- Every integer value is its mathematical value, whatever its width and signedness, and the two sides of a comparison need not have one type. A row that converts between integer types is a row like any other.
- A row whose domain does not hold for every operand [OP-17] enters a relation only through its domain atom; its result is no value of a relation.
- `+`, `-` and `*` in a relation denote the mathematical operations and are no row of the operation table, so they owe no domain. `+` and `-` associate from left to right, and parentheses group.
- A read is a root followed by steps: a field selection, a payload selection `.V.f` naming a variant V and one of its fields, a referent selection [TYPE-7], a subscript by a value, and, as the last step, a measure that the selected value's TYPE-12 row has. Each field selection is accessible where the relation is written [MOD-5]. The roots each place admits are REL-3's.
- A value whose type is a truth value states a relation only as the operand of a variant atom or as a side of a value equality.
- A relation is formed over at most 4096 expression nodes once its definitions are substituted, each end of a range, each guard and each conclusion of a range clause being counted on its own.
- A relation evaluates nothing: it reads and writes no storage, moves and borrows nothing, adds no effect, and is erased before lowering, with no operation, branch or instruction of its own.
Rejection: none.

[REL-3] Each place a relation is written in has one row of the place table, which gives the roots its reads begin at, the version each root is read at, the state that proves each read's domain outside a range clause, what an instance substitutes for the roots, and the points where an instance is owed.

| Place | Roots | Version read | Domain of a read proved in | An instance substitutes | Owed at |
| --- | --- | --- | --- | --- | --- |
| requirement | the parameters, named consts, const generics, the block's definitions | entry [MSR-3] | the function's entry state after its earlier requirements | the arguments' values before the call | each call of the function, in the caller's state before the call's transfer, each requirement on its own, in written order |
| postcondition | the roots of a requirement, each result binder, and a route's field binders in place of its routed result binder | a parameter by [MSR-3]; a result binder at the exit | the selected exit's state | at an exit, the body's values there; at a call, the arguments' values before the call, the result and the written referents after it | each exit of the body its route selects [REL-6]; each clause in written order, and for each clause its selected exits in source order |
| type invariant | its binder, a value of the type that declares it | the value the site gives | the state of a function whose one parameter is the binder, after the declaring type's earlier invariants | the value at the site | each formation of a value of the declaring type; as a requirement after the written requirements, each parameter whose type, or whose referent, carries the invariant [INV-2]; as a postcondition after the written postconditions, each result whose type carries it and the exit version of each written reference whose referent carries it; and each edge leaving a block that holds a value whose type carries it as a shared object's state [SHARE-2]; at a function's boundary in parameter or result order, then in the carried set's order [INV-2] |
| loop header invariant | the bindings live before the loop and a counted loop's binder | the header's current values | each input of the header: its entry and each next-header input | the input's values | the header's base input and each next-header input, all of its invariants as one batch [STATE-5]; the inputs in source order and the invariants in written order |
| local invariant | the bindings live where it is written | the current values | the entering state | the current values | its point below |

- Each maximal sequence of local invariants in one block is owed in written order on entry to the next executable statement of that block, after the joins there [WAIT-3] complete normally and before the statement is judged. With no such statement the point is the normal block end after its joins and before releases [STOR-3]. Each derived target enters the state for the next invariant [STATE-2].
- A proof can read a binding of a starting call only once its own join has completed [WAIT-3], even where the target follows from the type alone. This availability condition leaves name lookup unchanged.
- A definition reads the roots of the requirement row and the earlier definitions of its block.
- A range clause's bound variables join the roots of the place it is written in; each is in scope in the ranges after its own, in the guards and in the conclusions. Its name is a fact's name: a requirement's or a postcondition's in the function's signature scope, a loop header invariant's in the header's scope, and a type invariant's among its declaring type's invariant names.
- A range clause's bound variable is an integer with no integer type, so it appears only where REL-2 reads a value as its mathematical value: as an end of a later range, as a side of a comparison, as a term of an affine expression that so appears, or as a subscript; neither it nor an affine expression over it is an operand of an operation table row, whether the row's types are written or come from its operands [TYPE-5].
- A type invariant's positions are those of the function instance after substitution [FN-2], so a position written as a type parameter bound to the declaring type is one of that type. A function other than the exchange [OP-11] whose definition the build supplies [SCOPE-3] owes its parameters' type invariants as requirements and gains none as postconditions; the exchange owes and gains none.
- In a generic function, and in a type invariant of a type with type parameters, a relation is formed at its symbolic instance, a value whose type is a type parameter taken as an integer, and again at each concrete instance, where `==` over a type that is not an integer is REL-1's value equality. A concrete instance in which such a value's type is one its use does not admit is inactive: it is owed nowhere and holds nowhere.
Rejection: none.

[MSR-3] A relation reads a parameter at its version at the function's entry, and a postcondition reads the referent of a reference parameter whose declared row writes it at two versions: a read through the parameter at its version at the selected exit, and a read under the entry former `entry(p ...)` at its version at entry.
- The entry former's IDENT is a reference parameter whose row writes it, and the former appears only in a postcondition [REL-5]. The steps inside the former apply before those after it, so `entry(buf^.len)` and `entry(buf)^.len` are one read; the former is no runtime value or copy. A subscript inside the former is a value of its own, read at the version its own spelling selects.
- A parameter passed by value is read as the value its caller passed, the places below it included.
- `P unchanged` compares the version P selects at the exit with the version the same selection held at entry, each subscript read as written; it admits any selected type, an equality type [OP-16] or not.
- The entry and exit versions are distinct values even where their contents are equal, and `P unchanged` states that their contents along P are equal, whatever was written between them.
- A declaration whose definition the build supplies [SCOPE-3] reads its parameters with the same spelling and the same versions.
Rejection: none.

[REL-4] A read is defined where each of its subscripts selects an existing slot of the subscripted value [TYPE-12], each payload selection selects the variant its value holds, and each referent selection follows a valid reference [REF-2].
- Outside a range clause, and in a range clause's ranges, each read's definedness is owed in the state REL-3's row names for the read's place, before the relation's own instance [REL-6]. The reads of a relation are taken from left to right, each after the reads of its prefixes and then of its subscripts.
- Inside a range clause, each read of a guard or a conclusion names a live variable [OWN-17] and follows only valid references [REF-2], and owes nothing else: where one of its subscripts selects no existing slot, or a payload selection selects a variant its value does not hold, a conclusion that depends on it states nothing. The reads a conclusion depends on are the reads its clause's ranges and guards form and the reads it forms itself; an instance of the clause states each conclusion where every read it depends on is defined, so two conclusions that read payloads of different variants each hold where their own variant is held. The reads of `P unchanged` include its entry selection.
Rejection: none.

[REL-5] A relation written at a place is formed exactly when every condition below holds:
1. each form is one REL-1 and REL-2 admit, each read begins at a root the place's REL-3 row admits and that is available at its point, and each field selection is accessible [MOD-5];
2. a variant atom's operand is a value whose type has variants and V is one of them, a value equality's two sides have one type, an equality type [OP-16], and the entry former and `unchanged` read a referent with two versions [MSR-3], so an entry former written outside a relation fails this condition;
3. a route names one result of the function whose type after substitution has variants, one variant V of that type and distinct declared fields of V, each bound to a fresh name; it may leave out the result's binder exactly when one result has that type;
4. a type invariant's declaring type is not opaque and has each field private or public and readonly [MOD-6]; its invariant names are distinct, and its relation reads its binder;
5. a range clause has one or two bound variables and at least one conclusion, and no conclusion requires two variants at one key or a variant its guards exclude: a conclusion requires the variant of each payload selection in its own reads and its guards' reads and of each guard `e is V`, and excludes the variant of each guard `e is not V`, keyed by the value with variants, two keys being one exactly where they are the same once each definition is expanded and each named constant is replaced by its value;
6. a contract block holds at least one requirement or postcondition;
7. at an instance whose entry state is not contradictory [STATE-1], each written postcondition and each unrouted type invariant postcondition is selected by at least one exit of the body.
Condition 6 is judged in the contract presence stage, the distinct invariant names of condition 4 in the inventory stage, a route of condition 3 in the resolution stage before the reads of its clause, the lookup of the root name of an invariant's read of condition 1 in the resolution stage, and every other condition in the semantic stage [DIAG-4].
Rejection: [REL-5] at the smallest node whose condition fails, payload the place, the condition it fails and the form. For an unavailable binding name the binding and its join site and explain that a proof cannot place a join.

[REL-6] At each point where a place's REL-3 row owes a relation, its instance, with the row's substitution made, is an obligation derived in the state at that point [DER-1], and so is the definedness of each read REL-4 owes there.
- A requirement derived at a call adds no fact for a later requirement; a call owes every requirement of its callee, a contradictory one included, and nothing reaches the callee's transfer before all of them are derived.
- An unrouted postcondition is owed at every exit the caller continues from, error exits included. A routed postcondition is owed at each exit whose returned value may hold its variant, in the state where it holds that variant, and at no exit whose returned value holds another variant; a route whose variant is the error variant is owed at each error exit.
- A function formal's contract binds each actual bound to it [FN-4]: the binding is judged as one call of the actual on the formal's parameters, whose results are the formal's results. The state before the call is that of a function's entry with the formal's requirements as its own [STATE-2], in which the referent of each reference parameter is a root of its own, known along the paths the formal names [STATE-6]; what the call owes is derived there. The state after it is what any call of the actual gives [STATE-2, STATE-3], by the actual's own row and postconditions and, for a record of the prelude, by its row of the operation table. That state is the exit at which the formal owes its postconditions, each selected by its route and after the definedness of its reads [REL-4]. The call compares no two of its effects [EFF-5, FN-4], and nothing derived for a binding is a fact of any other body.
- An invariant's instance is derived by chapter 11, a written certificate included [PRF-1].
- A function whose definition the build supplies has no exit that owes its postconditions [SCOPE-3]. Recursion, forward calls and every concrete generic instance owe and receive relations by this same rule, and where a derived instance holds as a fact is [STATE-2]'s.
Where instances owed at one site are not derived, the rejection names the first in the order the place's REL-3 row gives, requirements before postconditions; among sites, the order of chapter 13 selects one [DIAG-4].
This rule is judged in the semantic stage [DIAG-4].
Rejection: [REL-6] at the binding entry, or at the raw function argument where no entry supplies the actual, for an instance or a read that a binding owes, and otherwise at the site the place's REL-3 row names or, for a read whose definedness is not derived, at the subscript, payload selection or referent selection whose condition REL-4 states, payload the place, the relation's clause, the instance, its first atom not derived and its disposition [DIAG-1].

## 11. Proof

This chapter owns the state and its meaning, a valuation for each arrival at a point of an execution that overlaps no members; versions, the one way a write changes the state; the entry content of a reference parameter's referent, which is known only on the paths its effect row and contracts read; facts and the conditions under which they hold; the sources of facts; joins and loop headers; the one derivation, its two structural ceilings, a required obligation over a ceiling, which rejects naming that ceiling, and the basis that judges redundancy; the facts a call gives; certificates; and the invariants a type carries. The request that deletes redundant source is chapter 13's [DIAG-3].

### The state

[STATE-1] The state at a program point maps places to symbolic values and holds facts about those values, each with the condition, over the branches taken, under which it holds; along one path facts are only added. For each concrete arrival at the point of an execution that overlaps no members [PAR-1, PAR-2] there is a valuation of the symbolic values consistent with that arrival's activation, the current iteration of each enclosing loop and the edges its activation took, under which every place holds the content the state gives, each value lies in its type's range and every fact whose condition holds is true. Two distinct symbols show neither that their values differ nor that the objects they name are distinct, and the state holds no fact about object identity.
A state is contradictory when no valuation makes its facts true, and a contradictory state has no such arrival; a rule that asks whether a state is contradictory asks the one derivation [DER-1].
An instance of a function whose entry state is contradictory is uninhabited: every obligation in its body is derived from that contradiction, and every other judgment of its body still applies.
Rejection: none.

[STATE-3] The state gives each root [EXEC-2] a version, the content the root holds at the point, and the value of a place is the read of its root's version along the place's path.
- Two values are one without a proof exactly when they are the results of one row of the operation table [OP-17] applied to operands that are one, which for the exact multiplication row may stand in either order, the reads of one version along one path, the read of a written version along a path and the value its case gives where the steps of the two paths alone settle that case, or the value of a join whose every remaining input passes that one value [STATE-4], as a read does which a write through a reference of several paths leaves one value whichever of them is its target. The steps alone settle a case where no condition on a join or on a reference's target selects it and each comparison of two steps that selects it is of identical steps, of steps that name different fields or different variants of one enum, or of offsets and endpoints that are the values of integer literals or the sums of such values that a rule forms, which are the offset of a slice's element in its base [REF-4], a window's length after a row of the operation table and the offset an element had before such a row [OP-17]. The element that `place_back` or `place_front` adds and the one that `take_back` hands over are compared by their offsets in the window. A case that anything else selects, a fact of the state, the value of a named const [CONST-2], the result of an operation the program writes, a comparison with a part of a window [WIN-2] and one with the index operand of `insert_at`, `remove_at` or `split_off` among them, is one the one derivation opens [DER-1]. The result of a call [CALL-6], unless an operation table row's Result value cell [OP-17] or a construction [OP-13] gives it, and the read of a version that the state does not know along a path are values of their own, which only the facts of their sources bound [STATE-2].
- The places a step changes are the places it writes [EXEC-3] or, for a call of an operation table row through its record, those at or below the places its substituted effect row writes [EFF-5] whose value after the call the row's Result value and Result facts cells do not give as the value the same place held before it [OP-17].
- A step that changes a place gives the place's root a new version, whose read along a path is defined by cases over where the path meets the changed place, by [OWN-7]'s comparison of the two paths, each case under the relation of their subscripts that selects it: along a path at or below the changed place, the written value read along the rest of the path when the step writes a value, as each of an exchange's two writes does [OP-11]; the value the row's Result value and Result facts cells give there after the call, where they give one, when the step is a call of an operation table row through its record [OP-17]; otherwise a value of its own when a call's substituted effect row writes it [EFF-5]; and no value when it is a consumption, a consumed place being read nowhere [OWN-17]; along a path disjoint from the changed place, the old version's read along that path; and along a path above the changed place, the value whose read along each path below it these cases give. Along a path that parts from the changed place at two payload steps naming different variants of one enum, every step before them being the same, the read is the old version's read along that path: a value holds one variant, and a write through a payload does not change which. [OWN-7] still has the two places overlap, for validity and for permission.
- A write through a reference whose value is several paths [REF-1] gives each target's root such a new version under the condition that selects that target, and its old version under the others. In the comparison for a changed place, each unknown tail [REF-1] of its path stands for any path from the known prefix to a place of the retained referent type.
- A write removes no fact: a fact about a value of an old version stays a fact about that value, and the one derivation opens a version's cases where a problem reaches a read of it [DER-1].
- A constant's root [CONST-2] holds at every point the one version its declaration gives.
- At each arrival at an atomic statement [SHARE-2], the state each of its bindings names is a root of its own, as a reference parameter's referent is at a function's entry [STATE-6], known along no path: a fact from before the statement, about an earlier statement on the same object among them, stays a fact about the values it names and none about this version, which the guard and the block's entry read.
- A root that leaves scope [REF-2] has no version in the state from then on.
- The referent of a payload binder that a selection binds through a reference [OWN-13] is the read of the scrutinee's version along the scrutinee's path followed by the arm's payload step.
Rejection: none.

[STATE-6] At a function's entry each parameter holds the value its argument gave, and the referent of each reference parameter is a root of its own whose version is known only along the paths that the function's effect row [EFF-1] and its requirements, postconditions and type invariants [REL-3] name at or below it, its read along any other path being a value of its own.
The interference judgment of a call's arguments [EFF-5] holds apart each pair of those paths of which one is written, so a write through one reference parameter gives a new version to its own referent alone.
Rejection: none.

[STATE-2] A fact enters the state only from a row of the table below, at the point or on the edge the row names and under the condition of the branches taken to reach it, and no written relation, annotation, observation outside the executed program, or record of a compiler or an optimizer is a fact until a row admits it.

| Source | Where it enters | The fact |
| --- | --- | --- |
| a value's type | wherever the value is read | the value lies in its type's range [TYPE-12]: an integer from the type's least to its greatest value, and a value whose type has one or more variants holds one of them, so that its tag is one of their numbers |
| a read of a measure [MSR-1] | the read | what the measure's Measures cell states of it in every state [TYPE-12] |
| an application of an operation table row | the step that applies it | the row's result facts at its operands [OP-17] |
| a branch's condition [GRAM-6] | each edge the branch takes | on the edge its condition's value selects as true, the relation that value states, and on the other edge that relation's negation: the result of a row of `==`, `!=`, `<`, `<=`, `>` or `>=` states its comparison or its value equality [REL-1], of a domain query row its domain atom [REL-1], and of a truth row that row's combination of the relations its operands state, and any other value states the variant atom that it holds the true variant |
| a selection's arm | the edge that enters the arm | its scrutinee's value holds the arm's variant or equals the arm's literal; for an arm that names neither, it holds no variant and equals no literal that an earlier arm names |
| an atomic statement [SHARE-2] | the invariants where the statement takes hold of the states it names, before its guard is evaluated; the guard's relation at the entry of its block | each invariant the type of a state its bindings name carries [INV-2], over the versions [STATE-3] gives those states there; and the relation its guard's value states, as a branch's condition states it on its true edge |
| a close of a shared object [EXEC-2] | where the call hands back its result | where the result holds `Some`, each invariant the type of the object's state carries [INV-2], over the state it holds |
| a function's entry | the body's entry | each requirement of the function [REL-3], the type invariants its parameters carry among them [INV-2], in the order REL-3's rows give |
| a reference's formation | the step that forms it | the length of the reference it forms is the extent its formation captures [REF-4] |
| a read of a constant | the read | the value lies between the least and the greatest integer that the constant's declaration gives at the positions the read may select [CONST-2] |
| a join | after the join | the bounds the join records [STATE-4] |
| a loop header | the header and the edges that leave it | its counted binder's facts and its invariants [STATE-5] |
| a call | its establishment point [CALL-6], if any | each postcondition the call's route selects [CALL-6] |
| a local invariant | its REL-3 point, once its relation is derived [REL-6] | its relation alone, its certificate's steps adding nothing [PRF-1] |

Rejection: none.

### Joins and loop headers

[STATE-4] At a join, any point other than a loop header [STATE-5] that two or more edges reach, each input at whose end the basis decides 1 <= 0 [DER-3] is left out, a root keeps its version where every remaining input passes that version, and every other root takes a joined version, whose read along a path is the read of the version that the input taken passes, under that input's conditions.
The join also records bounds as facts. The places it bounds are each binding whose value is an integer or a truth value and whose remaining inputs pass different values, each measure outside a payload that some input reads of a value whose inputs pass different values of that measure, the `len` of a run reference [REF-4] among them, and each part of a joined value; for such a place, x0 is its value where the inputs fork, v its joined value, and E its value at the end of one input. The candidate forms are:
- state forms: for each comparison other than a disequality that a fact of the state at the fork, other than a join's bound, states under no variant of a result [CALL-6], no "when G:" [OP-17] and no condition that depends on a join, and each form carried by a join that dominates the fork, that names x0 of a bounded place with the coefficient 1 or -1, and for each bounded place whose x0 it names, two forms with that place's v in place of that x0: in one, every other x0 of a bounded place that it names is replaced by the v of the first bounded place with that x0, and in the other it is kept; the first is in the order of the bindings' declarations, a binding before the measures below it, and these in the order of their paths, compared as the paths of parts are with a subscript before the measures, and paths that differ in their subscripts alone in the order in which the inputs' facts name them; a comparison or form that names x0 of a bounded place with any other coefficient giving none;
- transition forms: v - x0 and x0 - v, and v - E and E - v for each input whose E is an affine expression [REL-2] over values that exist at the fork and names x0;
- interval forms: v and -v;
- arm forms: each comparison other than a disequality that a fact which a remaining input holds and the state at the fork does not hold states over values that all exist at the fork, the bounds of a join nested in that input among them;
- relative forms: for each part, each comparison other than a disequality that a fact of one of the part's inputs states between the value that input passes for the part, with the coefficient 1 or -1, and values that exist at the fork and are no join's joined value, with v in place of the passed value;
- pair forms: for each part, each comparison other than a disequality that a fact of one of the part's inputs states, that names the value that input passes for the part with the coefficient 1 or -1 and at least one value that the input passes for another part of the same joined value, and whose every remaining value exists at the fork and is no join's joined value, with v in place of the part's own value and the joined value of the first other part in order that the input passes the value for in place of each other part's value, these other parts being those that have no holder and those that have the part's holder and variant.

The range of a value's type [STATE-2] gives no form. What a measure's Measures cell states of it where it is read [STATE-2] gives no state form.

A part of a joined value is an integer that a path of struct fields and one payload field reads of it and of which the remaining inputs pass different values. The enum value whose payload the path enters is the part's holder, and the variant that has the payload is the part's variant. An integer that a path of struct fields alone reads, and of which the remaining inputs pass different values, is a part too: it has no holder, and its inputs are the remaining inputs. The path to a part may also enter the content of a `Box`, and a measure in a payload, of which the remaining inputs pass different values, is a part with that payload's holder. A measure outside a payload that the join bounds takes the relative and pair forms as a part with no holder does, and stands in the pair forms of the parts of the same joined value. A part has no x0, and a joined reference has no part. The parts of a joined value are in the order of their paths, compared step by step: the fields of a struct and of the variants of an enum as declared, then the content of a `Box`, then the measures in the order of the type's Measures cell [TYPE-12]. Of the integers and measures that the type of a joined value has along such paths, in this order, the first 512 are the ones a join bounds, beside each measure below a subscript that an input's fact names.
The inputs of a part with a holder are the remaining inputs whose own value of the holder may hold the part's variant: a value built as a variant may hold that variant alone, the value of a join may hold each variant that a value one of its inputs passes may hold, a value that a fact of the input selects as a variant may hold that variant alone, and every other value may hold each variant of its type. Among the facts of such an input are, for the part, those that it states of its value of the holder where that value holds the part's variant: a routed postcondition [CALL-6], what a checked row states of its `Ok` result [OP-17], and a bound that an earlier join recorded there.

A relation states a comparison when it is that comparison, when it is a conjunction [REL-1] a member of which states it, or when it is the negation of a relation that denies it. A comparison denies its opposite, a < b and a >= b, a > b and a <= b, and a == b and a != b being opposites of each other; a disjunction denies each comparison that a member of it denies; and a negation denies each comparison that the relation it negates states. No other combination states or denies a comparison, and an equality gives the forms of both a <= b and a >= b.

A form that is a state form and also of another kind is a state form. For each form F and each input that F is bounded over, which are the part's inputs for a form of a part and the remaining inputs for every other form, the input's supremum is the least integer c for which the theory step of the one derivation [DER-1] finds F >= c + 1 contradictory with that input's facts connected to F and the ranges of the types of the connected values, with the input's values in place of the joined values, with no case tried and no definition of a joined value opened, a value being connected when it is one of F's values or a value that a connected fact other than a join's bound names, and a fact when it names a connected value; where each of these inputs has a supremum, the join records F <= c, with c the greatest of them, where c is below the greatest value that the ranges of the types of F's values give F. A bound of a form of a part with a holder holds where the joined holder holds the part's variant, and every other bound holds with no condition.
A state form F <= k, k the least that the comparisons and carried forms it comes from state, has as its margin the sum, over the bounded places it names, of the bound this join records of v - x0 where the place's coefficient is 1 and of x0 - v where it is -1, and has no margin where one of those is not recorded. A state form whose margin m is at most 0 is not bounded: the join carries F <= k, and records F <= k + m where every value F names is one of the join's joined values and k + m is below the greatest value that the ranges of the types of F's values give F. Every other state form is bounded as above, and the join also carries its F <= c where c is at most k. A carried form is no fact: a later join reads it as a state form, and in that form's supremum as a fact of each input. A join tries no case, and its joined versions are opened only by the one derivation, which probes them [DER-1].
Rejection: none.

[STATE-5] At a loop's header the state gives each root one header version for every iteration, whose read along a path is defined by [STATE-3]'s cases over each place that a step on some path from the header to a next-header input may change [STATE-3], with each subscript, a constant one included, standing for any offset, and no fact of the state separating two paths [OWN-7, WIN-2]: along a path that may be at or below such a place, a value of its own; along a path that may be above such a place and may be at or below none, the value whose read along each path below it these cases give; and along every other path, the read along that path of the version the root has on entering the loop.
- The next-header inputs are the end of the loop's body and each edge that continues this loop [GRAM-13]; a step only on paths that leave the loop and reach no next-header input changes nothing for this rule.
- A reference's value at the header is its summary [REF-1].
- A counted loop's binder holds at the header a value b of its own. The lower endpoint's value, evaluated once before the loop, is at or below b, and where the one derivation proves, in the state on entering the loop, that the lower endpoint's value is at or below the upper's, b is at or below the upper endpoint's value. The edge that enters the body adds that b is below the upper endpoint's value, the edge that leaves the header adds that b is at or above it, and the binder's value at the next iteration is b + 1.
- The state at the header is the state on entering the loop with these header versions, the binder's facts and the loop's invariants; no fact of a next-header input enters it.
- The loop's invariants are owed as one batch [REL-3]: at the base input, with the values on entering the loop and the binder at the lower endpoint's value, and at each next-header input, with the values on that input and the binder at b + 1, every member derived in that input's state and none adding a fact for another member or input. They are facts of the header's values once the base batch is derived. Their names and formation are judged first [REL-5], then the base batch, then each next-header input in source order, and an instance not derived rejects [REL-6].
- Every fact of the header is a fact of the header's values, so it holds on each edge that leaves the loop, and the loop's exits join as [STATE-4] states.
Rejection: none.

### The one derivation

[DER-1] An obligation is a relation that must be derived at one program point, and one derivation, fixed and terminating, derives every obligation. A harder proof is written as the steps of a certificate [PRF-1] and checked by the same derivation.
The problem of an obligation is every fact of the state at its point under its condition, the range of each value's type [STATE-2], and the obligation's negation. Each comparison is written over the integers as a bound e <= 0, an equality e == 0 or a disequality e != 0: a < b as a - b + 1 <= 0, a <= b as a - b <= 0, a > b as b - a + 1 <= 0, a >= b as b - a <= 0, a == b as a - b == 0 and a != b as a - b != 0. A fact's condition is, for each join it depends on, which input was taken, and the fact holds where the literals entail it. The negation of a range clause takes a fresh integer for each bound variable, each within its range, with every guard holding and some conclusion false while the reads it depends on are defined. The derivation takes four steps:

1. Instances. Every range fact, invariant carried to a part [INV-2], and family or clause "when G:" of a result fact [OP-17] is instantiated in two rounds. In each round a family selects each value that a literal compares the fact's value with; each other fact selects each tuple whose every bound variable takes a value that a read selects through one of the fact's own reads whose subscript is that bare bound variable. The first round uses the reads and literals already in the problem after step 2 opens its definitions. The second uses the reads of the first round's instances and the literals of those instances and of definitions opened from them by step 2. Each fact is instantiated once at each distinct selection across both rounds [DER-2]. An instance formed in the second round forms no further instance. A fact that states an `unchanged` atom, with or without bound variables, is instantiated besides at each path below the atom's place that a read in the problem takes there in either version, a read that selects the tuple as one of the place itself does. That instance asserts that the two versions' reads along that path are equal, and the two are reads of that instance. An instance asserts each conclusion where its ranges and its guards hold and every read that conclusion depends on is defined [REL-4], a payload read's definition adding that its value holds the payload's variant.
   A read is already in the problem when a literal, an instance or a definition already opened names it, and also when it would be named if every operand of a row's value [STATE-3] that the problem reaches were itself a value the problem reaches, opened as step 2 opens it, and so on for the values those definitions name; the subscripts of a read so named and, in a problem over two iterations, the value a loop header's version entered the loop with [PAR-2] are values so reached.
2. Definitions. For each value the problem reaches, a value that its literals, its instances or a definition already opened name, the read of a written version is opened by its cases [STATE-3]; a truth value that is the result of `band`, `bor` or `bxor` [OP-17] is opened as the combination of its operands is, one that is the result of `bnot` by the one case that the numbers of the variants it and its operand hold sum to 1, one that is the result of an equality of two truth values by the one case that its number and that of the exclusive or of the two sum to 1, or for `!=` that they are equal, and one that is the result of another row of `==`, `!=`, `<`, `<=`, `>` or `>=` or of a domain query row by two cases, that it holds the true variant and the relation it states [STATE-2] holds, or that it holds the false variant and that relation's negation holds; and a joined version or value is opened by its join's one choice, which has a case for each input, giving every joined version and value of the join the one that input passes, under that input's conditions, and a case for the join bypassed: a join is bypassed exactly where a later join, some of whose inputs did not pass through it, took one of those inputs or was itself bypassed, and a join on which a fact's condition depends took one of its inputs. An `unchanged` atom is the one equality of the two versions' whole reads [MSR-3]; only an instance of a fact that states it relates reads below them, and an `unchanged` atom that is to be derived is not opened into those reads. Definitions are opened before the first round of instances and again after each round.
   A relation enters the problem with its negations moved to its atoms and a conjunction as the negation of the disjunction of its members' negations. The tag of a type of two variants is a truth value here, the variant numbered 0 its true one. That a truth value does not hold one variant is that it holds the other; that two truth values are equal is that the numbers of their variants are, and that they differ is that the numbers sum to 1. The members of a disjunction nested in a disjunction, and of a conjunction in a conjunction, are members of the outer one. The members of a conjunction that is nested in no disjunction are literals of the problem. Every disjunction, every conjunction nested in one, and every exclusive or is a truth value of the problem, one for all its occurrences and those of its negation, and what states it reads the variant it holds. A disjunction's truth value is opened by two definitions: that it holds the true variant, or that it holds the false variant and each member's negation holds; and that it holds the false variant, or that one of the members holds, a case for each, a member that is a disequality being two cases, < and >. An exclusive or's truth value is opened by four cases, one for each pair of variants of its two sides, a side that says that two truth values differ, or that they are equal, being their exclusive or at the true or the false variant, and a side that is another comparison or a domain atom being a truth value opened by the two cases above; and the problem holds one equality more for it, that the numbers of the variants held by its two sides and by itself sum to 2 * m + 1, m being an integer of its own, since an even number of the three hold the true variant.
3. Theory. The equalities of a set of literals are solved over the integers, their integer solutions written one to one over free integer parameters, and two reads of one version along one path whose subscripts agree at every solution are one value, an equality solved with the others. The set is contradictory when the equalities have no integer solution, the two sides of a disequality agree at every solution, an excluded expression is fixed by every solution to one member of its excluded set, the expression of an exclusion's negation is fixed by every solution to a number outside the set, an exclusion and the negation of an exclusion with the same set, whose expressions agree at every solution, are both literals, a domain atom and the atom with the same components and the other polarity are both literals [REL-1], or the inequalities have no rational solution once each is written over the parameters, tightened over the integers, its coefficients divided by their greatest common divisor and its bound rounded down, and made strict where its end value is excluded. A tightened bound e <= 0 is made strict, as e + 1 <= 0, where e or -e is the expression of a disequality, or an excluded expression less a member of its excluded set, once that is written over the parameters and divided by its coefficients' greatest common divisor, one whose constant this does not divide holding at every solution and making no bound strict; this is repeated until no bound changes. A variant atom is the comparison of its value's tag, an integer, with the variant's number, and a value equality and its negation are the combinations of their parts' comparisons that [REL-1] gives. No choice of parameters or order of solving changes this, Fourier-Motzkin elimination decides the last condition in any order, and what it derives is neither tightened nor made strict again.
4. Decision. Cases are tried, one trial within another to a fixed depth, and what the trials establish is added as literals. A set of literals settles by these steps, repeated until none adds a literal or drops a case:
   - The set is refuted where the theory step finds it contradictory.
   - Each premise of an instance, which is a range or a guard of its fact or the definedness of a read that its conclusion depends on, is added as a literal where the theory step finds it entailed, the literals with each case of its negation being contradictory, and its negation is added where the theory step finds the literals with the premise contradictory. A conclusion is added once all of its premises are literals. An instance of a fact under a join's condition takes part from where the theory step finds that condition entailed, and the condition is neither added nor assumed.
   - A case of a definition, or of a join's choice while that choice is near, is dropped where the theory step finds it contradictory with the literals; the case left alone is added, and the set is refuted where none is left.

   A join's choice is probed in this way alone and is no item. It is near when a value it defines, or a value that its inputs' facts name, is named by a literal that is no join's bound and no type's range, by an instance that takes part, by an item or a subscript of two reads that are one, or by a case that probing has added, an input's condition counting as a fact of that input and a value being named only where it occurs itself, whichever values the theory step makes one with it.
   An item is one of the following, with these cases:
   - a definition that is no join's choice: its cases;
   - a conclusion of an instance that takes part: all its premises with the conclusion, or one of its premises failing, a case for each case of that premise's negation;
   - an exclusion: its nonempty integer gaps; the negation of an exclusion: the expression equal to one member of the set;
   - a disequality: < and >;
   - two reads of one version along one path whose subscripts the problem's own literals neither make agree at every solution nor hold apart at a position where they differ: equal subscripts, or subscripts unequal at one position where they differ, a position being held apart when the difference of its two subscripts is constant over the solutions, or agrees at every solution, up to sign, with the difference of the two sides of a disequality or a strict comparison among those literals.

   A set of literals is refuted at level zero when settling refutes it. At a level above zero the set settles and each case of each item is then tried: the case is dropped where the literals with it are refuted at the level below, the case left alone is added, and the set is refuted where none is left; and this is repeated until nothing is added. The decision is made at level two. Every step only adds literals, and whatever lets a step add a literal or drop a case still lets it once further literals are added, so a refuted set stays refuted at the same level with literals added and at every higher level, and the order of steps, items and cases does not change the outcome.

For an excluded set s0 < ... < sn, its gaps are E < s0, si < E < s(i+1) for each adjacent pair, and sn < E; a gap containing no integer is absent, an empty excluded set has the one unrestricted gap, and a solved constant outside the set satisfies the exclusion.
The outcome is over a ceiling when the problem exceeds one [DER-2]; otherwise proved when the problem is refuted; refuted when the problem with the obligation in place of its negation is refuted; and otherwise open, naming each join whose choice is undecided once the problem's own literals have settled. A state is contradictory to the derivation when its problem with no obligation is refuted. Nothing is searched beyond these steps, and the derivation runs to completion over exact integer and rational arithmetic.
Rejection: none.

[DER-2] A problem of the one derivation holds at most 4096 atoms, counted after step 2 adds every definition, each truth value of a combination and each integer m of an exclusive or among them, each exclusion counting its expression atom and one atom for each distinct member of its set, and step 1 forms at most 256 instances of one fact; these are the derivation's only ceilings.
- An atom is a distinct integer value that the problem's literals, definitions and instances name, a variant tag and a join's selector among them. A value equality counts each part it compares [REL-1], whichever values the parts hold, so one of more than 4096 parts puts each problem that names it over the atoms' ceiling.
- They are ceilings of the problem, not of the derivation's work, and a problem that exceeds one has the outcome over a ceiling, which names the atoms' ceiling where both are exceeded.
- A join's bound [STATE-4] is computed over its forms alone and is subject to neither ceiling.
- An outcome over a ceiling is not proved: a required obligation over a ceiling rejects under its own rule with the disposition over a ceiling [DIAG-1], a separation certificate over a ceiling fails [PAR-3], and a permission over a ceiling is not granted [PAR-1].
Rejection: none.

[DER-3] The basis of a relation at a point decides it when the theory step of the one derivation [DER-1] finds each way that the relation's negation holds contradictory with the facts of the state at the point and the ranges of the types of the values they name, the ways being the members of a disjunction, < and > for a disequality, and any other relation's one, with no instance formed, no definition opened, no join probed and no case tried.
In the facts and in the ways alike, the theory step reads each combination that is a truth value of the problem [DER-1] as the variant its truth value holds, and nothing of its members.
The basis also decides a relation that a fact of the state at the point states under no condition, a conjunction each of whose members it decides, and a disjunction one of whose members it decides, a negated combination being read as the combination of its members' negations.
A branch condition is decided by its basis [OP-5] and a certificate is redundant by its basis [PRF-1], so a derivation made stronger decides no further condition and makes no further certificate redundant.
Rejection: none.

### Calls

[CALL-6] A call establishes postconditions for its caller on its normal continuation for an ordinary call, only on normal completion of that instance's join [WAIT-3] for a starting call in a binding statement, and never for a starting call standing as a whole statement.
At that point each postcondition of the callee that the call's route selects [REL-6] holds as a fact, with the arguments' values captured before transfer at the call in place of the parameters read at entry, the results' values in place of the result binders, and the new version of each referent the call writes in place of a read at the exit [MSR-3], a routed postcondition holding where its result holds its variant.
- The call's writes are the entries its callee's row writes with the actual paths substituted [EFF-5], each giving its root a new version [STATE-3] before the postconditions are added; an effect path grants no write that the ownership rules do not admit [SET-1].
- The postconditions of one component of the call graph, the type invariants REL-3 gives as postconditions among them, are induction hypotheses at each call to a member of that component: they hold at the same establishment point, if any, as at any call, by induction on the order in which the component's calls return, and they hold for the program only when every instance of every member derives them at each exit its route selects [REL-6]. This is partial correctness: a call that never returns hands back nothing. The graph counts a call of another module's generic instance as reaching every function-kind actual that instance was given [MOD-8], and no order of declarations or judgments changes the outcome.
- A contract whose postconditions of one route, with its requirements, are contradictory [DER-1] while its requirements alone are not rejects at its function's declaration, a route being a result's variant and every unrouted postcondition belonging to each route; a contract whose requirements are contradictory makes its instance uninhabited [STATE-1].
This rule is judged in the semantic stage [DIAG-4].
Rejection: [CALL-6] at the function's declaration, payload the route and its postconditions, with a repair [DIAG-5].

### Certificates

[PRF-1] A certificate is a list of steps written after a local invariant or in a separation certificate [PAR-3], each step is judged in the entering state without the relations of the other steps, and each step's relation is then added to the problem of the certificate's target [DER-1].
- The entering state is the state before the local invariant at its REL-3 point, and for a separation certificate the loop's state after its endpoints are evaluated [PAR-2].
- A step written as a comparison in parentheses is derived by the one derivation, and its relation is that comparison.
- A step written as a name applied to values states the instance [PRF-2] gives, and its relation is that instance. Where the entering state holds the named range fact without a condition, the step is not derived, since its instance holds with the fact; otherwise it is derived as a comparison is. The reads its written values depend on are derived to be defined in both cases [REL-4].
- A step written as a multiplicity, a name, and then a comparison in parentheses is derived as a comparison is; its comparison is one of `<`, `<=`, `==`, `>=` and `>` between two integers, and its multiplicity names a live binding or a named const [CONST-2] whose type is an unsigned integer type, and whose value is n. Its relation is n * e <= 0, or n * e == 0, for the comparison written as e <= 0 or e == 0 [DER-1], in which each product of n with a value w of e is the value of the exact multiplication row [OP-17] at n and w and is folded to the result of an application of that row on every path to the step whose operands are one with n and w, in either order [STATE-3], and whose domain is derived, or, in a separation certificate and for a product with one of its two names, to the result, at that name's iteration, of an application in the loop's body whose operands are one with the multiplicity and the binder and whose domain is derived where the body begins; a product that folds to no such result fails.
- A step whose comparison, or whose named instance, is inactive at the current substitution [REL-3] states nothing and is no failure.
- No two steps state one comparison or instance once each is written as [DER-1] writes it, whatever their multiplicities, which is judged of the written body [FN-2], and a certificate holds at most 4096 steps. Two equalities, or two disequalities, are one where their expressions are equal or each is the negation of the other, and, of two values that are not integers, where they compare the same two values in either order.
- Only the target, once derived, enters the state [STATE-2]; no step's relation does.
- A certificate that has steps is redundant when its basis [DER-3] decides its target with the facts the target's problem holds before any step's relation is added, which are those of the entering state and, for a separation certificate, also those [PAR-1] gives for each pair of accesses; this is judged of the written body [FN-2]. It rejects with the disposition redundant [DIAG-1] and a repair that deletes its steps [DIAG-3].
- The rejection names the first failure in this order: each step's formation, as a local invariant's relation forms [REL-5], and its multiplicity, in source order; the certificate's redundancy; its count of steps and a repeated step; then each step's derivation and its products' fold, in source order. A target not derived with the steps is the rejection of the place that owes it [REL-6, PAR-3].
The lookup of a multiplicity's name is judged in the resolution stage, and every other condition of this rule in the semantic stage [DIAG-4].
Rejection: [PRF-1] at the smallest node of the first failure, payload the step, the condition it fails and, for a derivation, its goal, disposition and residual [DIAG-1], with a repair [DIAG-5].

[PRF-2] A named step [PRF-1] states the instance of one range fact or type invariant at the written values, its name being found by exactly one of two lookups.
- The lexical lookup finds the name among the range requirements of the function and the range invariants of each loop whose body encloses the step; the instance takes the written values in order, one for each bound variable.
- The type lookup finds the name among the invariants that the type of the first written value declares, after substitution [FN-2]; the instance is that invariant over the first value, with the further written values in order, one for each bound variable. An invariant a type carries to a part [INV-2] is named with that part as the first value.
- The instance asserts each conclusion where its ranges and its guards hold at the written values and every read the conclusion depends on is defined [REL-1, REL-4], and nothing where it is inactive [PRF-1].
- The instance of a range fact that the entering state holds reads what that fact reads, each at the version at which the state holds the fact, whatever was written since [STATE-3]. The state holds a type's range invariant for the first written value where it holds that invariant, declared or carried [INV-2], of a value that is one with it without a proof [STATE-3].
The lexical lookup is judged in the resolution stage and the type lookup in the semantic stage, and a name that both lookups find or neither finds, and a count of values other than the instance takes, are judged in the semantic stage [DIAG-4].
Rejection: [PRF-2] at the step, payload the name, the lookups that found it and the number of values its instance takes.

### Invariants

[INV-2] The invariants a type carries are a finite set: each invariant the type declares [REL-3], and each invariant declared by the type of one of its owned parts [OWN-15], lifted to the path of steps that reaches that part.
In this rule the run a range reference of either kind [REF-4] names counts as a type whose owned part at each index is its element, selected by one index step.
- Lifted to a path, an invariant reads its part through that path from the carrying value, holds where the value holds the variant of each payload selection on the path, and has one bound variable more for each subscript on the path, over the values of that subscript's type, holding where its reads are defined [REL-4].
- A path has field steps, payload steps and those index steps whose subscript takes an integer offset [TYPE-12]. It stops before a part whose type is a nominal type already on the path, and an invariant is lifted to a path only where its own bound variables and the path's subscripts number at most two; a part beyond carries nothing, so no invariant of it is owed there or holds there.
- A type with type parameters carries at each of its instances the invariants formed at that instance [REL-3].
- The carried set is ordered by path, a shorter path first and paths of one length in the declaration order of their steps, and within one path in its declaring type's order.
- REL-3's type invariant row owes and gives each carried invariant as it owes and gives one that the type declares.
- A type is within the carrying limit where it carries each declared invariant on at most 16 nonempty paths for each distinct step on a way to that invariant. A step on a way to it is a step, of the carrying type or of a type that a sequence of a path's steps reaches from it, whose selected part is of the declaring type or reaches it by such a sequence; two steps of one type are distinct, and a type reached in several places gives its steps once.
- The type at each position of REL-3's type invariant row, and the type of the state at a close of a shared object [EXEC-2], is within the carrying limit. Of a type over it the refused item is the first in the carried set's order that has a nonempty path and whose invariant is carried on more paths than the limit allows.
- The failed condition's site is the `type` of the parameter or of the result where the build checks the function's body, the call where the build supplies the function's definition [SCOPE-3], the construct that forms the value, or the `place` of the atomic statement's target [SHARE-2].
This rule is judged in the semantic stage [DIAG-4].
Rejection: [INV-2] at the failed condition's site, payload the type at the position, the refused item's declaring type, invariant and path, the number of distinct steps on a way to it and the number of paths the limit allows, with a repair [DIAG-5].

## 12. Concurrency and overlap permission

This chapter owns where a started strand begins and is joined; the types a shared object's state and a frozen object's value may have, and the read-only share; atomic statements, each of which names at most one shared object whose state may change more than once; the order of host effects; and which members of a strand may be executed overlapped, judged by accesses and by values, where an author's `apart` over a ceiling is a certificate that fails and rejects, and a permission the implementation tries over a ceiling is only not granted.

### Overlap permission

The machine executes each strand's steps one at a time in the order they define [WAIT-2]. An overlap permission is a licence an implementation may take within one strand, never an obligation: it may execute two members of that strand overlapped, each then a strand of its own [WAIT-2], a member being one statement of a block or one iteration of a counted loop. Taking a permission changes no observable of the execution.

[PAR-1] Two members of one strand may be executed overlapped when each pair of their accesses of which at least one writes is either disjoint or a pair of accumulating accesses of one cell.
A member's accesses are the accesses its construct-table rows give in their parallel-footprint column [GRAM-13], its own operand evaluations included, the accesses each of its calls makes through the callee's declared effect row with the actual paths substituted [EFF-5], and a read of each key-set place on which a reference the member forms or names depends [PRE-1]; a consumption is a write [EXEC-3]. A reference variable is a root of its own in this rule: an assignment that rebinds it [REF-1] writes it, and every use of its name, alone or before a referent step, reads it. An access whose place is not resolved overlaps every place.
The accesses of a join [WAIT-2] within a member count as accesses of that member under the conditions of the accumulating writes that contribute to the join.
Two accesses are disjoint when the one derivation [DER-1] proves that their places do not overlap [OWN-7] whenever both are made: its problem holds the facts of the state before the first member and, for each of the two members, the facts that member itself establishes up to the access, under the conditions of the branches it takes to reach it, and no fact a member before it establishes. Read and read never conflict. A fact that rests on an obligation of the member is one the member itself establishes only where that obligation is derived the same way: what a call in it ensures [CALL-6], where each of the call's requirements is; the relation of a local invariant in it [REL-3], where that relation is; and the invariants of the loops inside it [STATE-5], the largest set of them each of which is, at its base input and at each next-header input, with no other of those invariants as a fact.
Each obligation [DER-1] of a member is derived with no fact a member before it establishes: its problem holds the facts of the state before the first member and those the member itself establishes up to the obligation's point, so a member one of whose obligations is not so derived has no permission. A local invariant in a member, its certificate included, is no obligation of this rule, for it is erased before lowering and guards no step of the member.
Where a member executed overlapped lies inside another member executed overlapped, their permissions are taken together only where each obligation and each disjointness they rest on is derived with no fact established by a member before any of the overlapped members that the obligation or the access lies in.
Two accesses are a pair of accumulating accesses of one cell when each accumulates that cell [PAR-4].
A member has no permission when it contains a waiting step [WAIT-1]; when the declared boundary of a call in it reaches a type whose shared-access cell is one-word cell [TYPE-12], through its parameter and result types, its function-kind parameters and their boundaries, and the boundaries of interface members, judged at the call's concrete substitution, each type and boundary visited once and no implementation body read; when it writes or consumes a place outside the storage it creates and the place's type, or the type of an element or entry it selects, has an owned part [OWN-15] whose shared-access cell is shared handle [TYPE-12]; or when a construct-table row in it has, in its control column, an edge that leaves the member other than by its normal continuation [GRAM-13].
For the condition on shared handles, a binding the member defines is storage it creates, though its write stays an access in every pair; a consumption out of a field consumes the whole owner [WIN-3]; and rebinding a reference variable writes no place of its referent's type [REF-1].
Two adjacent statements of one block are members this rule judges; a run of adjacent statements may be executed overlapped when every ordered pair of its members may, with each pair's accesses and each member's obligations judged in the state before the run's first member.
An obligation of this rule over a ceiling of the one derivation [DER-2] is not proved, so its permission is not granted and no verdict changes.
Under a permission every place holds, at the end of the overlapped members, the value it holds when they execute in order, and their host effects follow [HOST-1].
Whether, where and how far an implementation overlaps members is not observable, and an implementation that overlaps nothing conforms. The resources an implementation spends on overlapping are outside the source execution [SCOPE-3].
Rejection: none.

[PAR-2] The iterations of a counted loop may be executed overlapped when, for any two distinct values i and j of its binder within its range, the iteration at i and the iteration at j are members that [PAR-1] permits to overlap.
Both iterations are judged in the loop's state after its endpoints are evaluated, the binder holding i in the one and j in the other; storage that an iteration creates, and each reference variable that it declares, is its own.
An iteration's obligations, and the disjointness of its accesses, are derived [PAR-1] in that state, with the binder within its range and no fact another iteration establishes, so the loop's header invariants [REL-6], which hold at an iteration because the iterations before it completed, derive none of them.
Every endpoint is still evaluated once, before any iteration, and the binder still takes each value of the range once; a permission changes only the order in which iterations execute and how each accumulated cell's contributions are combined [PAR-4].
A counted loop inside an iteration is judged by this rule on its own; no rule joins two ranges into one iteration space.
When one iteration does not reach its continuation, the overlapped execution has the state-place observables the in-order execution has before that point and none after it, and the host effects of the other iterations follow [HOST-1].
Rejection: none.

[PAR-3] A counted loop that carries a separation certificate owes, as a required obligation that holds or rejects, that for any two values of its binder within its range, the first name standing for the lower and the second for the higher, each pair of accesses, one of each iteration, of which at least one writes is disjoint or a pair of accumulating accesses of one cell [PAR-1].
In that obligation, every access of a call is the callee's declared effect row with the actual paths substituted [EFF-5], and a pair of accesses counts as accumulating under [PAR-1] only when the reads and writes of its accumulation lie in the loop body itself, so no other function's body bears on the verdict.
The certificate's proof steps are written steps of that obligation, checked by the one derivation [DER-1] as every certificate's steps are [PRF-1].
The certificate holds when the obligation is proved with its steps; one that does not hold, one over a ceiling [DER-2] included, rejects.
A certificate that has steps is redundant when its basis decides the same obligation [PRF-1]; a certificate without steps is the request that the one derivation prove the obligation, and is never redundant.
A holding certificate establishes only the disjointness [PAR-2] asks for; a permission refused for another of [PAR-1]'s conditions is not granted, as for every loop. Like every proof form it is erased before lowering.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [PAR-3] at the certificate, payload the first pair of accesses left overlapping and its disposition [DIAG-1].

[PAR-4] A write of a cell accumulates by values when the value it writes is fixed by the cell's previous value through one row of the operation table that has an accumulation identity at the cell's type, or is one value that every write of that cell writes.
A cell is a place that members accumulate, by an operation accumulation or by a mark. An operation accumulation uses a row that takes the cell's type as both operands and result and whose accumulation-identity cell gives an identity at that type [OP-17].
An operation accumulation writes the result of that row, applied, in either operand order, to the value read from the cell with no write of that cell between that read and this write, and to a value whose definition reads no cell the members accumulate; which values are equal is decided by value equality [EXEC-1], with no proof.
A mark writes one value, which reads no storage, at every write of that cell in every member.
Each cell has one row, or one marked value, across the members; a cell written by an operation accumulation and by a mark accumulates by neither.
Every other access of a member to an accumulated cell is a read whose value is the old value that one of that member's accumulating writes of the cell takes, and reaches only such writes, as that value.
The accumulating writes of a cell and these reads are the accesses that accumulate it.
At each type at which a row has an accumulation identity, the row is total, has no domain obligation, and is associative and commutative with that identity on both sides; so the in-order value of each cell is the row applied over any tree whose leaves are the cell's value before the members and each member's contributions, each once, with any number of identity leaves; and the in-order value of a marked cell is its mark when any member wrote it and its previous value otherwise. So the members' private copies of each accumulated cell, combined at the join [WAIT-2], give every such cell its in-order value.
Through a call, a write of a cell through a reference argument accumulates by values when the callee's body, read with that parameter's referent in place of the cell's root, writes that referent only by such accumulations with the same row, or the same mark, and reads it only by such reads or, where neither the type of the value they write nor any part of it has a measure [TYPE-12], in a measure of the referent or of a part of it, which no such write reaches; the chain of such calls is acyclic. The call's read and write of that referent then accumulate the cell. This judgment reads the callee's body and serves only the permission [PAR-2] gives.
Rejection: none.

### Host effects, strands and shared objects

[HOST-1] Host effects are ordered through shared state and in no other way.
Of two host operations that execute in one strand, the earlier takes effect on the host before the later exactly when their accesses [PAR-1] overlap with at least one write [OWN-7]; an order between two host operations exists only through state both reach.
Operations with disjoint accesses have no host order: an overlapped member [PAR-1] and another strand [WAIT-2] may produce host effects interleaved in any way with an independent member, including while an earlier independent member has not completed or never completes.
A program that needs two host operations ordered passes both through one owner whose state both reach [EFF-5].
Rejection: none.

[WAIT-3] A starting call starts a strand that executes the call, and its starter joins that strand at a fixed point.
A starting call is a call whose construct-table row starts a strand in its control column [GRAM-13]. It stands as a whole statement or as the whole right-hand side of a binding statement; it is a waiting call [WAIT-1]; every parameter of its callee is a value parameter; and, as a whole statement, its callee's result type has the drop property [TYPE-12].
Executing it evaluates its arguments in the starting strand, moving or copying each into the call, starts a strand that executes the call, and continues the starting strand with the next statement.
The started strand's accesses are the storage its arguments moved or copied into it and, for a binding statement, the binding, so no member of the starting strand overlaps it, and its host effects follow [HOST-1].
Determine join sites from executable code alone, ignoring all proof annotations recursively, including local invariants, certificates and loop annotations.
The starting strand joins the started one, a wait [WAIT-2] that completes when the started strand has completed: for a whole statement, when the activation that executed the call leaves by any edge, the started strand having released the call's result; for a binding statement, at the beginning of the first later executable statement of the binding statement's block whose executable subtree names that binding or contains an edge leaving that block, and otherwise at that block's end, before the releases of that block's scope exit [STOR-3], the binding holding the call's result only once the join completes normally.
An execution that ends [EXEC-8] before the started strand completes leaves the join uncompleted, and that end is no abort [EFF-4].
This rule is judged in the semantic stage [DIAG-4].
Rejection: [WAIT-3] at the call, payload the failed condition and its repair.

[SHARE-1] The state of a shared object and the value of a frozen object [EXEC-2] are each a value of any type that has the properties this rule states.
A read-only share gives a further handle to the shared object its argument names, through which the state is only read [SHARE-2]; no step turns a read-only handle into a handle that writes.
A handle to a state of a linear type is linear [PROV-6], so each of its handles ends in a close [EXEC-2]. A linear state type has no owned part [OWN-15] that is a handle to a state of that type, the owned parts of the state a handle names counting here as owned parts of the handle, since such a handle would keep the object's last close from being reached; it is judged at a generic function's symbolic instance under the classes its type parameters have there, and again at each concrete instance.
Where a value of each type may stand is its placement cell [TYPE-12]. The state is storage of no binding and belongs to no strand [WAIT-2]; paths into it start at it [REF-1], and the binding of an atomic statement [SHARE-2] is the only form that forms one.
No owned part of a frozen value's type [OWN-15], the type itself among them, has a shared-access cell that is filled [TYPE-12], so nothing it holds changes. A path through its handle's read-only projection is read-only [TYPE-2] and is never moved or consumed [OWN-1]; reading it needs no atomic statement and is admitted wherever a read of the handle is, an atomic statement's guard and block included.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [SHARE-1] at the type argument or place, payload the failed condition and its repair.

[SHARE-2] An atomic statement names one or more handles and gives its guard and block one binding for each, a reference to the whole state of the object that handle names.
At most one of the handles names an object whose state has a type whose settles-once cell does not hold `yes` [TYPE-12], judged at each instance [FN-2]. Two of the others may name one object, and no relation between the handles' places is an obligation.
Each binding's path is its state [REF-1], so every place the guard and the block reach in that state, the entries of a keyed collection in it among them, is a path from that one root, told apart from the others by [OWN-7].
At each instance [FN-2], a binding gives read-only authority if its handle is read-only or if the state type's settles-once cell holds `yes` and the statement is outside the module declaring that type. Every path formed through such a binding is read-only, its root and every selected descendant included; reads, and calls whose substituted rows only read those paths, are admitted, while writing, whole-value replacement, exchange and consumption through them are refused. This authority follows reference aliases, projections and call substitution [EFF-5].
The statement reads its handles in written order when it begins, before it holds a state, so no handle forms a path through a binding. Each object stays live until the statement completes, whatever the block does with the handle's place [EXEC-2]. Each binding is in scope in the guard and the block, and its root leaves scope when the block ends by any edge [REF-2].
The guard and block of an atomic statement contain no waiting call [WAIT-1] and no atomic statement.
The guard has the condition judgment of a branch and writes and consumes no path, and its evaluation is repeatable: every call in it has a repeatable boundary, judged as [REP-1] judges the calls of a repeatable function's body. What the types a call reaches hold takes no part in this judgment. The block may read and claim one-word cells, each read and claim taking effect on its own [SHARE-3].
The guard and the block together name each binding.
The statement's accesses are its handles, each read, and the accesses of its guard and block from which every path that starts at a state it names is removed.
This rule is judged in the semantic stage [DIAG-4].
Rejection: [SHARE-2] at the statement, handle, guard or place, payload the failed condition and its repair.

[SHARE-3] An atomic statement takes effect at one point after it begins and before it completes.
Its guard and block execute with exclusive access to the states of the objects it names, and every read and write they make of those states takes effect at that point. When the statement has a guard, the guard is true at that point, with those states.
The shared effects are atomic statements, closes [EXEC-2], and the reads and claims of one-word cells [EXEC-2]. They take effect in one total order across strands [WAIT-2], respecting the order of members that are not overlapped in each strand and the order of effects whose calls have returned before another begins.
Each read or claim of a one-word cell takes effect at its own point, separate from the point of an atomic statement that contains it; the value read is the cell's value immediately after that point. Two reads of one cell in one statement may therefore observe different values. A one-word cell publishes no contents of any state.
A statement whose guard is false at every point after it begins does not complete, as a waiting host operation whose outcome never arrives does not complete [WAIT-2]; a statement that has begun and has not taken effect waits while its guard is false, and [WAIT-2] states when it takes effect.
A guard writes nothing and its evaluation is repeatable [SHARE-2, REP-1], and its strand executes nothing else while it waits, so its value changes only when an atomic statement changes the state of an object it names. How many times an implementation evaluates a guard is not observable.
An implementation may hold less than the states a statement names, or hold them together with other statements, wherever the program's outcomes are those it has when every statement's guard and block execute with exclusive access to those whole states; a part of a state that a fact of the statement's checking names counts as accessed by the statement, whether or not its code reads it.
Rejection: none.

## 13. Rejections, diagnostics and checked compilation

This chapter owns the common model of a rejection, the order across rules, the command that deletes redundant source mechanically, the input envelope and what the build supplies and selects, the authority of lowering, which comes from the analysis phase of the program's one IR together with its proof record, and the target-stage obligations of storage layout, discharged once a target is selected [STOR-6].

[DIAG-1] A source-language rejection is one numbered rule, one location and one payload, and the bound unit [PROG-2] and the options of the invocation alone select it.
A location is one value of this closed sum:

1. `SourceBytes`, holding a `SourceCoordinate`, locates a defect that has no offending canonical-tree node or that belongs only to a source boundary;
2. `SourceNode`, holding a `NodePath` and a `SourceCoordinate`, locates a defect at one source-backed canonical-tree node;
3. `BundleRoot`, holding a `NodePath` and a `BundleRootExtent`, locates a whole-unit defect that has no offending source declaration; its `NodePath` is the empty root path, and it carries no source-local byte interval.

A `SourceCoordinate` is the ordinal of one source of the bound unit and a half-open byte interval contained in that source.
The end of a source or of a diagnostic segment [GRAM-2] is the zero-width interval at its source-local ending offset.
A `NodePath` is the sequence of zero-based child ordinals from the root of the finalized compilation unit, and the root's path is empty.
Every source-backed node has one checked source-local extent, and the `SourceCoordinate` of a `SourceNode` lies within the extent of its node: the path names the offending or owning node, and the coordinate names its offending subinterval or boundary.
A `BundleRootExtent` is the ordered sequence of byte extents of the unit [PROG-2], not one span across sources.
A location never fabricates a node or a node path, and a rejection at a nested place also renders the offending segment of its path.
A rule's Rejection line names its location by one of these designators:

| Designator | Location |
| --- | --- |
| the bytes | `SourceBytes` at the interval that the rule's condition selects |
| the construct | `SourceNode` at the node of the judged construct, with the complete extent of that node |
| a named part | `SourceNode` at a child of the judged construct that the grammar or the construct table names, with the complete extent of that child |
| the declaration | `SourceNode` at the node that owns the declaring role [TYPE-6], with the token interval of that role |
| the use | `SourceNode` at the node that owns the using role [TYPE-6], with the token interval of that role |
| a premise node | `SourceNode` at one node that supplied an immediate premise of the failed judgment, with its complete extent; which such node is implementation-defined |
| the failed condition's site | the location that the rule's body gives for its listed condition that failed |
| the bundle root | `BundleRoot` |

A rule may define a further designator in its body, as a value of the closed sum.
The bytes designate only rejections of the stages up to and including canonical rendering [DIAG-4].
A payload is a sequence of fields, and these fields have one meaning in every rule:

| Field | Holds |
| --- | --- |
| instance | the concrete instance of the function or callee whose judgment failed |
| goal | the instantiated relation that was to be derived [REL-1] |
| disposition | exactly one of: unproved, when neither the goal nor its negation is derived; refuted, when its negation is derived; over a ceiling, naming the ceiling of the derivation that the problem exceeds [DER-2]; redundant, when the rejected form adds no fact the program does not already establish, deleting it leaves what the program does unchanged, and the rule's repair deletes it and adds no source; decided, when the truth of a branch condition is derived and no deletion alone leaves an admitted form that does what the program did [OP-5] |
| residual | what remains of the goal after the derivation, and for an open outcome the joins whose choice it left undecided [DER-1], and each integer or measure the goal names that a join left without a bound because it comes after the first 512 of its joined value [STATE-4] |
| origins | the ordered sources of the rejection that the rule names, each a node with its coordinate and role ordinals [TYPE-6] or a prelude declaration with its ordinal [PRE-1] |
| spelling | a datum as the writer writes it, or, for a datum with no source spelling, a description of it in words |
| expected terminals | the ordered set of terminals expected at a failure of the derivation stages [GRAM-1] |
| deciding facts | the facts that decide a refuted, redundant or decided judgment |
| condition | the ordinal of the rule's listed condition that failed |

A rule may define a further field in its body, built from spellings, origins, ordinals and classes of its own.
A rule whose rejection has several conditions lists them in its body in a fixed order, each with its site and its fields; its one Rejection line names the failed condition's site and the field condition, and its list fixes which condition is reported when several fail at one site.
One compiler executable judging the same bound unit with the same options and sufficient resources reports the same rejections, and no time, work budget, resource availability, allocation identity, unordered iteration or scheduling selects a rejection or a verdict.
Byte identity of rejections across implementations is required only where this specification fixes both their selection and their encoding.
An input-envelope failure, resource failure, target-layout failure [STOR-6], compiler-invariant failure, unsupported compiler capability, unavailable semantic judgment, inconsistent internal derivation, backend failure or external-tool failure is a non-language failure: it cites no rule, carries no expected terminals, establishes no source violation, and is never replaced by a guessed source rejection.
Rejection: none.

[DIAG-4] Source is judged in a fixed sequence of named stages, each complete over the unit before the next begins, and a stage runs only when every earlier stage has succeeded.
The stages, in order, are:

1. graph formation, for a program of several modules;
2. segment judgment, over each diagnostic segment [GRAM-2] by itself, in three steps: lexical formation, terminal membership and segment derivation;
3. complete derivation of each source;
4. canonical rendering [FORM-2] of the ordered sources;
5. contract presence;
6. declaration placement;
7. module forms;
8. inventory;
9. resolution;
10. signature closure;
11. interface correspondence;
12. semantic;
13. target, which begins after the checked program is published [DIAG-2] and whose failures are non-language failures [DIAG-1].

Each rule that rejects states in its text the stage that judges it and, in segment judgment, the step, and a rule with conditions in several stages or steps states the stage or step of each.
Within one segment each step scans the whole segment in byte order and runs only when the earlier steps have succeeded on that segment, and the segment's rejection is the first in byte order of the first step that rejects it.
Graph formation reads the graph records one at a time, judges each record alone by the judgments of stages 2 to 4, and makes its own judgments of that record only when those have succeeded on it.
The segments of one graph record are judged together, and so are the segments of every source in stage 2: each segment whose judgment rejects contributes its one rejection, and once every segment judged together is judged, their rejections are reported together, ordered by source ordinal and then byte offset; a non-language failure while judging a segment is the only failure reported, in place of every segment rejection.
Every other judgment reports one rejection, and a rejection of an earlier stage outranks every rejection of a later one, whatever their source positions.
Within graph formation the reported failure is the first in the order in which it reads and judges the records, which the rule that forms the graph states; when that failure is a graph record's segment judgment, its segment rejections are reported together as above.
Within stages 3 to 7, 10 and 11 the reported rejection is the first in source order, by source ordinal and then byte offset, of the site that its Rejection line names.
Within stages 8 and 9 it is the rejection at the least event key, where an event key is a source ordinal, a byte start, a byte end, a `NodePath`, a role ordinal and a subtoken ordinal: the numbers compare ascending, a `NodePath` compares lexicographically by child ordinal with a proper prefix first, and the two ordinals are compared only when the paths are equal.
Traversal order, allocation identity, map order, logical path and inferred type never take part in this selection, and a stage publishes no partial result, so there is no poison declaration and no partial resolution.
A rejection cites a rule whose rejection premise has been established, and a premise of a child or of a referenced declaration that has not obtained its judgment is never replaced by a guessed rejection of its parent.
Rejections established at once whose immediate offending premise is the same use of the same canonical node are one rejection, which cites the established rule that this specification defines first and is located as that rule states; a rule whose text says it forms no rejection in that situation is not established there.
Within the semantic stage, rejections at distinct nodes are reported in the order that a rule states, and where no rule orders them their order is implementation-defined: one compiler executable judging the same bound unit with the same options and sufficient resources follows one stable traversal and reports the same first rejection, and no allocation identity, unordered iteration, worker scheduling or backend traversal selects it.
Different conforming implementations may report different first rejections at distinct nodes that no rule orders; neither this freedom nor the precedence at one node changes which programs are accepted or the checked program.
Success is atomic: private scratch judgments may be made in any deterministic order, and no checked program, lowering input, optimization fact, partially accepted declaration or other semantic authority is published unless every judgment of stages 1 to 12 succeeds.
The target stage adds no source rejection, rule citation or semantic authority, and its failures, like backend, linker, runtime-environment and external-tool failures, are outside this order.
Rejection: none.

[DIAG-5] A rejection carries a repair where its rule states that it does, and any other rejection may carry one.
A repair names one or more alternative source changes, each saying what to add, remove or replace and where, selected by the rejected construct, its position and, for a goal, its disposition [DIAG-1].
Carried out as it directs, each alternative lets the rejected judgment succeed at that construct in a state that is not contradictory [STATE-1]; an alternative that does so only when the program meets a condition the checker has neither established nor refuted states that condition.
No alternative writes text that a rule rejects where it is written, or at any use of it, independently of the rest of the program.
A refuted goal's repair therefore changes what reaches the construct, such as its operands, arguments or returned value or the statements and requirements that fix them, or changes the operation or clause that poses the goal, because establishing a refuted goal where the facts that refute it remain makes that point contradictory.
The words of a repair are not specified.
Rejection: none.

[DIAG-3] The toolchain has one request that deletes redundant source: over the sources or the module graph that a check takes, it deletes the form of each rejection whose disposition is redundant [DIAG-1], a test with its dead branch, a certificate's steps or an effect-row entry, and it runs only when it is requested, never as part of checking or compiling.
When judging the input establishes a rejection whose disposition is neither redundant nor decided before any deletion, the request writes nothing and reports that rejection.
Otherwise the request judges the whole unit, collects every rejection whose disposition is redundant, and carries out the repair of at least one of them, and of a further one only where the repairs already carried out in the round leave it redundant. It lists each statement such a deletion leaves unreachable [FN-11], which a person deletes, and deletes none.
It then judges the result again and repeats until no rejection whose disposition is redundant remains; each round deletes source and adds none, so the request ends. It then lists each rejection whose disposition is decided [OP-5], whose repair a person carries out.
It writes each changed source in place as its canonical rendering [FORM-2].
When a later round establishes a rejection whose disposition is neither redundant nor decided, the request writes the rounds already done and reports that rejection.
Rejection: none.

[BUILD-1] The build binds the source records and graph records a check reads into one unit by their logical paths, selects the entry, supplies the definitions and the invocation that the source does not state, and carries out the formatting request. [MOD-9] and [PROG-3] judge the selected entry; the binding, the supply and the formatting change no verdict.
A source bundle's record [PROG-2] holds one logical path and one exact source-byte sequence. A logical path is an ASCII relative path made from one or more nonempty components separated by exactly one `/` byte, with no leading, trailing or repeated `/`; each component holds only ASCII letters, ASCII digits, `.`, `_` or `-`, and no component is `.` or `..`. Path spelling is preserved exactly and compared case-sensitively. Record order is exactly the order in the bound invocation; no path sort, host enumeration order or other reordering is applied. Within the bound unit a source record is identified by its zero-based ordinal, its exact logical path and its exact source bytes.
These are input-envelope failures, not source-language rejections: an empty record sequence, an invalid logical path, or two records with the same logical path; an absent registered directory, a missing `module.wfm`, a symbolic link at the package root or on the path of a module directory or record, a record name that is not a logical path component, and two entries of one directory that differ only in letter case [MOD-2]; and a package location that reaches no directory, a package root without its graph record, and a symbolic link at a package root [MOD-11].
Build and link supply the definitions of ordinary declarations, those of a host module's functions included [MOD-8, PRE-2], and select the invocation [PROG-3]; what their implementation language and linkage do not change is [SCOPE-1, SCOPE-3]'s. A build may select an ordinary nongeneric function of a registered module as an unnamed entry under [MOD-9, PROG-3]. The build interprets returned values and performs any invocation teardown outside the source call; neither adds a source effect or changes acceptance.
A formatting request replaces each source whose bytes differ from its canonical rendering [FORM-2] with that rendering; it is a writer's tool outside acceptance and changes no verdict.
Rejection: none.

[DIAG-2] Successful checking produces one checked program bound to the exact canonical unit: the analysis phase of the program's one IR together with its proof record, which is the only input that may grant lowering authority.
The checked program represents every source operation and every operation the compiler derives for execution, each with the places it reads, writes or consumes and, for a reference, its recorded path and target set [REF-1].
Each operation it represents, a derived one included, is a checked operation with its facts, not a source desugaring or an optimizer reconstruction.
It also retains each type's class [OWN-1], the release that each control-flow edge leaving an owner scope runs [STOR-3], the binders of each destructuring and each declaration bound that was checked.
Its proof record holds, for every obligation, its terminal-root identity and the derivation that discharges it [DER-1].
A terminal-root identity is the owning function instance together with the operation's `NodePath`, rule family and conjunct; the call's `NodePath`, callee and requirement `NodePath`; the postcondition's `NodePath` and relation ordinal; or a carried invariant's `NodePath`, position, path and declaration ordinal; display symbols are never identity.
The `NodePath` and position of a carried invariant [INV-2] are the call with the callee and the ordinal of its parameter; the function's own parameter or result with its ordinal; the construct that forms the value; or the atomic statement with the ordinal of its target [SHARE-2]. Its path is the steps from the value at the position to the declaring type's value, and its declaration ordinal is the invariant's place among those the declaring type declares.
A postcondition, a read it forms, and an invariant carried by a parameter's referent or a result at the function's exits are each one obligation of the function, whose record holds a derivation for each exit it is owed at, named by the return or the propagation that leaves there.
An invariant carried by a state an atomic statement holds [SHARE-2] is one obligation of the statement, whose record holds a derivation for each edge leaving its block, named by the statement that leaves there or by the block's end.
The proof record also holds each permission to overlap that a derivation granted [PAR-1], whose absence grants nothing and changes no verdict, and one target-domain obligation at each runtime-sized allocation and element-address operation [STOR-6].
No accepted operation carries an implicit runtime check or an elimination disposition: every obligation is discharged at its owning node before lowering or the source is rejected.
A relation of a contract [REL-1] has no executable form: it is represented only by its derivations and is erased before lowering.
Target lowering discharges each target-domain obligation from the selected target and the checked layout, allocation and bounds facts before emitting the governed operation, and never replaces a missing proof with a runtime guard [STOR-6].
Compilation with and without optimization facts keeps every source judgment, erases the same proof-only syntax before lowering and discharges the target-domain obligations identically; an optimizer fact discharges no target-domain obligation.
Every fact the checker has discharged may be supplied to the backend, as target attributes, instruction flags, metadata or assumptions, such as the disjointness of one call's places [EFF-5], the independence of permitted parallel work [PAR-1], a reference's validity and extent [REF-2], a discharged bound [OP-4] and a discharged integer domain [OP-17], the last licensing a no-wrap flag.
In a member that lowering overlaps, a fact is supplied only where it is derived as [PAR-1] and, for an iteration, [PAR-2] derive that member's obligations.
A supplied fact adds no runtime branch, lock, dependency or scheduling edge, its absence changes no verdict and no emitted behavior, only a fact the checker discharged may be supplied, never one a writer states, and a supply authorizes no second lowering path and no other acceptance.
The proof state is failure-atomic: no fact, summary, partial discharge, checked function or lowering input leaves semantic scratch until every premise of its judgment has succeeded, a requirement enters a callee only after the caller has discharged that call's complete instantiated requirements, runtime argument values establish nothing, and any failure discards the whole prospective checked program and every unpublished derivation root.
The proof state and its diagnostic derivations come from one source-semantic walk.
Every accepted fact has one constructor that this specification enumerates and the direct parents that constructor uses, and no runtime value, compiler-generated record, optimizer result or written conclusion supplies another route into the state.
Every parent precedes its child, every retained node is reachable from a required root, and finalization performs one reachability traversal and one remapping of identities.
An implementation chooses its private layout, but it creates no other acceptance-bearing route, omits no source fact to reconstruct it after publication, re-runs no function under a mask and consults no second checker.
A callee's summary is referenced by its concrete instance and postcondition occurrence, and a caller never imports a callee's local node identity.
The checked program is private compiler state: its layout, allocation strategy, dense identities, grouping and internal order where this specification fixes none are implementation-defined.
A diagnostic or debug projection only explains: it establishes no source fact, grants no lowering authority, and is never reloaded or checked as a second acceptance step.
The language defines no runtime proof-failure report that a writer can reach, because every obligation a writer sees is discharged before lowering or rejects the source.
An implementation may report unavailable resources, failures of the trusted base or compiler failures on channels of its own, and none of them is a source-language outcome or may be mistaken for a successful judgment.
Rejection: none.

[STOR-6] Concrete target layout is an obligation of the target stage [DIAG-4], after complete source acceptance and monomorphization.
It neither supplies nor replaces a source judgment of type formation, ownership, recursion or monomorphization, and an unavailable earlier judgment remains an unsupported compiler capability [DIAG-1].
The selected target is the exact backend target and ABI that the compiler executable and the options of its invocation fix; it is not a source declaration, a source fact or a part of the unit's identity [PROG-2].
A target-independent checked program and IR may precede this obligation, and the compiler selects the exact target and ABI before it emits any form whose object layout, allocator ABI or address arithmetic depends on one.
For every concrete representation and compiler-generated target object that ordinary materialization without optimization facts contains after monomorphization, the compiler computes size, alignment, field and payload offsets, element stride and padding under the target's ABI with checked mathematical arithmetic, statics, complete stack frames with their slots and temporaries, and call and return objects included.
An omission that ordinary lowering without optimization facts makes creates nothing to check, and neither optimizer facts nor dead-code elimination with them shrinks this set or changes its success.
Each result is checked against the allocation, ABI and address-index domain in which its object or value is used.
A required result that is not representable stops target compilation before it emits target-dependent output that contains it, and the compiler never wraps, truncates, underallocates, reduces alignment, changes the storage class [TYPE-12], emits an unrepresentable materialization in the expectation that an optimizer will erase it, or forms target addresses from it.
For every allocation that a construction or a growth materializes or resizes [OP-13, OP-10], target qualification also checks, before it lowers the operation, the actual size, alignment and stride of the elements against their language ceilings [OP-9], and the allocation's padded descriptor against the selected target's runtime-allocation byte maximum; a descriptor whose later words follow a runtime count is counted here by its fixed words.
For a value whose storage keeps its elements in pages [TYPE-12], target qualification checks the cell's fixed header and directory, each page at its allocated length, the directory's entries and their stride, and the directory's capacity, and it proves each directory index, in-page offset and scaled displacement against the particular allocation it addresses; a logical element count is not the size of one contiguous allocation.
For a runtime-sized allocation the lowered operation computes the complete allocation size, its descriptor, its padding and its elements at the actual target stride, with checked arithmetic, and compares it with the selected target's runtime-allocation byte maximum before any allocator call; a size that wraps or exceeds that maximum is heap exhaustion [STOR-8].
Where the elements are kept in pages, it computes in the same way the page count, each page's padded size at its allocated length and the complete cell size, the header with its directory capacity at the pointer stride, and applies the same maximum to each allocation.
So every materialized allocation satisfies the successful-allocation invariant: its padded descriptor and the elements its count sizes, at the actual stride, fit the selected target's runtime-allocation byte maximum, and a value whose storage spans several allocations satisfies it for each of them, a cell with its directory and each page separately.
Every byte count an allocator receives has one exact value-preserving target representation, and the allocator receives exactly that value.
Every emitted address computation is proved valid for every runtime value that reaches it: each runtime index and each scaled byte offset it uses has an exact value-preserving representation in the target's address-index domain, and scaling and offset addition do not wrap.
A bounds judgment [OP-4] together with an established complete-object-layout or successful-allocation invariant may discharge these obligations, and a backend's implicit narrowing does not.
When target qualification cannot establish one of these facts, target compilation stops before emitting the governed allocation or address operation.
Each such end of target compilation is a target-layout failure [DIAG-1], not a source rejection, a bounds failure, a runtime proof outcome or a resource-availability failure; it cites no rule, and no runtime guard takes its place.
The representability judgment covers complete generated frames but predicts no available stack capacity, which depends on call depth, recursion, the caller and the environment, so the language defines no numeric frame ceiling per array, per object or per function.
A tool or a selected target may stop compilation at a frame-capacity or resource limit of its own as a non-language failure [DIAG-1], which does not replace the representability judgment.
Exhaustion during execution is inside the trusted base [SCOPE-3]: it adds no source effect or proof fact and authorizes no hidden promotion to the heap.
Rejection: none.
