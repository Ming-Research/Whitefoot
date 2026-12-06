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

[FORM-1] Each semantic construct has exactly one spelling and each source has exactly one legal byte sequence, its canonical rendering [FORM-2]; a byte or a construct that no rule of this document forms is unknown, and a source holds none.
Non-canonical input is rejected; acceptance never formats input on the writer's behalf [BUILD-1].
Unknown constructs are rejected (conservative extension). Raw lexical scanning [FORM-3] finds an unknown byte outside a quoted candidate: an ASCII byte that can begin no token form, spanning that byte, or a valid non-ASCII scalar, spanning its complete UTF-8 encoding.
Grammar derivation finds an unknown construct at a no-row frontier [GRAM-1] at the entry of the item repetition of a source, of a statement repetition or a statement, or of one of the three repeated clause entries of a contract block: an IDENT-headed lookahead that no recognition row of a construct accepts, spanning that first IDENT token. A lookahead that selects a defined construct is not unknown.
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
| the `(` of a `use_premise` that is a delimited relation | — | one space before it: `use (a <= b);` and `use 3 times (a <= b);`; the relation's own parentheses keep the generic attachment |
| the `..` rest marker of a struct destructuring | — | one space after the preceding `,`: `let Conn(f: fh, ..) = move c;`, and with no bound field `let Conn(..) = move c;` |
| the `[` of a `module_row` list | — | one space after the `:`: `pkg::runtime: [pkg::data, pkg::queue];` |
| `move` | — | generic, so one space after it: `move b^` and `move p` |

A source-local trivia gap is the complete interval between two adjacent terminal leaves after their terminal bytes are excluded, between source start and the first terminal, or between the last terminal and source end; it holds every intervening trivia item and may be zero-width, and a source with no terminal leaf is its single gap. The rendering defines the required bytes of each gap. The first differing gap is selected by the first byte offset at which the source and its complete forest rendering differ, the end of either byte sequence counting as a boundary; because terminal bytes have already passed lexical formation, terminal membership and grammar derivation, that offset selects exactly one gap. Its location is `SourceNode` for the deepest common production node of its two terminals when both lie in one top-level item, and `SourceBytes` for a source-leading, source-final, inter-item or zero-item gap [DIAG-1]; its coordinate is the complete actual gap interval, or the zero-width terminal boundary when required trivia is missing. No renderer-authored owner, parser stack position or implementation emission order takes part in this choice.
Rejection: [FORM-2] at the first differing gap, payload the bytes the rendering requires there.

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
Rejection: [FORM-3] at the bytes, the token, sigil or dotted spelling the condition selects, payload its spelling and the expected class or terminals.

[FORM-4] A source holds no comment: outside a quoted candidate, no `//` or `/*` begins at a cursor of raw lexical scanning [FORM-3].
Documentation is the `doc` field of a declaration [GRAM-2]. Source coordinates and diagnostic derivations live in toolchain records.
Rejection: [FORM-4] at the bytes, the two bytes of the prefix, payload the prefix.

[FORM-5] Every literal has one of the following shapes, with a suffix that its row of the literal table admits.
An integer is `-?[0-9]+_TYPE`, decimal only, with a mandatory suffix; a leading `-` is admitted for a signed TYPE, and the signed value lies in TYPE's range [FORM-7].
A finite float is `-?(0|[1-9][0-9]*)\.[0-9]+(e-?(0|[1-9][0-9]*))?_TYPE`: positive exponents carry no sign, negative exponents carry one `-`, and only the integer and exponent components have the stated no-leading-zero form. Let C be the nonnegative integer formed by concatenating the integer and fraction digits, F the number of fraction digits, and E the signed integer formed by the exponent digits and their optional `-`, zero when the exponent is absent; `e-0` also gives E zero. A matching decimal whose C is zero denotes signed zero: a leading `-` selects negative zero and its absence positive zero, independently of E. Every other matching decimal denotes the exact nonzero rational whose magnitude is C × 10^(E − F), with the leading sign applied. The candidates for one finite bit pattern of TYPE are every matching decimal that rounds from its signed zero or exact rational to that bit pattern under IEEE 754 round-to-nearest, ties-to-even, and whose integer component is one nonzero digit when it has an exponent; its canonical spelling is the candidate with the fewest ASCII bytes before `_TYPE`, a tie resolved by the lexicographically least unsigned ASCII bytes. This selection is total, host-independent and unique; in particular `0.0` and `-0.0` stay distinct.
A text item is one raw ASCII-printable byte in U+0020..U+007E other than `\` and the quote that delimits its literal, or one escape: `\\`, that quote preceded by `\`, `\n`, `\t`, `\r`, or `\u{H}` with H one or more lowercase hexadecimal digits `[0-9a-f]`; no other byte is admitted. A raw byte denotes its own scalar value, `\\` U+005C, the quote escape its quote, `\n` U+000A, `\t` U+0009, `\r` U+000D, and `\u{H}` the value of H read in base 16; [FORM-7] gives each value its one spelling.
A character literal `'C'_TYPE` is exactly one text item C delimited by `'` with a mandatory suffix; it is an integer literal of TYPE spelled as a character, whose value is C's scalar value.
STRING `"..."` is a sequence of zero or more text items delimited by `"`, denoting the sequence of their scalar values; it is written in a `doc` entry [GRAM-2], as a `cvalue` [CONST-2] and as a package location [MOD-11], and is not a member of `literal`, so no expression contains one.
The generic numeric literals `0_T` and `1_T` are admitted where T is a generic parameter bounded by a numeric bound [FN-2], and denote T's additive and multiplicative identity; a concrete type writes its own suffix, so there is no second spelling.
NaN and the infinities are not literals; they are nullary operations of the operation table [OP-17].

| Production or token | Suffixes | Denotes |
| --- | --- | --- |
| integer literal | `i8`, `i16`, `i32`, `i64`, `u8`, `u16`, `u32`, `u64` | the integer of that type, as `42_i32` and `-2147483648_i32` |
| float literal | `f32`, IEEE 754 binary32; `f64`, IEEE 754 binary64 | as `1.5_f64` and `6.022e23_f64` |
| character literal | `u8`, whose value is at most 0x7F, so a `u8` character is always ASCII; `u32`, whose value is any Unicode scalar value | as `'a'_u8`, `'\n'_u8`, `'\''_u8` and `'\u{e9}'_u32` |
| `0_T`, `1_T` | a parameter T bounded by a numeric bound | the identities of T |

Inside a quoted candidate, raw lexical scanning [FORM-3] finds these defects: a final backslash, spanning it; a backslash followed by an ASCII byte other than `\`, `n`, `t`, `r`, `u` or the candidate's own quote, spanning both bytes; a backslash followed by a valid non-ASCII scalar, spanning the backslash and that scalar's encoding; a raw ASCII byte outside the admitted interior set, spanning that byte; a valid non-ASCII scalar at any other cursor, spanning its complete encoding; and, when no earlier defect applies and no unescaped closing quote occurs, the unterminated candidate, spanning its opening quote through the end of its segment. A numeric or character token whose bytes match no literal shape is rejected by terminal membership [FORM-3], spanning the token.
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
Rejection: [FORM-7] at the bytes, the literal token, payload its spelling and its value.

[FORM-8] Every source record and graph record is a sequence of complete well-formed UTF-8 encodings of Unicode scalar values, and outside a quoted candidate it holds no byte in `0x00..0x1f` other than LF and no byte `0x7f`.
Raw lexical scanning [FORM-3] judges this first at each cursor. Inside or outside a quoted candidate, a byte sequence at the cursor that does not begin one complete well-formed UTF-8 encoding is the defect, spanning its first byte; at a backslash's follower the same holds for the follower's first byte. Outside a quoted candidate, a control byte as above is the defect, spanning that byte.
Rejection: [FORM-8] at the bytes, the one offending byte, payload its value.

## 4. Grammar and the construct table

This chapter owns the grammar, whose productions of relations belong to chapter 10, and the construct table: one row for each kind of statement and expression, stating what the construct reads, the value it computes or the identity it creates, its accesses and what each contributes to the declared effect, to the interference of a call's arguments and to the footprint of parallel overlap, where control goes and the obligations it owes.

### Grammar

[GRAM-1] The grammar is the productions of every `wf-ebnf` fence of this document taken together, and it is deterministic and unambiguous: every choice, optional and repetition decision has pairwise-disjoint strong-LL(2) `SELECT_2` languages, so a parser selects exactly one arm with at most two tokens.
In source EBNF each quoted fixed atom denotes the unique sequence of raw formed tokens [FORM-3] whose concatenated bytes equal it: in particular `"->"`, `"=>"`, `".."`, `"=="`, `"!="`, `"<="`, `">="` and `"::"` each denote one compound punctuation token, and `"&"` denotes one exact punctuation token, which carries no mode, permission or other follower word. The quoted `"[0-9]+"` occurrences in the `const` production and in the optional multiplicity position of `proof_use` share the grammar's sole pattern predicate: each denotes one numeric-form token whose complete bytes match `[0-9]+`, and neither is a fixed atom. `SELECT_2` and the two-token bound count the expanded raw formed tokens, not quoted-atom occurrences. An external terminal denotes one predicate over one formed token.
A grammar terminal is therefore a predicate over a token's shape kind and exact bytes, not a priority-selected replacement token kind. Exact-spelling and union predicates may overlap only where they do not compete at one grammar decision, so such an overlap creates no ambiguous parse and no decision uses predicate priority to hide an overlap; two arms that both match are a defect of this document, not a precedence rule.
Every production maps 1:1 to one source-tree node kind. `infix_tail` maps to the infix node kind: a selected tail forms one infix node spanning the complete `expr`, the atom and the tail, so the mapping holds for the factored recognition, and its operator child is one `infix_op` or `compare_op` node. The only abbreviation expansion is [FN-3]'s hygienic expansion of interface and binding groups before semantic instantiation and IR; every expanded declaration and use keeps its written source node and member position.
Every production and external terminal predicate is owned by the numbered rule that contains its unique definition. A source-EBNF decision is a `|`, `?`, `*`, or the continuation decision of `+`; its stable identity is the zero-based ordinal of its production by first definition in this document followed by the zero-based EBNF child-index path from that production's root. Its arms keep source order, a consuming arm before an exit arm. The strong-LL(2) analysis supplies every arm's recognition `SELECT_2` rows, and recognition selects an arm only when one of its rows matches both positions.
For diagnostics, an arm's contextual rows are the two-terminal prefixes of that arm followed by the pending continuation of the actual production instances at the frontier: the remaining sequence children and repetition continuations at each enclosing EBNF occurrence, then the continuation of each actual caller instance out to the segment's start production, each completed continuation padded with `SOURCE_END`. Every predicate in a contextual row keeps its source-EBNF provenance and whether it came from inside the arm or from its continuation, and lookahead is padded to two positions with `SOURCE_END`.
Where no recognition row matches, an arm's score is the greatest proper-prefix length, zero or one, by which one of its contextual rows accepts the actual two-position lookahead. With m the greatest score at that frontier, the failure boundary is the actual lookahead token at position m, or the zero-width segment-end coordinate when that position is `SOURCE_END`; the maximal-prefix rows are the rows that score m; and the expected terminals are the distinct predicates at position m in those rows, ordered by their first terminal occurrence in the grammar, written terminals before `SOURCE_END`. A direct terminal mismatch is the same calculation with one row and a singleton expected set.
At every no-row frontier, before traversal descends, these attribution conditions are tested in order, and the first that holds stops traversal: the dotted call-or-targs spelling [FORM-3]; the forbidden call or nested-infix start [GRAM-9] and the qualified path that continues no call [MOD-13]; the name-slot mismatch [FORM-3]; the unknown construct [FORM-1]; and the leftover token [GRAM-2]. Each keeps the frontier's expected terminals and failure boundary unless its rule names a replacement.
Where none holds and exactly one arm scores strictly more than every other, traversal descends into that arm only when every next expected predicate in its maximal-prefix rows came from inside the arm rather than from its caller continuation; otherwise the frontier is the stopping point, and a tie is never guessed. Traversal follows the same source EBNF, keeps the actual caller continuation and repeats this procedure; it cannot cross from a completed arm into its continuation, make a failed row valid, insert, delete, recover or skip a token, or create a derivation or node. It runs only after recognition has failed, and reaching a successful end instead of a stopping point is a compiler-invariant failure.
At a stopping decision, the derivation fails with the rejection of the rule that owns the production containing that decision; a direct terminal mismatch fails with the rejection of the rule that owns its containing production. A recursive-descent or table-driven implementation reports the result of this same machine.
An operator-form token [FORM-3] whose suffix is neither empty nor one of `wrap`, `defined`, `checked` and `sat` of the closed `infix_op` list matches no terminal predicate.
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
                effects "waits"? contract_block? ( ";" | doc | "{" doc? stmt* "}" )
result_binding:= IDENT ":" rtype
interface_decl  := "interface" TYPEID generics? "{" doc? (fn_sig ";")* "}"
binding_decl  := "binding" TYPEID ":" (pack_use | type_path targs?) "{" doc? fn_bind* "}"
fn_sig       := "fn" IDENT "(" param_list? ")"
                "->" (result_binding | "(" result_binding ("," result_binding)+ ")")
                effects "waits"? contract_block?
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
Rejection: [GRAM-2] at the failure boundary [GRAM-1], payload the expected terminals.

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
Rejection: [GRAM-3] at the failure boundary [GRAM-1], payload the expected terminals.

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
proof_use   := "use" (("[0-9]+" | IDENT) "times")? use_premise ";"
use_premise := IDENT ("(" atom_list ")")? | "(" affine_expr compare_op affine_expr ")"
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
Rejection: [GRAM-4] at the failure boundary [GRAM-1], payload the expected terminals.

[GRAM-5] Every expression and place derives by the productions below.

```wf-ebnf GRAM-5
expr           := atom infix_tail? | call
infix_tail     := (infix_op | compare_op) atom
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
The range step is factored into `"[" atom range_tail? "]"` with `range_tail` a production of its own, because `"[" atom "]"` and `"[" atom ".." atom "]"` as two alternatives would share a `SELECT_2` language; `range_tail` maps 1:1 to its own node kind, so [GRAM-1]'s mapping holds for the factored form.
The relation and range clause productions are chapter 10's.
Rejection: [GRAM-5] at the failure boundary [GRAM-1], payload the expected terminals.

[GRAM-6] Every construct's written operands and parts meet the form obligations that this rule owns in its construct-table row [GRAM-13].
There is no general operator syntax and no precedence: an infix expression is exactly one operation over two atoms [GRAM-5, GRAM-9], composition is by binding, and no precedence, associativity or parenthesization surface exists.
The `compare_op` alternatives are the value equalities [OP-16] and the four integer orderings of the operation table [OP-17], and form infix expressions exactly as the `infix_op` arithmetic does; a call writes its type arguments after the `::` delimiter, `cvt::<A, B>(w)`, so that `IDENT "<"` begins a comparison and never a type-argument list, while a constructor call and a `type` write theirs bare.
There is no `while`.
Conditional control is selected by the type of its condition or scrutinee, one form for each class, and iteration has the ordinary loop and the ascending half-open counted loop, with their exits and next-iteration transfers; their rows [GRAM-13] state each form's obligations and control.
Outside the relations of chapter 10, every position keeps one operation over two atoms [GRAM-9], and a nested call is bound by its own binding.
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
A delivery moves or copies its operand as [OWN-1] states.
Rejection: [GIVE-1] at the construct, the delivery outside a value initializer, the statement that ends a failing path, or the binding whose initializer has no delivering path, payload the path.

[GIVE-2] Every delivery of one value initializer has one identical exact mode and type, and that pair is the mode and type derived for its binding [TYPE-5].
Derivation is agreement over the closed delivery set, never a join, widening or common-supertype rule. When every delivery delivers a reference, agreement is of the same reference kind and element or referent type [TYPE-8], and the binder's path set is [REF-1]'s union over the delivery set.
Rejection: [GIVE-2] at the construct, the first delivery whose exact mode or type differs from an earlier delivery of the same initializer, payload both modes and types.

[GRAM-8] Every construction, every arm and struct destructuring binder list, and every call of a function writes the names of its fields or parameters, each name equal to a declared one, in declared order.
A constructor call of a struct or variant type K writes every declared field of K exactly once as `IDENT ":" atom`; a nullary K is written `K()`, and there is no positional construction.
An arm for variant K, and a struct destructuring of K [PROV-6], writes declared fields of K, each at most once as `IDENT ":" IDENT`, the declared field name and then a fresh binder, and a final `..` covers every declared field it does not write; a nullary variant is written `K()`. The binder is a fresh IDENT that the writer chooses, distinct from the field name, so [TYPE-6]'s no-shadowing is never engaged by two arms binding fields of one name; binder modes are derived [OWN-13], a reference-mode binder naming the scrutinee path extended by its payload step [REF-1].
A call whose callee resolves to an ordinary function, a source function and a prelude function [PRE-1] alike, writes its arguments as a `fieldinit_list`, each `IDENT ":" atom` naming the callee's declared parameters [FN-1]; a call whose callee resolves to a row of the operation table [OP-17] writes positional `atom_list` operands, which are order-intrinsic and unnamed. Callee kind is resolved by name lookup, the same partition that already selects the callee.
Field and parameter names are redundant explicit facts [TYPE-5]: checked, never chosen and never a reordering option, since declared order is the one legal byte sequence [FORM-1]. A spelling that names only the fields two of which share a type would be a context-dependent spelling, and none is admitted [META-2].
Rejection: [GRAM-8] at the construct, the construction, binder list or call whose names fail, payload the declared field or parameter list.

[GRAM-9] Every operand in an atom-only position is an atom, and a computed value reaches another operation only through a binding.
The atom-only positions are the following production occurrences.

| Production | Atom-only occurrence |
| --- | --- |
| `atom_list` | Every list element |
| `fieldinit` | The value after `":"` |
| `infix_tail` | The right operand |
| `psuffix` | The subscript offset or slice lower endpoint |
| `range_tail` | The slice upper endpoint |
| `for_binding` | Both endpoints |
| `range_binder` | Both endpoints |

A call or constructor call in an atom-only position does not derive. A computed value is forwarded to another operation only by binding it, with derived mode and type [TYPE-5], and naming the binding; nesting and binding are not two spellings of one computation, and there is no nesting alternative [FORM-1]. A `borrow_expr` is an atom, so a reference passed as an argument needs no binding [REF-1].
At a no-row frontier [GRAM-1] whose source-EBNF provenance reaches or would next enter an atom-only position, the two actual tokens at the start of that occurrence form a forbidden start when they match a row of the following table; these are exactly the call and constructor call starts, and the second-token predicates after a call marker are the FIRST set of `callee` [GRAM-5]. In an infix-operand occurrence, a two-token start whose second token is an `infix_op` or `compare_op` token, the nested infix, is a forbidden start too. No name lookup takes part.

| Production or token | Second token |
| --- | --- |
| `IDENT` or `OPNAME` | `"("` or `"::"` |
| `"pkg"` or `"std"` | `"::"` |
| `TYPEID` | `"("`, `"<"` or `"::"` |
| `"musttail"` or `"spawn"` | `IDENT`, `OPNAME`, `TYPEID`, `"pkg"` or `"std"` |

Rejection: [GRAM-9] at the bytes, the first through the second token of the forbidden start, payload the expected terminals.

[GRAM-12] Each arm header of a match is one that its scrutinee's class admits: for an enum scrutinee a variant TYPEID with its named payload binders [TYPE-6, GRAM-8], and for an integer scrutinee one literal of the scrutinee's exact type, one IDENT naming an integer-typed named const [CONST-2] of that exact type, or the else arm.
A match dispatches on one scrutinee, evaluated exactly once before any arm is entered. An integer scrutinee produces `own T`, where T is an integer type of the operation table [OP-17] or a live type parameter bounded by the integer bound [FN-2]; an enum scrutinee follows [OWN-13]. A reference used as an integer value keeps [TYPE-7]'s rejection, a scrutinee of truth-value type keeps [GRAM-6]'s, and any other scrutinee type is [TYPE-5]'s rejection at its expression.
An integer literal header includes the character-literal forms [FORM-5] of integer type, and the forms `0_T` and `1_T` when T is bounded by the integer bound. The lexical lookup of an IDENT header admits the named-const declaration class alone [TYPE-6]; a const-generic parameter is a different class. A generic body judges its header types and values at its source instance and at each concrete instance [FN-2]; `0_T` and `1_T` are the mathematical integers zero and one.
Coverage is [ERR-2]'s judgment after these header judgments and [GRAM-14]'s succeed. Execution enters the arm whose decoded value equals the integer scrutinee, or the final else arm when its value is absent from the value-arm set; enum selection follows the declared variant. A selected arm executes once, and its normal successor is the match's continuation [FN-1], with delivery governed by [GIVE-1].
Rejection: [GRAM-12] at the construct, the arm whose header its scrutinee's class does not admit, payload the class and the header.

[GRAM-14] The arms of an integer match form one admitted set: at least one value arm, pairwise distinct decoded arm values, and zero or one else arm, which is then the final arm.
Rejection: [GRAM-14] at the construct, the later arm with a duplicate value, the first else arm that is repeated or not final, or the match when it has no value arm, payload the failed condition and, for a duplicate, the earlier arm and the decoded value.

### Construct table

[GRAM-13] Every construct form that the grammar derives has exactly one row of the construct table, or one row for each condition that selects among rows of one form, and a construct reads, accesses, computes, transfers control and owes exactly what its row states.
A row's first column names its form: a production that the form is, or a production and the text of its alternative. A row of a form that has several rows says, after `where`, what selects it. The three contribution columns hold "from its accesses" when each access contributes what the access table gives its kind, and otherwise state what differs, with the rule that states it.

| Construct | Operands read | Value computed or identity created | Accesses (one or more; each a read, write or consumption with its place) | Declared effect | Call interference | Parallel footprint | Control | Obligations | Owning rule |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `ordinary_let_rhs`, written `let` | its expression | the expression's value, bound to a fresh name whose mode and type are derived [TYPE-5] | the expression's; a write of the new binding [PAR-1] | from its accesses | from its accesses | from its accesses | the next statement | the name is fresh [TYPE-6]; a spawn here meets [WAIT-3] | TYPE-5 |
| `propagate_let_rhs`, written `propagate` | its expression, evaluated once [ERR-3] | on success the payload, bound to a fresh name [ERR-3] | the expression's; a write of the new binding [PAR-1] | from its accesses | from its accesses | from its accesses | on success the next statement; on failure a return of the failure from the function [ERR-3] | the operand and the function's result agree [ERR-3] | ERR-3 |
| `value_if` | its condition | the value its taken branch delivers, bound to a fresh name [GIVE-1, GIVE-2] | the condition's and the taken branch's; a write of the new binding [PAR-1] | from its accesses | from its accesses | the union over every branch that may execute [PAR-1] | one branch, whose deliveries end at this binding; then the next statement; it delivers nothing to an enclosing initializer [GIVE-1] | the condition is an exact `own Bool` under [OP-5]'s condition judgment [GRAM-6]; the else branch exists [GRAM-4], and one that is empty or is exactly one else-free conditional statement cannot deliver, which [GIVE-1] judges; delivery [GIVE-1, GIVE-2] | GRAM-7 |
| `value_match` | its scrutinee, once [GRAM-12] | the value its selected arm delivers, bound to a fresh name [GIVE-1, GIVE-2] | the scrutinee's, a dispatch on an enum place reading the storage that holds the tag [EFF-2, OWN-13]; the selected arm's; a write of the new binding [PAR-1] | from its accesses | from its accesses | the union over every arm that may execute [PAR-1] | the arm its scrutinee selects [GRAM-12]; then the next statement; it delivers nothing to an enclosing initializer [GIVE-1] | the scrutinee is an enum or an integer, a `Bool` scrutinee taking the conditional [GRAM-6]; headers [GRAM-12]; the arm set [GRAM-14]; exhaustive [ERR-2]; binders [GRAM-8]; delivery [GIVE-1, GIVE-2] | GRAM-7 |
| `let_stmt: "(" IDENT ("," IDENT)+ ")" "=" call ";"`, written `let` | its call | each result of the call's ordered result list, bound to its name in order [FN-1] | the call's; a write of each new binding [PAR-1] | from its accesses | from its accesses | from its accesses | the next statement | the callee declares a result list of as many results, which no other position takes [FN-1]; the names are fresh [TYPE-6] | FN-1 |
| `let_stmt: (TYPEID \| type_path) "(" ( fieldbind_list ("," "..")? \| ".." )? ")" "=" "move"? place ";"`, written `let` | its place | the named fields' values, bound to fresh names; a covered field of a consumed operand is released [WIN-3] | a consumption of the place for an affine or linear operand, a read for a copy one [OWN-1]; a write of each new binding [PAR-1] | from its accesses | from its accesses | from its accesses | the next statement | the struct is a source struct and not opaque [PROV-6, TYPE-2]; binder names [GRAM-8]; accessible fields [MOD-5]; covered fields [WIN-3] | PROV-6 |
| `set_stmt` where the right side is not a call that takes the target by value, written `set` | its right side, then the target's offsets [SET-1] | none; the value is stored at the target | the right side's and the offsets'; a write of the target, or no target access when it reinitializes a complete dead binding [EFF-2] | from its accesses | from its accesses | from its accesses | the next statement | the target resolves to a binding in scope [SET-1]; a reference variable target takes a borrow [REF-1, TYPE-7]; an affine old value is released and a linear one refused [WIN-3] | SET-1 |
| `set_stmt` where the right side is a call whose first argument is the target place itself, written `set` | the call's arguments | the callee's result, committed at the target with no program point between [OP-12] | the call's; a write of the target [OP-12] | from its accesses | from its accesses | from its accesses | the next statement | [OP-12]'s target, result and row conditions | OP-12 |
| `expr_stmt` | its call | none; the call's results are released [STOR-3] | the call's | from its accesses | from its accesses | from its accesses | the next statement | a spawn here meets [WAIT-3] | FN-1 |
| `return_stmt`, written `return` | its expressions, one for each declared result | the function's results, handed to the caller [FN-1] | the expressions'; handing over adds none [EFF-2] | from its accesses | from its accesses | from its accesses | leaves the activation after its releases [FN-1, STOR-3]; it diverges for every enclosing value initializer [GIVE-1] | the values match the declared results [FN-1]; the postconditions this exit selects hold [REL-1] | FN-1 |
| `give_stmt`, written `give` | its expression | the value of the nearest enclosing value initializer [GIVE-1] | the expression's; handing over adds none [EFF-2] | from its accesses | from its accesses | from its accesses | the continuation of that initializer; it delivers [GIVE-1] | it lies in an arm or branch of a value initializer and ends its path [GIVE-1]; agreement [GIVE-2] | GIVE-1 |
| `if_stmt`, written `if` | its condition | none | the condition's and the taken branch's | from its accesses | from its accesses | the union over every branch that may execute [PAR-1] | one branch, then the next statement; it delivers when it has an else and both branches deliver, and without an else never [GIVE-1] | the condition is an exact `own Bool` under [OP-5]'s condition judgment; an else block is not empty; an else block holding exactly one conditional statement and nothing else is written as the chained form [GRAM-6] | GRAM-7 |
| `match_stmt`, written `match` | its scrutinee, once [GRAM-12] | none | the scrutinee's, a dispatch on an enum place reading the storage that holds the tag [EFF-2, OWN-13]; the selected arm's | from its accesses | from its accesses | the union over every arm that may execute [PAR-1] | the arm its scrutinee selects, then the next statement [GRAM-12]; it delivers when every arm delivers [GIVE-1] | as `value_match`, without delivery | GRAM-7 |
| `loop_stmt`, written `loop` | none | none | the body's | from its accesses | from its accesses | from its accesses | the body entry, and from the body's end the body entry again; a normal successor exactly when an exit resolves to it [FN-1]; without one it diverges [GIVE-1] | the liveness of each outer binding agrees at the head [OWN-11]; header invariants [REL-1] | FN-1 |
| `for_stmt`, written `for` | its two bound atoms | none; a binder over the ascending half-open range, updated by the compiler [FN-1] | the bounds' and the body's | from its accesses; the compiler-owned capture, comparison and update add nothing [EFF-2] | from its accesses | from its accesses; two iterations may overlap under [PAR-2] | the body for each binder value, then the normal successor [FN-1] | the binder is not assigned [SET-1], moved or written by a callee [OWN-11]; liveness agrees at the head [OWN-11]; header invariants [REL-1]; an apart certificate [PAR-2] | FN-1 |
| `break_stmt`, written `break` | none | none | none | from its accesses | from its accesses | from its accesses | the normal successor of its resolved target loop [FN-1]; it diverges for a value initializer that loop encloses [GIVE-1] | it resolves to an enclosing loop [TYPE-6] | FN-1 |
| `continue_stmt`, written `continue` | none | none | none | from its accesses | from its accesses | from its accesses | the next iteration of its resolved target loop: the body entry, or the counted update [FN-1]; it diverges for a value initializer that loop encloses [GIVE-1] | it resolves to an enclosing loop [TYPE-6]; liveness agrees on the state it delivers [OWN-11] | FN-1 |
| `atomic_stmt`, written `atomic` | its targets' places and its guard | a binding for each target [SHARE-2] | a read of each target's handle place and of the storage its index atom names [EFF-2]; the block's | from its accesses | from its accesses | from its accesses | the block, taking effect at one point [SHARE-3]; then the next statement; it delivers when its block delivers [GIVE-1] | [SHARE-2]'s target and guard conditions | SHARE-2 |
| `invariant_stmt`, written `invariant` | none; it is erased proof syntax | none | none [EFF-2] | from its accesses | from its accesses | from its accesses | the next statement | its relation is derived at its point [REL-1, DER-1]; a certificate [PRF-1] | REL-1 |
| `proof_use`, written `use` | none; it is erased proof syntax | none | none [EFF-2] | from its accesses | from its accesses | from its accesses | the next step | its premise [PRF-1] | PRF-1 |
| `literal` | none | the literal's value [FORM-5] | none | from its accesses | from its accesses | from its accesses | the enclosing evaluation | [FORM-7] | FORM-5 |
| `atom: "move" place`, written `move` | the place's offsets | the place's value | a consumption of the place [OWN-1] | from its accesses | from its accesses | from its accesses | the enclosing evaluation | the place is affine or linear and rooted in a live own-mode binding, and a copy value is used bare [OWN-1]; no move out of a slot or element [WIN-3] | OWN-1 |
| `place` | its offsets, base before offset [SET-1] | the value at the place, copied [OWN-1] | a read of the selected storage [EFF-2]; a measure read is a field read [OP-15] | from its accesses | from its accesses | from its accesses | the enclosing evaluation | the root is live [LIV-1]; an affine or linear value is spelled `move` [OWN-1]; reading through a reference is written [TYPE-7] | OWN-1 |
| `borrow_expr`, written `&` | its place's offsets and endpoints, when the reference is formed [REF-1] | a reference naming the place's path [REF-1] | the offsets' and endpoints'; naming the referent adds no read or write of it [EFF-2] | from its accesses | from its accesses | from its accesses | the enclosing evaluation | no qualifier [REF-1]; the place is no reference variable [REF-1]; validity and no escape [REF-2, REF-3] | REF-1 |
| `psuffix: "." IDENT` | none | the field place of its base | none of its own: the enclosing construct accesses the place | from its accesses | from its accesses | from its accesses | the enclosing evaluation | the field is declared [TYPE-5] and accessible [MOD-5]; through a reference it follows the referent step [TYPE-7] | TYPE-5 |
| `psuffix: "." TYPEID "." IDENT` | none | the payload field place of the named variant | none of its own | from its accesses | from its accesses | from its accesses | the enclosing evaluation | available only where the enum is known to hold that variant [REF-1] | REF-1 |
| `psuffix: "[" atom range_tail? "]"` where it has no range tail | its offset atom, after its base [SET-1] | the element place at that logical offset [OP-4] | the offset's | from its accesses | from its accesses | from its accesses | the enclosing evaluation | an indexable base and an offset within its length [OP-4] | OP-4 |
| `psuffix: "[" atom range_tail? "]"` where it has a range tail | both endpoint atoms | the run of elements between them [REF-4] | the endpoints' | from its accesses | from its accesses | from its accesses | the enclosing evaluation | admitted as a borrow's complete place or a run's base [OP-4]; endpoints ordered and within the length [REF-4] | REF-4 |
| `psuffix: "^"`, written `^` | none | the referent place of a reference [TYPE-7] | none of its own | from its accesses | from its accesses | from its accesses | the enclosing evaluation | the place's selected kind is a reference [TYPE-8]; a run referent is only a subscript, range or measure base [TYPE-7] | TYPE-7 |
| `infix_tail` | its two atoms | the operation's result [OP-17], a comparison's by [OP-16, OP-17] | the atoms' | from its accesses | from its accesses | from its accesses | the enclosing evaluation | one operation over two atoms [GRAM-6]; the row's domain holds [OP-17] | GRAM-6 |
| `call` where the callee resolves to a function | its arguments, in declared order [FN-1] | the callee's results [FN-1] | the arguments'; each entry of the callee's row with the actual paths substituted [EFF-5]; a contract read of each place the callee's contract reads through a reference parameter [EFF-5] | the substituted row entries [EFF-2] | from its accesses, compared pairwise [EFF-5] | from its accesses | the callee's entry, then the enclosing evaluation; a waiting callee waits [WAIT-1] | the callee's requirements hold [REL-1]; named arguments [GRAM-8]; compared pairs [EFF-5] | EFF-5 |
| `call` where the callee resolves to a row of the operation table | its operands, in order [GRAM-8] | the row's result [OP-17] | the operands' | from its accesses | from its accesses | from its accesses | the enclosing evaluation | the row's domain holds before the step [OP-17] | OP-17 |
| `call` where the callee resolves to a struct or variant, a construction | its field values | a new value of that struct or variant [TYPE-5] | the field values' | from its accesses | from its accesses | from its accesses | the enclosing evaluation | named fields [GRAM-8]; accessible fields and no readonly field outside its module [MOD-5]; no opaque struct [TYPE-2]; the type's invariants hold [REL-1] | TYPE-5 |
| `call` where the callee resolves to the prelude's `swap` | its two reference arguments | none; the values the two places hold are exchanged [OP-11] | a write of each of the two places [OP-11] | from its accesses | its own two arguments may name one place, and against every other argument from its accesses [OP-11, EFF-5] | from its accesses | the enclosing evaluation | the two targets are equal or disjoint and neither is a proper ancestor of the other; no copy place [OP-11] | OP-11 |
| `call: "musttail"`, written `musttail` | as `call` | as `call` | as `call` | from its accesses | from its accesses | from its accesses | a transfer to the enclosing function's entry, after its releases, without growing the stack [FN-10] | the sole expression of a return, a direct self call, reference arguments rooted at incoming reference parameters [FN-10] | FN-10 |
| `call: "spawn"`, written `spawn` | its arguments, moved or copied into the call [WAIT-3] | one further context executing the call [WAIT-3] | the arguments'; the started context's footprint is what moved or copied into it, and for a binding the binding [WAIT-3] | from its accesses | from its accesses | from its accesses | the statement after the spawn's statement; the started context is joined [WAIT-2, WAIT-3] | [WAIT-3]'s position and callee conditions | WAIT-3 |

| Access | Declared effect | Call interference | Parallel footprint |
| --- | --- | --- | --- |
| read of a place | a read of its path [EFF-2] | a read [EFF-5] | a read path [PAR-1] |
| write of a place | a write of its path [EFF-2] | a write [EFF-5] | a write path [PAR-1] |
| consumption of a place | nothing: handing a value over adds no read or write [EFF-2] | a consumption of the place [EFF-5] | a write of the place [PAR-1] |
| contract read of a place | nothing: contracts are erased [EFF-2] | a read by the argument [EFF-5] | nothing [EFF-5] |

An access rooted only in local storage contributes no declared effect, while its footprint and its interference remain [EFF-2].
Rejection: none.

## 5. Modules, packages and programs

This chapter owns the module graph, packages, and the entry of a program.

[PROG-1] A program is a module program, whose graph [MOD-1] registers its modules, or a source bundle [PROG-2], which forms one module, and every language name it uses is declared by one of its modules, by a module of a package its graphs bind [MOD-11], by a standard library module it selects [MOD-10] or by the prelude [PRE-1].
Besides its own package, a module program reads exactly the packages its graphs bind [MOD-11] and the standard library, and a source bundle the standard library alone: there is no source include, glob import, source-path search, dynamic loading or reflection, and a module program reads exactly the records its packages' graphs register [MOD-2] and those of the standard library modules it selects [MOD-10].
Rejection: none.

[PROG-2] A source bundle is one ordered nonempty sequence of logical source records [BUILD-1], and it forms one module, the root module `pkg`, whose every record is an implementation record [MOD-2].
It has no interface record, so no declaration of it is public [MOD-6]; it may name every standard library module, as a module whose graph row lists them all [MOD-5, MOD-10]; and every other module rule applies to it unchanged.
Rejection: none.

[PROG-3] Execution starts by an ordinary call to the build-selected function with arguments matching its ordinary signature: a source bundle's function `main`, or a module program's entry [MOD-9]; the implementation establishes the arguments' declared types, ownership and requirements before making that call, exactly as any caller must [FN-1, REL-1].
A program may use any admitted signature, among them one that takes the invocation's inputs [PRE-2]; the heap is ambient and has no source spelling [STOR-8].
The ordinary call ABI, result transfer and scope-exit rules apply to Whitefoot and linked definitions alike, and an implementation engine may wait or schedule internally only while preserving this same boundary [BUILD-1].
Resource unavailability before that call and trusted-computing-base termination remain outside the source outcome guarantee [SCOPE-3].
Rejection: none.

[PROG-4] A heap declaration is written at most once in a program, only in a source bundle, and only as the first item of its first source record, where it states that the program uses no heap; what it withdraws is [PROG-5]'s.
A module program states that requirement on an entry instead [MOD-9], and none of its records writes a heap declaration.
Rejection: [PROG-4] at the declaration, the heap declaration, payload its record and position.

[PROG-5] A source bundle that carries the heap declaration [PROG-4] names no type whose own storage is on the heap, as its row of the type property table states [TYPE-12], and calls no row of the operation table whose step makes an allocation [OP-17].
The declaration withdraws exactly those types and rows: an object whose storage the runtime holds [SHARE-1] is not on the heap and remains available under it.
Each rejection carries a repair [DIAG-1].
Rejection: [PROG-5] at the use, the complete type that names such a type or the complete call of such a row, payload the type or the row.

[MOD-1] A module program is selected by one graph record, `modules.wfg`, whose directory is the package root, and each row of that record registers one module of the graph's own package and lists its exact direct dependencies; no other location, working directory or search selects it.
The graph record derives `graph_file` [GRAM-2] and passes the lexical, grammar and canonical stages as every source record does [FORM-2].
Each row registers one module: `pkg` alone registers the root module, and `pkg::a::b` the directory `a/b` below the package root; registering a directory registers none of its ancestors or descendants.
The row's bracketed list is the module's exact set of direct dependencies: every `pkg` dependency is an earlier row, which is what makes the graph acyclic, every `std` dependency a standard library module [MOD-10], and every dependency rooted at a name the graph binds a module of the bound package [MOD-16].
A row that registers an already registered module, a dependency naming the row's own module, a dependency listed twice in one row, a `pkg` dependency that no earlier row registers, and a registered or entry path rooted at an IDENT each fail this rule; a row registers, and an entry names, only modules of the graph's own package.
Written row and dependency order is preserved and never inferred; the meaning of a graph does not depend on it.
Rejection: [MOD-1] at the use, the module path, payload the failed condition.

[MOD-2] A registered module's records are the file `module.wfm` in its directory, its interface record, and the directory's direct regular files whose names end in `.wf`, its implementation records; a child directory's files belong to no ancestor module.
The bound unit orders modules by package [MOD-11] and then by row, and each module's interface record before its implementation records, which follow in byte order of their names; a record's logical path is its path below its package's root [BUILD-1], after the prefix that [MOD-11] gives a bound package's records.
Rejection: none.

[MOD-3] Each module has one declaration inventory, and no lowercase top-level declaration's spelling extends the declaring module's path to the path of a registered module.
Every top-level declaration of the module's interface and implementation records other than an alias enters the inventory. A declaration of the interface record is visible in every record of the module, and a declaration of an implementation record in every implementation record, independently of record and item order, so the interface closes over its own declarations, the public declarations of the modules it may name and the prelude [PRE-1, MOD-8]; local declarations keep their lexical scopes [TYPE-6].
The inventory declares each spelling once in each domain [TYPE-6], and an interface declaration of a function together with its one definition is one declaration of that function [MOD-15].
A lowercase declaration whose spelling extends its module's path to a registered module's path would occupy one qualified name with that module.
Visibility grants no value, proof or layout: constant dependencies, group expansion, finite instantiation and layout are judged by their own rules [CONST-2, FN-3, FN-6, STOR-6].
Rejection: [MOD-3] at the declaration, the lowercase top-level declaration, payload the module path it would occupy.

[MOD-12] A record's items begin with its heap declaration when it has one [PROG-4], then its alias header, which holds every alias of the record.
Rejection: [MOD-12] at the declaration, the alias that follows an item that is neither an alias nor the heap declaration, payload that item.

[MOD-4] An alias binds its IDENT or TYPEID, in its own record alone, to the identity that its complete path names in the alias's module, and that identity is one that an alias of its case binds.
The path is rooted at `pkg`, at `std` or at a name its package's graph binds [MOD-16]. A lowercase alias binds a registered module, or a function or named const of one; an uppercase alias binds a struct, enum, interface or binding of one, or a variant of a nongeneric enum of one, written as that enum's path followed by the variant TYPEID.
A path whose registered module the alias's module may not name is [MOD-5]'s rejection at the alias. Of another module's declarations an alias binds only public ones, and an alias of an interface record sees what that record sees [MOD-3]; a path that names nothing an alias of its case binds where the alias is written, or that names a variant of a generic enum, fails this rule.
An alias takes its target's lookup classes and collision domains, and a module alias the lexical-IDENT domain, and it collides as a declaration of its record's scope does [TYPE-6]: with another alias, with a declaration of its module's inventory, with a prelude declaration, and with a local declaration that would shadow it. A lowercase alias whose spelling is a name its package's graph binds fails this rule.
Every use of an alias resolves to its target's own identity. An alias is never public, never another alias's target, and grants no graph edge; an unused alias receives the same checks.
Rejection: [MOD-4] at the declaration, the alias, payload its path and the failed condition.

[MOD-5] Every qualified path names a module that its record may name and a declaration of that module accessible where the path is written, and every name and field selection is accessible where it is written.
A qualified `type`, `callee`, construction or destructuring target begins with a module prefix: `pkg`, `std`, a name the record's package's graph binds [MOD-16], or a module alias of the record, followed by lowercase path components [GRAM-3, GRAM-5]. The prefix names the registered module with the resulting path, a `std` prefix the standard library module with it [MOD-10], and a bound name the bound package's module with it [MOD-16]; a prefix naming no registered module, or rooted at an IDENT that is neither a bound name nor a module alias of the record, fails this rule.
A record may name its own module and the modules its module's graph row lists; naming any other module, by a prefix or by an alias, fails this rule whatever transitive or ancestral relation connects them.
The final name resolves in the named module's inventory in the grammar-selected domain [TYPE-6]; a name that inventory does not declare fails this rule, and so does a declaration of another module that is not public [MOD-6].
One accessibility rule serves executable code and annotations: every name and field selection in a body, a contract clause or definition, an invariant, a certificate premise, an effect row and a function-kind formal is accessible where it is written. A private declaration or field is accessible only in its declaring module, and a public one also in each module whose graph row lists its declaring module; prelude declarations and members keep their ordinary availability.
A construction names every field [GRAM-8], so a construction outside the declaring module requires every field to be public and supplies no readonly field [TYPE-2]; a struct destructuring or an arm outside it binds only public fields and covers the rest with `..`.
Rejection: [MOD-5] at the use, the prefix, path, selection, binder or construction that fails, payload the name and the module or access it lacks.

[MOD-13] A value position holds no qualified path that continues no call; another module's constant is read through an alias [MOD-4].
At a no-row frontier [GRAM-1] at a decision of a `call` that an `expr` or `affine_factor` derives, or of that call's `callee` or `callee_path`, the path continues no call when the tokens from the call's first token form `("pkg" | "std" | IDENT) "::" IDENT ("::" IDENT)*` through a final IDENT that is either the last token the call consumed or the frontier's first lookahead token, and the actual token after that final IDENT is neither `(` nor `::`. No name lookup takes part. In an atom-only position the same path is [GRAM-9]'s forbidden start.
Either rejection carries a repair naming the alias that binds that IDENT to the path's target in the record's alias header, `alias k = pkg::m::k;` for `pkg::m::k`, with the bare IDENT written in the path's place [DIAG-1].
Rejection: [MOD-13] at the bytes, the first token of the path through its final IDENT, payload the expected terminals `::` and `(`.

[MOD-6] `public` is written only in an interface record, on a top-level declaration, on a field of a public struct or on a payload field of a public enum, and `readonly` only on a public field [TYPE-2]; a declaration or field without `public` is private to its module, and a public enum's variants are public.
Rejection: [MOD-6] at the declaration, the item, field or payload field that writes the modifier, payload the modifier and its place.

[MOD-14] A public function's parameter and result types, bounds, effect row, contract clauses and function-kind formals, a public field's type and a public const's type name only declarations and fields that its module's clients can access: public declarations of the module, public declarations of its dependencies, prelude declarations, and public fields along every written path [MOD-5].
This holds in the declaring module as elsewhere, while a private function's contract and row may name its module's private declarations and fields.
Rejection: [MOD-14] at the use, the name or field selection its clients cannot access, payload the name.

[MOD-7] A function item of an interface record is a declaration without a body that ends in its `doc` entry, and a function item of an implementation record or a source bundle writes its body.
A struct, enum, interface, binding or const that an interface record declares has that one definition, used by every record of the module; a declaration of the same name in an implementation record is a redeclaration [TYPE-6].
Rejection: [MOD-7] at the declaration, the function item of another form, payload its record's kind.

[MOD-15] An interface function declaration has at most one definition among its module's implementation records, and that definition repeats the declaration's complete signature and contract without `public`.
The two have equal parameter order, names, kinds and types; equal result order, names and types; equal generic order, kinds and bounds; an equal effect row; and equal requires and ensures clauses in written order, compared after resolving every alias to its identity and renaming generic and contract-local binders consistently.
`doc` entries are not compared, and a contract definition whose expression is one atom is erased sharing: a use of it corresponds to that atom written in place, while a definition of a compound expression corresponds only to a definition of the same expression at the same position.
Rejection: [MOD-15] at the declaration, the definition that differs, payload its first difference.

[MOD-8] A module's source verdict covers every judgment on its records and depends only on them, the graph, the prelude and the interfaces of the modules it may name, never on another module's implementation records; a program composes only when every function it declares has a definition.
A module program's source check completes the frontend stages [DIAG-1], then judges the verdict of every module of its own package and of every package it binds [MOD-11], in the bound unit's module order, and then each named entry's composition; a standard library module's verdict is judged with the library [MOD-10].
An interface function declaration without a definition is pending: callers use its written boundary as they use every callee's [FN-1, REL-1], and it blocks only composition, lowering and publication.
A program composes when every selected module's verdict holds, every declared function has its definition, which is a body in its module's implementation records or the definition the build supplies for a host function [PRE-2, BUILD-1], every required concrete instance checks [FN-2, FN-6] and every target requirement of its entry holds [MOD-9]. After the frontend stages, composition judges the selected modules' verdicts in the bound unit's module order [MOD-2, MOD-10] before its own conditions and reports the first rejection. A rejection raised while checking a required concrete instance is reported at its template's source, in the module that declares the template, and names a call that requested the instance.
Rejection: [MOD-8] at the declaration, the declared function without a definition, payload its module.

[MOD-9] Each named entry of a graph takes a fresh entry name and names, by its full path, one public, ordinary, nongeneric function of a registered module of the graph's package.
An entry's path's last component is the function's name, and its other components name the function's module [MOD-1]. The build calls the selected function under [PROG-3], and may select an unnamed entry instead [BUILD-1]. A bound package's entries are judged for a fresh name and a registered module alone, and select nothing in a program that binds the package [MOD-11].
An entry's `no_heap` states the no-heap requirement over that entry's execution closure [MOD-17]; entries of one graph share its modules and proofs and impose no requirement on one another.
Rejection: [MOD-9] at the declaration, the entry, payload the failed condition.

[MOD-17] No component of the call graph of the execution closure of an entry that states the no-heap requirement [MOD-9] introduces a requirement of the heap.
The closure is the entry function and every function its checked body reaches through its calls, in every branch, each as the concrete instance the call selects [FN-6]; an instance's body calls the function-kind actuals it names, and an erased proof annotation calls nothing. Definitions the closure does not reach impose nothing on the entry.
A function of the closure uses the heap on its own when its body calls a row of the operation table whose step makes an allocation [OP-17], or when the concrete type of one of its parameters, its results, or a value its body evaluates, binds or releases holds, as itself, a field, a payload field or an element at any depth, private fields included, a type whose own storage is on the heap [TYPE-12], since releasing such a value frees heap storage [STOR-3]. It requires the heap when it uses the heap on its own or calls a function that requires it.
A component of the closure's call graph introduces the requirement when its functions require the heap and no function of another component that they call does.
Rejection: [MOD-17] at the declaration, the first function that uses the heap on its own, in a breadth-first walk from the entry, of the first introducing component that walk reaches, payload the call path from the entry.

[MOD-10] The standard library is one package that the toolchain supplies, judged by the rules of this chapter as every package is, and every other package names it `std`.
It is a graph record and the records of the modules it registers, in whose records `pkg` names the standard library itself. In every other package `std::a::b` is the module the standard library's graph registers as `pkg::a::b`, and a standard library record's logical path is its path below the standard library's root after the component `std`.
A `std` prefix in a standard library record, a registered or entry path that begins with `std`, and a `std` dependency that names no standard library module each fail this rule.
The standard library's graph binds no package [MOD-11].
A module program selects the standard library modules its packages' rows list, and a source bundle those its records name by a `std` path; each selected module selects its dependencies in the standard library's graph. The bound unit orders the program's modules first [MOD-2], then its bound packages' modules [MOD-11], then the selected standard library modules in the standard library's row order, so a program record's ordinal never depends on which packages or standard library modules it selects.
A standard library module's verdict depends only on the standard library's records and graph and the prelude [MOD-8], never on the program that selects it, and a check or composition reads a standard library module's records only when it selects that module.
The host modules are the standard library modules that appendix B gives [PRE-2]; every other standard library module is written in Whitefoot and checked as every module is.
Rejection: [MOD-10] at the use, the path, payload the failed condition.

[MOD-11] A package binding binds its IDENT, in its graph's package alone, to the one package its relative location reaches, and a graph binds each IDENT and each package at most once, with no cycle of bindings.
Its STRING's value is a relative location: one or more components separated by exactly one `/`, each `..` or a logical path component [BUILD-1]. The bound package's root is the directory the host reaches from the binding graph's package root by following those components in order, a symbolic link on the way being followed as the host follows it, and its graph record is the `modules.wfg` in that directory. A STRING whose value is not a relative location fails this rule.
A package is its root directory: bindings whose locations reach one directory, from whichever graphs they are written in, bind one package, whose modules, declarations and types are the same whichever name each binding gives it.
The package order of a module program is its own package and then each bound package in the order a depth-first walk first reaches it. The walk starts at the program's own package, visits each graph's bindings in written order, and on reaching a package it has not reached before reads its graph record and walks that graph's bindings before returning.
A binding that repeats an IDENT or a package of its graph fails this rule, and so does a binding that reaches its own graph's package or a package whose bindings the walk is still visiting, since it closes a cycle of bindings.
A bound package's graph is judged by the rules of this chapter as every graph is, its entries as [MOD-9] states.
A bound package's record's logical path is `package/`, the package's label, `/` and the record's path below the package's root [MOD-2]. Labels are given in binding order, the bindings of each graph in package order and within a graph in written order: a package takes the IDENT of its first binding, or, when a package labeled before it already has that label, the IDENT followed by `.` and the least decimal integer from 2 that no label given before it uses. A label names the package in no source record, and `package` is a fixed grammar atom [FORM-3], so no module directory of a program's own package has that name.
Rejection: [MOD-11] at the declaration, the package binding, payload the failed condition.

[MOD-16] A name that a graph binds to a package [MOD-11] is visible in that graph's package alone, never in a package the binding reaches, and a dependency rooted at it names a module of the bound package.
In that graph a dependency rooted at it, `name::a::b`, names the module the bound package's graph registers as `pkg::a::b`, and `name` alone names its root module; a dependency rooted at an IDENT the graph binds to no package, or naming no module of the bound package, fails this rule. In that package's records the name is a module prefix [MOD-4, MOD-5].
Rejection: [MOD-16] at the use, the module path, payload the bound name and the path.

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

This chapter owns the callable boundary, effect rows, `propagate`, recursion and tail calls, and host execution events: a context starts a host call, the host produces its outcome, the context resumes with that outcome, a context ends the execution, or the host terminates it. Each event names its source, its context, the outstanding call it concerns and its change of state.

## 10. Relations and contracts

This chapter owns the one relation language and the five places it is written: `requires`, `ensures`, type invariants, loop and local `invariant`s, and range clauses; the domain atom; and, for each read in a relation, its binding environment, its domain, the version it reads, at entry or at exit, and who proves that domain.

[REL-1] A relation is a Boolean combination of atoms. An atom is a comparison between two affine integer expressions, or a domain atom: the domain predicate of one row of the operation table, the row's selected type arguments in order, the identities of its operand values in order, and a polarity. A range clause adds one bounded `forall` outside such a combination. Every place that states a relation uses this one language.
Rejection: none.

## 11. Proof

This chapter owns the state and its meaning, a valuation for each arrival at a point; the entry content of a reference parameter's referent, which is known only on the paths its effect row and contracts read; facts and the conditions under which they hold; the sources of facts; joins and loop headers; the one derivation, its structural ceilings, and a required obligation over a ceiling, which rejects naming that ceiling; certificates; invariants; and the redundancy rules.

[STATE-1] The state at a program point maps places to symbolic values and holds facts about those values, each with the condition, over the branches taken, under which it holds; along one path facts are only added. For each concrete arrival at the point there is a valuation of the symbolic values consistent with that arrival's activation, the current iteration of each enclosing loop and the edges its activation took, under which every place holds the content the state gives and every fact whose condition holds is true. Two distinct symbols show neither that their values differ nor that the objects they name are distinct, and the state holds no fact about object identity.
Rejection: none.

[DER-1] An obligation is a relation that must be derived at one program point, and one derivation, fixed and terminating, derives every obligation. A harder proof is written as the steps of a certificate [GRAM-13] and checked by the same derivation.
Rejection: none.

## 12. Concurrency and overlap permission

This chapter owns strands; shared objects, of which a map may be a field; atomic statements, each of which touches one shared object; the order of host effects; and the permission to overlap, judged by accesses and by values, where an author's `apart` over a ceiling is a certificate that fails and rejects, and a permission the implementation tries over a ceiling is only not granted.

## 13. Rejections, diagnostics and checked compilation

This chapter owns the common model of a rejection, the order across rules, the command that deletes redundant source mechanically, the input envelope and what the build supplies and selects, the authority of lowering, which comes from the analysis phase of the program's one IR together with its proof record, and the target-stage obligations of storage layout, discharged once a target is selected [STOR-6].

[BUILD-1] The build binds the source records and graph records a check reads into one unit by their logical paths, supplies the definitions and the invocation that the source does not state, and carries out the formatting request; none of these rejects a source program or changes a verdict.
A source bundle's record [PROG-2] holds one logical path and one exact source-byte sequence. A logical path is an ASCII relative path made from one or more nonempty components separated by exactly one `/` byte, with no leading, trailing or repeated `/`; each component holds only ASCII letters, ASCII digits, `.`, `_` or `-`, and no component is `.` or `..`. Path spelling is preserved exactly and compared case-sensitively. Record order is exactly the order in the bound invocation; no path sort, host enumeration order or other reordering is applied. Within the bound unit a source record is identified by its zero-based ordinal, its exact logical path and its exact source bytes.
These are input-envelope failures, not source-language rejections: an empty record sequence, an invalid logical path, or two records with the same logical path; an absent registered directory, a missing `module.wfm`, a symbolic link at the package root or on the path of a module directory or record, a record name that is not a logical path component, and two entries of one directory that differ only in letter case [MOD-2]; and a package location that reaches no directory, a package root without its graph record, and a symbolic link at a package root [MOD-11].
Build and link supply the definitions of ordinary declarations, a host function's included [MOD-8, PRE-2], and select the invocation [PROG-3]; what their implementation language and linkage do not change is [SCOPE-1, SCOPE-3]'s. A build may select any ordinary nongeneric function of a registered module as an unnamed entry and calls it under [PROG-3] [MOD-9]. The build interprets returned values and performs any invocation teardown outside the source call; neither adds a source effect or changes acceptance.
A formatting request replaces each source whose bytes differ from its canonical rendering [FORM-2] with that rendering; it is a writer's tool outside acceptance and changes no verdict.
Rejection: none.
