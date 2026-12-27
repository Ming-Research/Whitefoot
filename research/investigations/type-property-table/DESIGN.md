# The type property table: what the active rules say of each type

Status: research for items 459 and 763 (S3, chapter 6 of the redesigned
specification in `spec/next/`). It is an inventory of the active specification
and the grounds of the type property table; nothing here is an implemented
capability or a rule. The table and the rules that read it are TYPE-12,
TYPE-9, MSR-1, OP-9, OP-16 and CONST-2 in `spec/next/kernel-spec.md`, and
appendix B's row in `spec/next/kernel-appendix.md`; the chapter's other
seventeen rules are item 763's (section 16). That draft has no authority until
the switch. The owner's four decisions are in sections 7, 8 and 13.
Line numbers are of `spec/kernel-spec.md` at a8a50977f. A counted line, written
`#n`, is a line of a rule's block as `spec/next/README.md` counts it. Verdicts
marked *manifest* were read from `tests/conformance/manifest.jsonl`; verdicts
marked *inferred* follow from the rule's text and were not run.

## 1. Question

Which properties of a type do the active rules decide by a list of type names,
where do two lists differ, and is each difference grounded or only not done at
the time; and which columns and definitions let chapter 6 state each property
once, so that every other rule reads a cell.

The comparison that could reject the proposal: if some list of section 3
cannot be written as a cell of a row, a walk over parts (section 5) or a row
of the operation table, the table does not remove that list and the proposal
is incomplete there. Section 7 names the two places where that holds.

## 2. Scale

`mentions.tsv` gives, for each of the 72 rule blocks that name one, how many
times the block's text names each of 17 type forms, the words "host
handle" and the host modules' type names. It was made by cutting the blocks as `blocks_of` in
`.github/check-spec-next.py` cuts them and matching each name as a whole word.
Rules naming each: `Array` 26, `Slots` 23, `Ring` 19, `Segments` 17, `Paged`
23, `Box` 32, `Run` 9, `Shared` 11, `SharedRead` 11, `Frozen` 6,
`DecisionCell` 7, `ConcurrentHashMap` 10, `KeySet` 10, `Entries` 9, `Option`
11, `Result` 16, `Bool` 25. 25 rules name two or more of the five shapes and
`Box`; 51 rules name a type form other than the three prelude enums.

## 3. The list sites

Each site is a sentence or table that decides something by naming types.

| Site | Rule, counted line (line) | What it lists | Goes to |
| --- | --- | --- | --- |
| a | TYPE-2 #4 (453), OWN-1 #3 (703) | the shapes declared `nocopy`; the parts a capability is read over | Copy, Drop; parts |
| b | PROV-6 #2, #5 (813, 816) | what a type owns: fields, payloads, `Box` content, elements, a `Shared`'s state; `SharedRead` and `Frozen` own nothing | parts |
| c | PROV-6 #25 to #27 (840 to 842) | the types whose release is not empty; the release graph's edges; the walk's order | Release |
| d | STOR-3 #12 to #22 (922 to 933) | one release action per type name; "every other" clauses | Release |
| e | TYPE-9 #12 to #17 (611 to 618), #9 (607) | the placement-restricted types and their homes; the places; each prelude struct's content place | Placement |
| f | STOR-1 #1 (864) | storage class per type | Storage |
| g | STOR-8 #7, #10 (903, 906) | the types a no-heap bundle cannot name; the parts a no-heap closure is walked over; the types that "remain available" | Storage; parts |
| h | CONST-2 #4 (690) | the const-eligible types; `enum`, `Box`, `Slots`, `Ring` excluded | Placement |
| i | OP-4 #1 to #3, #6 (1118 to 1120, 1123) | the indexable bases; the run selectors; the map's key offsets | Subscript |
| j | REF-4 #3 to #6, #8, #11, #12 (753 to 764) | range origins and the kind each gives; `Ring` and `Entries` refused | Reference origin |
| k | MSR-1 #14 to #27 (3788 to 3801), #32, #35 (3810, 3815) | the measures table; that the slot map is injective | Measures; Subscript |
| l | WIN-1 #1 (870) | the window types | from Measures |
| m | OP-10 #3, #11, #14 (1253, 1261, 1264); OP-14 #3 (1312) | the shapes each window operation admits | operation table |
| n | OP-9 #7 to #14 (1235 to 1242) | a layout ceiling per type | Layout ceiling |
| o | OP-16 #2 (1327) | the equality types and the types that are not | `==` |
| p | TYPE-8 #4 (594), STOR-5 | the stored positions that hold no reference | parts |
| q | SHARE-1 #6 (2438) | parts a linear state is walked over for its own handle | parts |
| r | SHARE-1 #9 (2441) | parts frozen content is walked over; the four kinds it may not hold | parts; Shared access cell |
| s | SHARE-2 #18 (2488) | parts a guard path's type is walked over | parts |
| t | SHARE-3 #5 (2497) | parts a callable boundary is walked over for a `DecisionCell` | parts; Shared access cell |
| u | PRE-2 #25 to #31 (2803 to 2810) | the self-changing host handles | Changes by itself |
| v | PAR-2 #5, #30, #38 (2341, 2366, 2374) | storage of an indexed accumulator; bases of an affine element; `Ring` denied | Subscript |
| w | RANGE-1 #12 (4785) | bases of an element projection in a range clause | Subscript |
| x | SNAP-1 #2 (3574) | permitted shapes of a snapshot | retired with SNAP-1 |

## 4. The cells as the active rules give them

One row per type form, from the sites above, written with the header and the
values of TYPE-12 in `spec/next/kernel-spec.md`, whose table of values gives
each value's meaning; the last row is appendix B's. Each cell is what the
active rules give, and the chapter's tables equal this one except in the four
cells listed below it.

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
| an enum | payload fields owned | by parts | by parts | by parts | any but const item | inline | none | none | parts | no | none | tag then payloads | none |
| an opaque struct with fields that no row names | fields owned | by parts | by parts | by parts | any but const item | inline | none | none | parts | by host table | none | fields in sequence | none |
| a fieldless opaque struct that no row names | none | by parts | by parts | by parts | any but const item | inline | none | none | no | by host table | none | (32, 16) | none |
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
| `ConcurrentHashMap<V>` | entries owned | by parts | by parts | by parts | the state of a shared object; an operand of an exchange | runtime | key | none | parts, then storage | no | none | (32, 16) | none |
| `KeySet` | none | by parts | by parts | by parts | any but const item | runtime | none | len bounded; bytes bounded | storage | no | none | (16, 8) | none |
| `Entries<V>` | entries reached | by parts | by parts | by parts | any but const item | runtime | entry offset; injective | len exact | no | no | none | (24, 8) | none |
| `DecisionCell` | none | by parts | by parts | by parts | any but const item | runtime | none | none | handle | no | one-word cell | (8, 8) | none |
| the run a `&[T]` names | elements reached | - | - | - | none | - | offset; injective; contiguous | run len | - | - | - | - | range |
| the run a `&Run<T>` names | elements reached | - | - | - | none | - | offset; injective | run len | - | - | - | - | run |
| a type parameter | by argument | by bound | by bound | by bound | by argument | by argument | none | none | by bound | by argument | by argument | by argument | none |
| `std::time::Clock`, `std::time::WallClock`, `std::process::MemoryMeter`, `std::io::HandleFactory`, `std::io::InputStream`, `std::io::OutputStream`, `std::text::Args`, `std::text::HostString`, `std::fs::DirectoryRead`, `std::fs::DirectorySource`, `std::fs::DirectoryWrite`, `std::fs::HostPaths`, `std::fs::ReadFile`, `std::fs::RelativePath`, `std::fs::WriteFile`, `std::net::SocketAddress`, `std::net::TcpListener`, `std::net::TcpReceive`, `std::net::TcpSend`, `std::process::ExitStatus`, `std::process::ProcessExit`, `std::process::StopListener`, `std::process::StopSignals` | none | by parts | by parts | by parts | any but const item | inline | none | none | no | by host table | host handle | (32, 16) | none |

The cells of the chapter that differ from the active rules:

| Row | Column | Active rules | Chapter | Ground |
| --- | --- | --- | --- | --- |
| an enum | Placement | any but const item (CONST-2) | any | the owner's decision, section 7 row 1 |
| `Array<T>` | Copy | by parts (OWN-1) | no | the owner's decision `a-runtime-capacity-array-has-no-copy` ([SPEC-GAPS.md](../spec-redesign/SPEC-GAPS.md)) |
| `ConcurrentHashMap<V>` | Placement | the state of a shared object and an operand of an exchange (TYPE-9) | any but const item | item 111, which the skeleton adopts: a map is an ordinary value, and chapter 12 (SHARE-2's map row) states what an atomic statement does with one; section 7 row 3 |
| `ConcurrentHashMap<V>` | Layout ceiling | (32, 16): no line of OP-9 names a map, so it takes the pair of "every other fieldless opaque struct" | (8, 8) | item 111: a map value is one word naming storage the runtime holds (PR 523 at 0624cdfe4) |

A Changes by itself cell `by host table` is no difference from the active
rules. Under them it reads PRE-2's table of self-changing host handles
(`spec/kernel-spec.md` lines 2805 to 2810), which names `Clock`, `WallClock`,
`MemoryMeter` and `HandleFactory`, and every other type is not self-changing.
In the draft it reads the module tables of appendix B's PRE-2, which give `yes`
to exactly those four and `no` to the other 23 host opaque structs.

Some cells read differently from this record's first version without changing
what the active rules give. The integers and floats take one row per width,
since their layout ceilings differ. `Shared<T>` and `SharedRead<T>` take two
rows, as their Drop cells differ. `Segments<T>` has the Reference origin
`none`: the active REF-4's origin table has no row for it, and a segment and
`all` form ranges by REF-4's own sentences, as a page of a `Paged<T>` does. `Entries<V>` takes any place but a const
item: the first version described it as only a reference's referent, which is
how it is formed, but no rule restricts its placement, as none restricts a
program's own fieldless opaque struct. Its Subscript cell has `entry offset`,
not `offset`: it selects an entry of type `Option<V>` through the target's key
set. It has `injective` since SHARE-2 states that distinct indices select
distinct entries below one formation, whose keys are distinct (item 1766). A type's element type and Copy, Drop and `==` read
`by parts` for every declared nominal, so no cell restates `nocopy` or
`nodrop`. The `==` cell is `no` for `Box` and the storage shapes other than
`Array<T, N>`, which OP-16 leaves out of its structural clause by name. The
other prelude opaque structs, `Shared<T>`, `SharedRead<T>`, `Frozen<T>`,
`ConcurrentHashMap<V>`, `KeySet`, `Entries<V>` and `DecisionCell`, are each
declared `nocopy` (lines 2542 to 2564), as each host handle is `nocopy` or
`nodrop` (row 20 of section 7), so the structural clause already refuses the
shared objects and host handles OP-16 also names among the types that are not
equality types; their `==` cells are `by parts`, as their Copy cells are.

## 5. The walks over parts

Nine judgments walk a type's parts at any depth. Their member lists differ:

| Judgment | Site | Fields | Payloads | Elements | `Box` content | Map entry values | `Shared` state | `SharedRead` state | Frozen value |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| a capability holds | a, b | yes | yes | yes | yes | no | yes | no | no |
| release graph edge | c | yes | yes | yes | yes | by the map's action | no | no | no |
| a linear state holds no handle of its own | q | yes | yes | yes | yes | no | yes | no | no |
| frozen content never changes | r | yes | yes | yes | yes | no | stops there | stops there | no |
| a guard path reaches no self-changing handle | s | yes | yes | yes | yes | yes | no | no | no |
| a boundary reaches no decision cell | t | yes | yes | yes | yes | not said | yes | yes | yes |
| a function uses the heap | g | yes | yes | yes | is the hit | no | no | no | no |
| an equality type | o | yes | yes | yes | not one | - | - | - | - |
| storage holds no reference | p | yes | yes | yes | yes | yes | yes | yes | yes |

Each "no" is one of three kinds:

- Excluded by a bound. `SharedRead<T: drop>`, `Frozen<T: drop>` and
  `ConcurrentHashMap<V: drop>` never hold a linear type, so the capability walk
  and walk q give the same answer with those parts included.
- Unreachable today. A map is only a shared state (site e), and the frozen walk
  stops at the `Shared` that holds it, so walk r never meets an entry value;
  `compiler/src/semantic/check/frozen.rs` says so beside its `map_entries`
  flag. Once a map is an ordinary value (111), `Frozen<S>` with a map field in
  `S` whose entries hold a `Shared` would pass walk r as worded and hold state
  that changes. The walk must then include entry values.
- Not said. Site t does not say whether a map's entry is an element. Whether
  the checker's decision-cell walk reaches entry values was not checked here.
  Site g does not walk a state behind a handle, so a function whose only heap
  value is the state of a `Shared` is not found by the type clause; no way to
  form such a value inside a no-heap closure without an allocating call was
  found, and none was searched for exhaustively.

Chapter 7 (item 460, merged at 19b3582e7) defines owned parts once, OWN-15:
the owned parts of a type are the type and the types the steps below a place
of it select, and a step that reaches a root of its own, as a shared object's
state and a frozen object's value are, selects none. The Parts cell gives, for
each row, the steps a place of the type has and what they select, and what a
handle or a reference reaches without owning it, so OWN-15 reads the cells.
The second set, a type with everything its handles reach, is chapter 12's to
define over OWN-15 (`../spec-redesign/S4-HANDOFFS.md`, the section for #465);
its edges are the `reached` values of the Parts cells. Both sets hold the type
itself, since every reader asks about it too: a const item of a `Slots<T, N>`
is refused by that type's own Placement cell, whose parts are all admitted;
`Frozen<Shared<U>>` by its content type itself; a guard path by a type that
"is or holds" a self-changing handle. OWN-15 says so of its set.

This work therefore writes no TYPE-13, which its first plan reserved for both
sets: chapter 7 merged first with the owned set, and S4's hand-off gives the
other to chapter 12. The capability cells read no set of their own: Copy and
Drop `by parts` read the declaration and the proper owned parts, and
`Shared<T>`'s Drop is `as state`, since under OWN-15 a handle owns nothing of
its object's state while a handle to a state that lacks drop must be closed
(S4-HANDOFFS.md, the section for #459). Which set each judgment reads:

| Judgment | Set | Change of verdict |
| --- | --- | --- |
| a capability holds | the Copy and Drop cells: the declaration and the proper owned parts, and `as state` for `Shared<T>` | none by the bounds above |
| walk q; storage holds no reference; a boundary reaches no decision cell | chapter 12's reach | none by the bounds above; site t gains entry values, which narrows if the checker leaves them out today (not checked) |
| release graph; an equality type; a const item's type; frozen content; a guard path | owned parts [OWN-15] | none today; frozen content gains entry values, which matters only under 111 |
| a function uses the heap | reach (chapter 2 decides) | narrows only for a state behind a handle, for which no program was found |

The three flags of `first_part` in `frozen.rs` (`map_entries`, `object_states`)
are today's three member lists in code; the two sets replace them.

Chapter 12, merged at cd3952767, stated its walks in SHARE-1 over a list of
its own: a part of a type is, at any depth, a field, a payload field, an
element, an entry of a keyed collection or owned content. That list stated
OWN-15's proper owned parts a second time and left out the type itself, so its
frozen sentence, read as written, did not refuse `Frozen<DecisionCell>` or
`Frozen<Shared<u8>>`, which `decision-cell-neg-frozen` and
`share1-neg-frozen-generic-function-part` reject today, and SHARE-2 added "whose
type, or a part of whose type" by hand. This work makes the three sentences
read OWN-15's owned parts, the type itself among them: the linear-state
sentence, with the owned parts of the state a handle names counting as the
handle's; the frozen sentence, over the Shared access cell; and SHARE-2's
guard, over the Changes by itself cell. No other sentence of chapter 12
changes.

## 6. Columns

The skeleton's header has ten property columns. Against the sixteen properties
of `../release-action-declared/DESIGN.md` (section 3, whose row numbers the
left column gives) and the sites above:

| Property | Where it goes |
| --- | --- |
| release is not empty; which action runs (rows 1, 2, 6 there) | Release does work: empty, its parts', or the action |
| copy; drop (3, 4) | Copy, Drop, read from the declaration's modifier and the parts |
| frozen content (5); a boundary reaches no decision cell | Shared access, which chapter 12 added to the skeleton's header (item 465): who else writes a value of the type, read over the owned parts or over what the Parts cells' `reached` values reach |
| needs the heap (7); storage class (site f) | a Storage column: inline, the heap, the runtime. The skeleton's map row for STOR-1 says storage class becomes a column, and the header has none |
| snapshot (8) | retired with SNAP-1 |
| representation (9) | Layout ceiling; the backend's representation is not the language's |
| equality (10) | `==` |
| lock order by type (11) | the runtime's and the checker's, no language rule |
| self-changing handles (12) | Changes by itself |
| repair kind, type identity (13, 14) | the compiler's, no language rule |
| may cross contexts (15) | no rule reads it: every value may move into a context [WAIT-3] |
| which handles may name one object (16) | not a cell: the state holds no fact about object identity [STATE-1] |
| const-eligible (site h) | Placement, with a const item as one of the places a value takes |
| window (sites l, m) | derived: chapter 7's WIN-1 calls a type a window when its Measures cell gives `len` and `cap` |

So the chapter has thirteen property columns: the skeleton's ten, Shared
access, which chapter 12 added to the skeleton's header when it merged first,
and Parts and Storage. A row may name several type forms that share every cell. Each
fieldless opaque struct of a host module is named by the one row appendix B
writes under the same header, so that a host handle no row names fails the
draft's check instead of taking the class row's Shared access `none` and
passing as frozen content. The `yes` or `no` of Changes by itself is written
once, in the table after each host module's record in appendix B's PRE-2,
whose own check requires exactly one `yes` or `no` row for each opaque struct
the record declares, so a host opaque struct with no cell fails instead of
being read as "does not change". The row of the 23 fieldless structs and the
two class rows for opaque structs hold `by host table` in that column, which
reads those tables; the four host structs with fields take the class row for
an opaque struct with fields.

Which declared opaque structs a row must name follows from what their fields
say. The thirteen the prelude declares (lines 2514 to 2564) each need a row,
with fields or without: a prelude field states the interface and not the
layout (decision `built-in-types-are-declared-opaque-structs`), so no class
row can give a `Slots` its cells. A host module's opaque struct with fields,
of which there are four, `Instant`, `CancelState`, `CancelSource` and
`CancelWatch`, "has the representation and capabilities its fields give it"
(line 2788), so the class row for an opaque struct with fields is its row and
it is named by none. A fieldless one has no part to read anything from, so
each is named.

Naming the host modules' fieldless opaque structs does not remove the class
row. A program may declare a fieldless opaque struct of its own (decision
`a-program-may-declare-an-opaque-struct`); it never has a value, but it is a
type a program writes, as a field or a type argument, so it needs a layout
ceiling for the sequence it stands in, capabilities for the struct that holds
it, and every other cell. Chapter 6 therefore keeps a class row for a
fieldless opaque struct that no row names, as it keeps one for an opaque
struct with fields that no row names, and a type a row names takes that row,
so every type has exactly one. The check, not the absence of a class row, is
what stops a host handle from being read as one that does not change: it
requires a named row for each fieldless opaque struct a host module declares.

## 7. Differences, each grounded or not done

| # | Cell | Today | Ground | Outcome |
| --- | --- | --- | --- | --- |
| 1 | a const item of an enum type (site h) | rejected, CONST-2 (*manifest*: `const2-neg-enum-not-const-eligible`) | none recorded: the text's "no allocation, no drop" does not apply to an enum of const-eligible payloads, and `cvalue` already has the variant construction form | not done; the owner decided to admit it: the enum row's Placement cell admits a const item, and each payload field's type is held to the same condition as an owned part |
| 2 | a range clause whose first element projection is over a `Ring` (site w) | rejected at formation, RANGE-1 (*inferred*; no case pins it) | none recorded; a `Ring` is admitted as a later subscript step of the same projection | not done; the owner decided to admit it: the first projection is over a type whose subscript is a u64 offset owing `i < len`, a `Ring` among them |
| 3 | a map as a field, a cell's content, an entry value or a result (site e) | rejected, TYPE-9 (*manifest*: `type9-neg-map-field`, `-map-box-content`, `-map-entry-value`, `-map-type-argument-in-a-result`) | decision `concurrent-hash-map-is-only-a-shared-state` | already decided the other way by item 111, which the skeleton adopts; the cell follows chapter 12 |
| 4 | an indexed accumulator over a `Paged`, a run or a `Segments` (site v #5 against #30) | permission denied | none recorded | permission only, no verdict; chapter 12 reads "slot map injective" |
| 5 | a `Ring` element as an affine element (site v #38) | permission denied | the text's ground is that the map wraps; MSR-1 #32 states the same map injective | permission only; chapter 12 decides |
| 6 | `append`, `split_off` on a `Paged` (site m) | rejected, OP-10 (*manifest*: `op10-neg-paged-append`, `-split-off`) | deferred: R7 of `research/investigations/paged-storage/DESIGN.md` (page adoption) | kept; needs runtime work; the operation table names its operand types |
| 7 | `insert_at`, `remove_at` on a `Paged` (site m) | rejected, OP-10 (*manifest*) | grounded: R3 there, no middle insertion | kept |
| 8 | `==` on a `Box` or a runtime-capacity shape (site o) | rejected, OP-1 (*manifest*: `op16-neg-box`) | decision `equality-types-follow-structure`: content equality was left out as unsettled | kept; needs its own design |
| 9 | a range reference over a `Ring` (site j) | rejected, REF-4 (*manifest*: `ref4-neg-range-over-ring`) | grounded: decision `contiguous-range-reference` | kept |
| 10 | frozen content holding a host value that never changes, such as `SocketAddress` or `ExitStatus` (site r) | rejected, SHARE-1 | decision `frozen-object-is-deeply-immutable` names every host handle; its ground does not reach a host value nothing changes | kept; the decision would have to change |
| 11 | `free_empty` of a bare `Slots<T>` or `Ring<T>` (OP-14 #3) | listed as admitted | cannot be written: TYPE-9 #9 refuses the move that would form the operand | dropped from the list; no verdict changes |
| 12 | `Segments` has no release line (site d) | no action stated | its elements are copy by construction (OP-13) | the cell says elements' |
| 13 | `DecisionCell` is not among the types that "remain available" without a heap (site g #8) | available, by the closed list of what is withdrawn | wording only | the Storage cell says the runtime |
| 14 | `Slots<T, N>` and `Ring<T, N>` are `nocopy` while `Array<T, N>` copies with its elements | declared | a declaration's choice; no reason is recorded | kept; a declaration is not a rule's list |
| 15 | an element projection of a range clause over an `Entries`, as its first subscript or a later one (site w) | rejected, RANGE-1 (*inferred*; no case pins it) | none recorded for the range clause, which names it as an exception. A range reference over entries is refused on a recorded ground: they are entries of a map and no run of storage (*manifest*: `share-neg-map-entries-as-a-range`) | not done; kept refused, and asked of the owner because row 2's property as first worded admits it |
| 16 | a const item of a `Slots<T, N>` or a `Ring<T, N>` (site h) | rejected, CONST-2 (*manifest*: `const2-neg-generic-struct-window`) | grounded: a const item is never `set` or moved (line 693), so a window const could move no boundary and would be an `Array<T, N>` with capacity nothing can use; the array is the const form of an inline run (`const2-pos-a-fixed-vector-const-run`), and `cvalue` has no form that builds a window | kept |
| 17 | a const item of an opaque struct with fields, or of a fieldless one such as `ExitStatus` (site h) | rejected, CONST-2 (*manifest*: `const2-neg-fielded-opaque-zero-array`; *inferred* for the fieldless one) | grounded: only a definition the build supplies forms an opaque struct's value (TYPE-2, line 455; decisions `opaque-structs-have-no-usable-constructor` and `host-scalars-are-opaque-with-constructors`), a const's evaluation "is substitution and layout only" (line 692) and calls nothing, and a fieldless one's layout is the host's (decision `host-opaque-structs-share-one-layout-ceiling`) | kept; admitting it needs calls evaluated before the program runs, a mechanism of its own |
| 18 | a const item of a `Box`, a handle, a `KeySet` or a map (site h) | rejected, CONST-2 (*manifest*: `const2-neg-a-cell-is-not-const-eligible`, `const2-neg-noneligible`) | grounded: the text's "no allocation, no drop"; each holds heap or runtime storage (the Storage cell) | kept |
| 19 | frozen content holding a fieldless opaque struct no host module declares, against one a host module declares (site r) | the first admitted, the second refused (*inferred* from SHARE-1 #9, which names "a host handle", and line 2787, which defines one as declared by a host module; no case) | grounded: only a definition the build supplies forms an opaque struct's value, and none forms a program's own (TYPE-2, line 455), so a type that holds one holds nothing that could change | kept: the class row's Shared access cell is `none`, appendix B's named row's is `host handle`, and the two differ in no other cell; both read Changes by itself from appendix B's module tables (`by host table`) |
| 20 | `==` on a fieldless opaque struct (site o) | admitted where the declaration removes no capability (*manifest*: `op16-pos-fieldless-opaque-struct`); each of the 23 a host module declares is `nocopy` or `nodrop` (counted), so OP-16's "a host handle" among the types that are not equality types follows from the structural clause | grounded: decision `equality-types-follow-structure` | kept: `==` is by parts in the class row and the named rows alike, and no cell says `no` for a host handle |

Rows 1 and 2 are the cells whose change would widen what is accepted and that
no decision or record grounds; the owner admitted both.

- Row 1. A const item of an enum type takes the variant construction form of
  `cvalue`, and its type is admitted when no owned part at any depth has a
  Placement cell that excludes a const item, so an enum with a `Slots` payload
  stays refused. The prelude's enums are enums, so the same holds for them.
  `const2-neg-enum-not-const-eligible` becomes an accept, a `property-cell`
  entry of T4's ledger. The compiler gains an enum constant's evaluation and
  static layout with the checker's property table block (C11) and the switch.
  The decision admits the item and no new use of it. A const of a copy enum
  type is read as a whole value, as any const of a copy type is (decision
  `const-read-as-whole-value`). It is not a `match` arm label, which for a
  variant keeps its parentheses (decision `integer-arm-labels`), and not an
  operand of a range clause, whose atoms admit only an integer-typed const and
  whose variant test is `e is V` (RANGE-1; decision `bool-guard-is-true`
  refused payload-free variants as named constants there). Which ordinary
  relations may name an enum const is chapter 10's to state.
- Row 2. Chapter 10 writes the condition of a range clause's first element
  projection as a property, and chapter 11 what a window's head operations
  keep of such a fact, from the window operations as changes of the store. The
  decision does not reach an `Entries`, which RANGE-1 refuses at every step of
  a projection: it too has an offset subscript owing `i < len`, and a key
  set's keys are distinct (line 2459), so the owner's words as first written
  admit it. The chapter's cells separate them twice: an `Entries` has
  `entry offset` in its Subscript cell, which selects an entry of type `Option<V>`
  through the key set, and the Parts cell `entries reached`, while a
  `Ring` has `offset; injective` and `elements owned`. So chapter 10 can state
  the property as an offset subscript over a type whose parts are elements. T2
  adds the accepting and the refusing case; no case pins today's verdict.

Row 15 is a third such cell. It stays refused: a range fact is about slots of
storage, each write making a new version of the storage it overlaps [RANGE-2],
and what a write to one entry of a map leaves unchanged among the entries
another key set or another target names has no statement to read; the handles
of two targets may name one object (`../release-action-declared/DESIGN.md`,
section 5). Admitting it needs that statement first, and can be done later by
dropping the condition on the parts. The owner is asked.

Rows 6 and 7 are the place where the table does
not remove a list: the window operations keep naming their operand types, in
the operation table, since no property separates a `Paged` from the other
windows for the middle operations. Row 10 is the other: frozen content keeps
refusing every host handle as a class.

## 8. The rule map

A list that becomes a cell leaves its rule's judgment and rejection where they
are: OP-4 still rejects a subscript of a base that is not indexable, REF-4 a
range over a `Ring`, PROV-6 a linear value left live. `spec/next/README.md`
has such a row split into part rows by the item that writes the receiving
rule. Two facts bear on that:

- The lists are not whole counted lines. OP-4 #1, OP-16 #2 and PROV-6 #25 each
  hold the list, the judgment and, for OP-4, the rejection in one line, so no
  part row can send the list alone to TYPE-12. Whole-line lists are REF-4 #3
  to #6, STOR-3 #12 to #22, PRE-2 #25 to #31 and OP-9 #7.
- A rule with two destinations is ambiguous, and every case that cites it
  needs a ledger entry naming its rules. 979 of the 3,216 manifest cases cite
  one of PROV-6, STOR-3, REF-4, OP-4, PRE-2, OP-9 and OP-16 (counted from the
  manifest); the check reports 0 ambiguous cases today.

The owner decided that such a rule's row stays whole: its judgment and its
rejection stay in the rule, the list becomes cells, and section 3 records
which counted lines held the list. No row of another chapter's map file is
split for the table, no case becomes ambiguous by it, and README's sentence
changes to say that a row is split only where a judgment moves. A case whose
verdict a cell changes may still name TYPE-12 in its ledger entry's `rules`.

The skeleton merged TYPE-9 and MSR-1 whole into TYPE-12 in `06.tsv`, and
TYPE-12 rejects nothing. TYPE-9 is the rejection rule of 25 manifest cases (a
type in a place that is not its home, a move of a cell's runtime-capacity
content) and MSR-1 of 5 (a borrow of a measure no declaration states). Those
judgments stay, so each keeps its id and its rejection, reading the Placement
and the Measures cells. On the merge base with main, 19b3582e7, the draft's
check reports 1,615 manifest cases owing a ledger entry, 1,077 of them citing a
rule with several destinations; with this work's map, 1,591 and 1,077.

## 9. Notes for the chapter's text

- Item 335: a generic struct's range type invariant is refused today by
  TYPE-11 #3 ("its struct declares no `generics`"). TYPE-11 merges into REL-1
  (chapter 10), and what an invariant means goes to chapter 11; item 464 has
  not asked the owner. Chapter 6's generics section states only that a
  declaration's relations are judged at each instance [FN-2] and cites the
  relation rules for which declarations may carry one.
- Item 259, third wording: decision `a-program-may-declare-an-opaque-struct`
  gives as its ground that a modifier only the library may write "would bring
  back the separate system declaration domain the prelude is deliberately
  not". The refused domain also covers the host declarations of the standard
  library (decision `host-declarations-live-in-std-interfaces`, first
  `replaced` line), so the ground should name both.
- OP-9 #15 (line 1242) says that "the existing recursive-type rejection
  remains", but no rule states one and no case pins one: the compiler refuses
  a nominal whose layout holds itself other than through a `Box` as an
  unsupported feature (`RecursiveNominalLayout`,
  `compiler/src/semantic/check/nominals.rs`), not as a rejection. The
  chapter's OP-9 keeps only that a pair cell expands none of the type's parts,
  and TYPE-2's condition 4 refuses a type whose layout holds itself through no
  pair (section 16).

## 10. Limits

- No program was compiled for this record. Row 2's verdict is read from
  RANGE-1's text.
- The cells of section 4 were read from the sites of section 3; a property a
  rule decides without naming a type (for example by a declaration's
  modifier) is not a site and was not inventoried.
- The cells were compared with the active rules by reading, and the
  machine-readable columns (Measures, Layout ceiling, Changes by itself) also
  by a one-off comparison with the active specification's tables, whose output
  the pull request gives; the other columns rest on the reading of the sites
  of section 3.
- Section 11's destinations are proposals for the chapters named there; only
  chapter 6's are this investigation's to write.
- Whether item 111's text for the map (placement, layout ceiling, subscript
  without `^`) is what chapter 12 will state is that chapter's to settle.

## 11. Every rule that names a type form

One row for each of the 51 rule blocks of `mentions.tsv` that name a type form
other than the three prelude enums. "Site" letters are section 3's.

| Rule | What names the type | Goes to |
| --- | --- | --- |
| FORM-2 | an example of a reference parameter mode | an example, chapter 3 |
| GRAM-3 | the `&Run<T>` parameter kind | the grammar |
| GRAM-5 | a cell's content is its field `inner` | the grammar's note; Parts |
| TYPE-2 | site a; which definitions form each opaque struct's value | Copy, Drop; the records of appendix A |
| TYPE-11 | projection steps through a cell's `inner`; targets of type `Shared` or `SharedRead` | chapter 10: the part kinds of fields and content, and a handle that reaches a state |
| TYPE-6 | `Run` in the table of declaration domains | cites the row |
| TYPE-8 | site p; `Run` | parts; the row |
| TYPE-9 | site e; the forms themselves | the rows; Placement |
| TYPE-10 | which types declare `len`, `cap`, `head`; `pages` of a `Paged` | Measures; Subscript |
| TYPE-7 | `^` on a `Box` | no name is needed: a place that is no reference |
| CONST-1 | `Array<T, N>` sizes | the form whose `len` is its constant argument (Measures) |
| CONST-2 | site h; the list form of an `Array` | Placement; Measures |
| OWN-1 | site a; a move out of a slot or an element | Copy, Drop, parts; the part kind of elements |
| REF-4 | site j | Reference origin |
| OWN-7 | page steps of a `Paged` | chapter 7: the page selector of Subscript |
| PROV-6 | sites b, c | parts; Release |
| STOR-1 | site f | Storage |
| WIN-1 | site l; each window's slot map | Measures; Subscript |
| WIN-3 | moves out of a field, a cell's content, a slot, an element; what each storage releases | chapter 7: the part kinds; Release |
| STOR-8 | site g | Storage; parts |
| STOR-3 | site d | Release |
| STOR-5 | site p | parts (EXEC-1) |
| STOR-6 | the forms target qualification sizes | chapter 13: Storage on the heap; Layout ceiling |
| OP-4 | site i | Subscript |
| OP-9 | site n; which constructions compute a size | Layout ceiling; the operation table |
| OP-10 | site m | the operation table |
| OP-13 | the construction functions of each shape; the page length of a `Paged` | the operation table |
| OP-14 | site m | the operation table |
| OP-16 | site o | `==` |
| FN-6 | examples of closed terms | a fenced example |
| CALL-4 | projection through struct fields and a cell's `inner` | chapter 10: the part kinds of fields and content |
| PAR-2 | site v | Subscript |
| SHARE-1 | sites q, r; the handle types and what forms each | parts; the rows; chapter 12 |
| SHARE-2 | site s; the types of a target's place | parts; a handle that reaches a state |
| SHARE-3 | site t | parts; the Shared access cell's `one-word cell` |
| PRE-1 | the declarations | the records of appendix A, in code fences |
| PRE-2 | site u; the declarations | Changes by itself; the records of appendix B |
| SNAP-1, SNAP-2, SNAP-3 | site x; the encodings; a handle factory's credits | retired |
| ENT-2 | the `len` of an `Array<T, N>` equals N | Measures (STATE-1) |
| MSR-1 | site k | Measures; Subscript |
| MSR-2 | a `Box` binding in a measure's support | retired |
| MSR-3 | the owned descendant projection: fields, payloads, a cell's `inner` | chapter 10: the part kinds of fields, payload fields and content |
| ENT-3 | `==` over an enum or an `Array` as an exact root | chapter 11: the `==` cell |
| ENT-3.S9 | element ranges of a const `Array<T, N>` | chapter 11: a const item whose type has elements |
| ENT-5 | a `Box` binding in a fact's support | retired |
| ENT-6 | a field read through a cell's content | retired |
| MSR-4 | `i <= N - 1` for an `Array<T, N>` | retired; Measures |
| RANGE-1 | site w; the steps of an element projection; the measures | chapter 10: Subscript, the part kinds, Measures |
| EX-1 | a doc string of the worked example | appendix C |

One more difference shows here, between lists of path steps and not of types:
CALL-4 #5 and TYPE-11 #3 admit struct fields and a cell's `inner`, while MSR-3
#36 also admits enum payload steps. Chapter 10 settles it when it states the
projection once over the part kinds.

## 12. Cell values

Two tables of the active specification are compared with the compiler's own
tables by tests that parse the specification's text: the `wf-measures` fence
(`compiler/src/semantic/tests/operation_table.rs`) and the self-changing table
(`compiler/src/library.rs`). Both fold into the property table, so its cells
stay parseable: each column has a closed set of values, a cell is one or more
of them joined by `; `, and TYPE-12's table of values is the one home of the
sets and of each value's meaning. The draft's check reads the sets from that
table and refuses any other cell, and the checker's test (C11) can parse the
same text.

Writing the chapter changed the first set this section proposed:

- Parts names each value with its kind, owned or reached, as one value, such
  as `state reached`, and says which step selects it, which is what OWN-15
  reads; a map's and a target's entries are of type `Option<V>`, as their
  subscripts select. The first version also had `verdict reached` and
  `host object reached` for a one-word cell and a host handle; no rule read
  them, and the Shared access cell of the same rows, `one-word cell` and
  `host handle`, states what they stated, so they were removed and those rows
  have Parts `none`, true of them, as no step is below a place of either.
- Drop gains `as state` for `Shared<T>`, which OWN-15 gives no owned part.
- Shared access, chapter 12's column, takes `none`, `shared handle`,
  `one-word cell` and `host handle`, and a cell is filled when it holds one of
  the last three, as chapter 12 reads it; a type parameter's `by argument` is
  read at each instance, so a generic body over `Frozen<T>` is judged at its
  arguments (`share1-neg-frozen-generic-function-part` refuses only the
  instance at `Shared<u8>`). Who writes what a handle names is
  stated there once, so the Parts values say only what a handle reaches. Its
  filled rows are exactly the four kinds SHARE-1 #9 keeps out of frozen
  content: `Shared`, `SharedRead`, `DecisionCell` and the host handles;
  `Frozen<T>`, a map, a key set and a program's own fieldless opaque struct
  have `none`.
- Storage separates a cell (`cell`), a value stored only as a cell's content
  (`in a cell`), paged storage (`in a cell, with pages`) and the shared empty
  header (`static at capacity 0`), since STOR-1's text, which merges into the
  table, states each and chapter 8 cites the last.
- Subscript gains `entry offset`, `segment offset` and `page`, since a
  subscript's offset type and the type of the place it selects are the cell's
  (chapter 8's OP-4), and `key` and `entry offset` select an `Option<V>`;
  `offset` and `page` state the slot an offset selects, which chapter 7's
  WIN-1 reads from the cell.
- Changes by itself gains `by host table`, which the two class rows for
  opaque structs and appendix B's row hold: the cell is the `yes` or `no` the
  table after the declaring host module's record in appendix B's PRE-2 gives,
  and `no` for a type no such table names. Appendix B writes each host opaque
  struct's cell in those tables, and its check requires one for each, so the property table points to them
  instead of stating the 27 cells a second time; no row holds `yes`.
- Measures names each measure with what it counts and its class, `len exact`
  or `head bounded`; `run len` and `page count` are the two that no field
  declares, which is MSR-1's rejection.
- Reference origin and Layout ceiling take words, `range`, `run`,
  `elements repeated`, since a form such as `&Run<T>` in an unquoted cell is
  read as markup. Reference origin says only what a range step `[lo..hi]`
  forms, as chapter 7's REF-4 reads it: a segment, `all` and a page form a
  range by REF-4's own sentences, so `Segments<T>` has `none`, as the active
  REF-4's origin table gives it, and `Paged<T>` has `run`.
- `-` marks a column that does not apply to the referent of a reference kind,
  which is no type, and `by argument` and `by bound` the cells of a type
  parameter.

## 13. Two works

The owner split chapter 6 into two works, so that the table merges before the
chapters that cite it:

1. Item 459: the table and appendix B's row for the host modules' fieldless
   opaque structs; TYPE-12, TYPE-9, MSR-1, OP-9, OP-16 and CONST-2;
   `06.tsv`; the draft's check of the table; this record.
2. Item 763, after the first: TYPE-1 to TYPE-8, TYPE-10, MSR-6, SET-1,
   CONST-1 and FN-2 to FN-6, each with its type lists replaced by the
   properties section 11 names, and the generics section's sentence for item
   335 (section 9); section 16 records what its map cannot.

With both, chapter 6 holds all its rules, and the check that no rule of the
chapter names a type outside the tables holds of every one of them.

## 14. The chapter's three examples

Item 352's conclusion (section 5) names three things chapter 6 should make
possible. In the chapter's text:

- Adding a shape is one row and its rows of the operation table, where adding
  `Paged` in v0.108 changed 36 rules (the item's account). `Paged<T>` is the
  row `elements owned | by parts | by parts | no | cell content | in a cell,
  with pages; static at capacity 0 | offset; injective; page | len exact; cap
  exact; page count | parts, then pages | no | none | (32, 8) | run`. Its
  Release cell, `parts, then pages`, is the kind of line the release list of
  v0.151 lacked for `KeySet`
  and `ConcurrentHashMap` (the item's account): their `storage` and `parts,
  then storage` are cells of their rows, and a row without a Release cell
  fails the draft's check.
- The walks over parts cite one definition. A judgment that walked its own
  list of fields, payloads, elements, `Box` content and handle states reads
  the owned parts of OWN-15 or chapter 12's reach, whose edges are the Parts
  cells' `reached` values; section 5 says which.
- PAR-2 reads `injective`. An indexed accumulator or an affine element is
  permitted over a base whose Subscript cell has `injective`, which
  `Array`, `Slots`, `Ring`, `Segments`, `Paged` and both range referents
  have, instead of a list that names some of them (section 7, rows 4 and 5).

## 15. The table beside the active checker (item 478)

Item 478 (C11 of `research/investigations/spec-redesign/SKELETON.md`) builds
the block `compiler/src/semantic/kernel/property.rs` from the draft's table:
`compiler/build.rs` reads chapter 6's table, its table of values, appendix B's
host row and each host module's Changes by itself table, through
`kernel/property/source.rs`. The active checker stays the acceptance path.
While a compiler test records, each property it decides by a type is also
read from the table (`compiler/src/semantic/check/property_shadow.rs`), and
`driver::tests::property_table` compares the two over every conformance case.
This section lists the active checker's sites that branch on a type's kind,
for C13, which deletes them with the active checker, and says which
comparison covers each. Measured 2026-12-07.

The comparison over the conformance corpus at 843e33c48, the counts
printed by its run on the scratch commit d3be4a5f6, which differs only in
KeySet's Release cell (records compared, and the records the table answered
otherwise):

| Question | Active answer | Records | Otherwise |
| --- | --- | --- | --- |
| Copy | `model.rs` `type_has_copy_capability` | 245325 | 0 |
| Drop | `linearity.rs` `linearity_class` | 245325 | 0 |
| Release does work | `linearity.rs` `has_nonempty_release` | 248366 | 0 |
| `==` | `expressions/equality.rs` `first_non_equality_part` | 245325 | 0 |
| Const item | `types.rs` `const_eligible_type` | 245325 | 90180 |
| Own storage on the heap | `types.rs` `names_heap_storage` | 5459 | 0 |
| Frozen content | `frozen.rs` `first_unfrozen_part` | 31 | 0 |
| Guard | `frozen.rs` `first_self_changing_part` | 22 | 0 |
| Own handle | `frozen.rs` `first_own_handle_part` | 17 | 0 |
| One-word cell | `decision_cell.rs` `reaches_decision_cell` | 126827 | 0 |
| TYPE-9 placement, per site | `types.rs` `reject_placement` | 1270742 | 5 |

On that scratch commit the 3052 release records of `KeySet` answer
otherwise and the test fails naming them. The per-type records read every
complete nominal, every element type, the types those name, and each
signature's parameter and result types; a key set is only ever a local or a
referent, so without the signatures its cell was never asked.

- The 90180 const-item records are the enum row's Placement, the owner's
  decision of section 7 row 1, and the 5 placement records are a map's
  places, section 7 row 3. Five cases' rejections follow from them, and the
  comparison holds them in its list `LEDGER_OWED`. They belong in
  `tests/conformance/next/ledger/t4.jsonl`, but the ledger's check holds each
  entry to its target under the draft's front end, which reads no type
  property cell yet: entries written for them at 3931d6732 missed three
  targets there (the enum constant stays refused under CONST-2, and the two
  cases that call `shared_map_new` reach OP-1, since that front end makes a
  map with `map_new` while the draft's appendix A still declares
  `shared_map_new`). Item 484 moves them into the ledger once a front end
  reaches these targets, each inferred from the case's source under the
  draft's rules:

  | Case | Target | Why |
  | --- | --- | --- |
  | `const2-neg-enum-not-const-eligible` | accept | CONST-2 reads the Placement cells of the type and its owned parts, and the enum row's is `any` |
  | `type9-neg-map-field` | accept | the map row's Placement `any but const item` admits a map as a struct's field |
  | `type9-neg-map-entry-value` | accept; rules TYPE-9, PRE-1 | the same cell admits a map as a map's entry value, and the map meets `shared_map_new`'s bound `drop` by parts; the case's SHARE-1 merges into PRE-1 |
  | `type9-neg-map-box-content` | reject EFF-2; rules TYPE-9, EFF-2 | the cell admits a map as a `Box`'s content, and `keep` declares `reads(cell)` that its body never exhibits |
  | `type9-neg-map-type-argument-in-a-result` | reject EFF-2; rules TYPE-9, FN-2, EFF-2 | the cell admits `Option<ConcurrentHashMap<u8>>` as the instance's result, and `nothing_of` declares `reads(handle)` that its body never exhibits |
- At 53c4d9326, 164 copy records were the runtime-capacity `Array<T>`s:
  OWN-1 gives an `Array` of either capacity form its element's capabilities,
  as the draft's row then did, and the active copy walk answers false. Giving the
  walk the element's copy (700f41ab9) admits a copy-bounded parameter taking
  an `Array<u8>` only as a referent, as the rules do, but it also accepts a
  runtime-capacity value bound to a name, a place TYPE-9 refuses it:
  `let copied = filters.inner;`, `let copied = cell^;` through a
  `&Array<u8>`, and the same binding in a copy-bounded body instantiated at
  `Array<u8>` (scratch 1908fa618, run 47794206955); before the change each is
  refused under OWN-1 or PROV-6 (scratch 0e1025701, run 47794196037). The
  active checker judges TYPE-9's homes only at written types, at type
  arguments and at a move out of a cell, so the walk's false is what keeps a
  copy of a cell's runtime-capacity content out of a binding. The change was
  taken back. The draft's row now holds `no` in its Copy column (item 1781,
  [SPEC-GAPS.md](../spec-redesign/SPEC-GAPS.md)), so the table and the active
  walk give one answer and the comparison excuses none of these records
  (decision `a-runtime-capacity-array-has-no-copy`). The active specification
  still gives this array its element's copy (OWN-1), while the active compiler
  answers that it has none; that difference stays until the switch to the
  redesigned specification.
- At 8c8a787a4 one guard record answered otherwise, from
  `share-neg-guard-reads-clock-in-key-set-entries`: the
  active walk reads `Entries<Stamp>` through its entries, and the block's first
  walk read only owned parts, which an `Entries<V>` has none of. SHARE-2 judges
  every path the guard reaches, and an index step below the reference selects
  an entry under the same root, so the block's guard walk now reads the paths
  below a place: the owned parts and the entries or elements a referent
  selects, never a shared object's state. Section 5's "owned parts" for a
  guard path holds of each path; over a type it is this walk.
- `std::snapshot::Reserve` and `Job`, which take the fieldless class row in
  the draft and count as host handles in the active rules, meet no question
  that tells the two rows apart in any case: no case freezes or guards one.
- The map's Layout ceiling of section 4 is no difference in the compiler:
  lowering gives a map `(8, 8)`, one pointer, as the draft does, while active
  OP-9 names no map and so gives it `(32, 16)`.
  `lowering::tests::property_layout` compares the ceilings.

The sites, by column, from a survey of `compiler/src/semantic/check/` at
700f41ab9 (functions that match a nominal or storage kind, test a prelude or
host name, or walk a type's parts):

| Column | Sites | Covered by |
| --- | --- | --- |
| Copy | `ownership.rs` `first_noncopy_part`; `nominals.rs` `is_copy_type` | per-type Copy |
| Drop | `linearity.rs` `release_graph_nodes` | per-type Drop |
| `==` | `equality.rs` `first_non_equality_part` | per-type `==` |
| `==` | `range_clauses/aggregate.rs` `expand_range_equality` | not compared: it expands an equality into relations, C5's comparison |
| Placement | `types.rs` `const_eligible_type`, `reject_ineligible_const_storage` | per-type const item |
| Placement | `types.rs` `reject_placement`, reached from `generics.rs` `check_type_parameter_placement` | per-site TYPE-9 |
| Placement | `expressions/places.rs` `reject_runtime_content_move`; `control/results.rs` `cell_taken_apart_repair` | not compared: a move out of a cell's content, decided at the move, and a repair's text |
| Storage | `types.rs` `names_heap_storage` | per-type own storage on the heap |
| Storage | `calls/user.rs` `reject_allocating_call_under_no_heap` | not compared: it reads which prelude operations allocate, no type's cell |
| Release does work | `linearity.rs` `release_shape`; `cleanup.rs` `drop_paths`, `residual_drop_paths`; `places.rs` `owned_take_cleanup` | per-type release; the cleanup paths read the same classification (`compiler/src/release.rs`) |
| Changes by itself | `frozen.rs` `first_self_changing_part` | the guard walk |
| Shared access | `frozen.rs` `first_unfrozen_part`, `host_opaque_template`, `is_frozen_type`, `is_frozen_content_parameter`; `nominal_instances.rs` `validate_frozen_instances` | the frozen-content walk |
| Shared access | `nominal_instances.rs` `validate_shared_instances` | the own-handle walk |
| Shared access | `decision_cell.rs` `is_decision_cell`, `reaches_decision_cell`; `control/atomic.rs` `shared_handle_type` | the one-word-cell walk; `shared_handle_type` selects the atomic target's handle and is not compared |
| Parts | `frozen.rs` `first_part`; `linearity.rs` `owned_components`; `inventory.rs` `activate_nominal_fields`, `activate_type`; `nominal_instances.rs` `reaches_only_complete_nominals`; `held.rs` `snapshot_graph`, `within_held_cover`; `ensures.rs` `aggregate_supplies_data` | the walks that read Parts; inventory activation and acceptance caching are no property, and SNAP-1 retires |
| Layout ceiling | `nominals.rs` `nominal_dependencies`; `held.rs` `fixed_host_layout` | not compared: they decide which nominals embed which and whether a layout is fixed at a symbolic instance; the ceilings are lowering's, compared by the lowering test |
| Subscript | `flat_storage.rs` `resolve_storage_path`, `table_entry_type`, `selected_place_shape`; `places.rs` `elaborate_place_member`, `resolved_place_type`, `table_entry_of`, `readonly_path_member`; `references.rs` `satisfies_referent_requirement`; `generics/operands.rs` `place_prefix_selected_kind`; `range_clauses.rs` `range_suffixes`, `range_element_suffixes`; `requires.rs` `clause_member_projections`, `clause_subscript_projection`; `types.rs` `effect_selected_position`, `effect_path` | not compared, see below |
| Measures | `control/proofs.rs` `check_affine_atom`; `flat_storage.rs` `check_indexed_measure_use`; `places.rs` `elaborate_place_members`; `range_clauses.rs` `Selected::fixed_length`; `requires.rs` `clause_trailing_measure` | not compared, see below |
| Reference origin | `references.rs` `check_place_borrow_through`, `resolve_borrow_storage`, `check_segment_borrow`, `check_range_formation` | not compared, see below |

Subscript, Measures and Reference origin are decided while a place is
formed, step by step, in each of the 24 sites above, with no predicate over a
type that a record could compare: the plan's per-site OP-4, MSR-1 and REF-4
records would need a key per place step. The new checker forms that key in
the block that reads these cells, and that block's own comparison is where
they meet the active checker: Subscript and Reference origin in C2's
place-to-value state table, item 469, and Measures in C4's fact sources,
item 471.
48 further sites branch on a kind for no property: they form or resolve
types and places, render names, select a lowering representation, or
substitute regions.

When the draft files move to `spec/` at the switch, C13 updates or removes
decision `build-derives-the-draft-type-property-table` in
`design/decisions/compiler/front-end/build-inputs.md` and the two rows of
`.github/change-scope.sh` that name `spec/next/`.

## 16. The second work

Item 763 wrote the chapter's other seventeen rules. This section holds what
its rule map cannot: the precedences among them that the chapter's order
reproduces, the rejections whose rule changes or that no active rule stated,
and the sentences that keep item 352's three examples true.

### Precedence

The active text orders these rules' rejections at one node in the places
below, and the draft reproduces each, by the order of definition (decision
`one-node-rejections-cite-the-first-defined-rule`) or by a sentence saying
that a rule forms no rejection there (DIAG-4).

| Active text | Precedence | In the draft |
| --- | --- | --- |
| TYPE-5 #13 and #22 | a mode or type mismatch after TYPE-7's implicit-read exclusivity | TYPE-7 is defined before TYPE-5, and TYPE-5 condition 4 forms no rejection where TYPE-7 condition 1 rejects |
| DIAG-1 #280 | a wrong operand type, other than TYPE-7's case, is OP-1's | TYPE-7 (chapter 6) before OP-7 (chapter 8), and OP-7's sentence that TYPE-5 judges operand agreement after TYPE-7's exclusivity |
| TYPE-6 #571 | GRAM-10's binder freshness, not TYPE-6's shadowing | TYPE-6 condition 2 before conditions 4 and 5, the first condition at an event |
| SET-1 #11 and #14 | TYPE-2 and CONST-2 own their violations, and every other cites SET-1 | TYPE-2 is defined before SET-1, and SET-1 forms no rejection where TYPE-2 or CONST-2 rejects the target, CONST-2 being defined after it |
| SET-1 #6 and #7 | a reference variable's target is REF-1's or TYPE-7's | SET-1 forms no rejection for it; TYPE-7 condition 4 |
| TYPE-8 before TYPE-9, by document order | a run form in a stored position cites TYPE-8 | TYPE-8 in "Types", before the property table |
| TYPE-9 #11 | an opaque construction naming a shape is TYPE-2's | TYPE-2 before TYPE-9 |
| TYPE-2 before TYPE-5, by document order | an opaque construction with a malformed argument list cites TYPE-2 | TYPE-2 before TYPE-5 |
| TYPE-9, TYPE-10 and TYPE-7, by document order | unchanged | the same order |
| MSR-6 #7 | a colliding binding is TYPE-6's before any use resolves | the inventory stage precedes resolution (DIAG-4) |

The draft also moves FN-2 to FN-6 from after the ownership and operation
rules to before them, and TYPE-5 after TYPE-8, TYPE-9 and TYPE-10. This reading
found no node at which two of the moved rules now meet in a new order: their
sites are distinct nodes (a callee, a binding entry, a type, a call of another
callee class), or a stage separates them. It found no precedence that the order
cannot reproduce.

### Rejections whose rule changes

Each of these changes the cited rule or states a rule where the active text
named none; the cases that pin them, where any do, are item 484's to change.

- A nominal type whose layout holds itself through no pair: TYPE-2 condition
  4, in the semantic stage at each instance, at the first field or payload
  field on the cycle whose written type names a nominal of the cycle; with
  `struct P<T> { x: T; }` and `struct S { p: P<S>; }`, `S`'s field `p`. The
  active text named no rule (section 9), and the compiler stops such a program
  as unsupported (`RecursiveNominalLayout`). No case pins it. Item 484 owes a
  case for a struct holding itself directly, two structs holding each other
  and the generic form above, each rejected citing TYPE-2, and for the same
  types through a cell, accepted.
- Two fields of one struct, two payload fields of one variant or two variants
  of one enum with one spelling: TYPE-6 condition 4, in the inventory stage, at
  the later one. The active text left fields to "the ordinary field-owner
  rules" (DIAG-1 #249), which name no rule, and stated the variants in TYPE-6.
- A struct destructuring's field binder that is not fresh: TYPE-6 condition 2,
  as GRAM-8's text states; the active GRAM-10 covered an arm's binders only.
- A result binder equal to a parameter or to another result binder: TYPE-6
  condition 4, as FN-1's text cites; the active text made it FN-9's.
- Two header invariants of one loop with one name: TYPE-6 condition 4, the
  header being one scope. The map sent INV-1 #36 to REL-5, whose text states
  distinct names only for a type's invariants, so `10.tsv` now sends it to
  TYPE-6. A failed lookup of a certificate's multiplicity name is PRF-1's,
  and of a named step's name PRF-2's, whose texts state them.
- A qualified member call naming no member of its interface: FN-5 condition 1;
  the active text left it to typed checking (DIAG-1 #249).
- A const argument naming a non-integer, a constant-capacity or a negative
  const: CONST-1 conditions 3 and 4; the active text cited DIAG-1 (CONST-1 #7).
- A reference kind as a type argument (FN-2 #4) cannot be written (GRAM-3),
  and a run form there is TYPE-8's.

The judgments the map had already moved, the capability refusal of an
instantiation from PROV-6 to FN-2 and the numeric bound of a generic numeric
literal (DIAG-1 #187) to FN-2, are as `07.tsv` and `06.tsv` give them.

### Item 335

FN-2 states that every relation a declaration carries, its type invariants
included, is formed and judged at each instance with that instance's
arguments substituted, and leaves to REL-5 which declarations may carry a type
invariant. Item 464's branch deletes REL-5 condition 4's refusal of a generic
declaration, after the owner's answer to its question
`generic-type-invariants`; the sentence holds whichever merges first.

### Item 352's three examples

Section 14's three examples still hold with the second work's rules, by these
sentences:

- Adding a shape is one row and its rows of the operation table. No rule of
  the chapter names a shape: TYPE-12's first sentence says that a rule names a
  type only through a property of its row; TYPE-8 reads the form whose
  Placement cell is `none`, TYPE-10 a Subscript cell's `page`, CONST-1 the
  Measures cells `len constant` and `cap constant`, TYPE-7 "a cell", and TYPE-2
  the construction records and prelude functions (OP-13, PRE-1) that form an
  opaque struct's value. The check's condition 5 now holds of every rule of the
  chapter.
- The walks over parts cite one definition: TYPE-2 condition 4 is a walk over
  owned parts (OWN-15) stopped below a part whose Layout ceiling cell is a
  pair, and FN-2 decides a generic nominal's capabilities at each instance from
  its row, whose `by parts` cells read OWN-15. Such a walk compares nominal
  types as instances, as INV-2's walk of carried invariants does, and FN-6
  states that it ends because a program has finitely many instances, the
  structural rule refusing a nominal that holds itself at an argument built
  from its own parameter.
- PAR-2 reads `injective` from the Subscript cell, and no rule this work wrote
  lists the bases it admits.
