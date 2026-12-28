# The skeleton of the redesigned specification and checker

This is item 456 (B1): the interfaces between the four groups that build the
redesigned language at the same time, the specification (S), the checker (C),
the conformance verdicts (T) and the Lean model (L). It is a design, approved
by the owner before it merged; nothing here is an implemented capability
unless it says so. Its sources are the conclusion of item 352 (the redesign of
the whole specification, version 167 with the owner's answers and choices
after it) and the conclusion of item 451 (the value form is built once,
version 55). Section numbers below such as "352 section 6" point into those
conclusions, which the wf-agents engine keeps.

What this merge makes concrete is in the repository, not restated here:

- `spec/next/kernel-spec.md` and `spec/next/kernel-appendix.md`: the 13
  chapters and appendices A to C, each with the paragraph naming the concepts
  it owns, the seven concept definitions as rules, and the header rows of the
  construct, operation and type property tables.
- `spec/next/rules/*.tsv`: the destination of each of the 152 active rules and
  13 sub-ids, by block or by part of a block, and the ids reserved for new
  rules.
- `spec/next/README.md`: the rule blocks, the fixed rule form, the formats of
  the rule map and of the verdict ledger, how a case's rules map, the overlay
  of the ledger on the manifest, and who edits which file.
- `.github/check-spec-next.py`, run by `make static`: the check of all of it.

## The owner's choices this design follows

- A problem over a ceiling of the one derivation (question `ceiling-outcomes`,
  option 1): a required source obligation, such as a subscript, an integer
  domain, a call's requirement or a postcondition, rejects and names the
  ceiling; an author's `apart` over a ceiling is a certificate that fails and
  rejects, as RANGE-5 has it today; a permission the implementation tries
  over a ceiling is only not granted, and the program runs sequentially with
  its verdict unchanged. Chapters 11 and 12 name these in their paragraphs.
- The side-by-side comparison runs inside the three existing conformance walk
  parts (question `compare-in-ci`, option 2).
- A case the new checker stops on as unsupported is counted apart before the
  switch and fails nothing; the count must be zero at C13 (question
  `unsupported-in-compare`, option 1).
- An atomic statement touches one shared object, beside any number of
  cancellation states it only reads, and a map may be a field of a
  shared state. This is the owner's item 111, whose PR 523 was done and green
  on 0624cdfe4 when the freeze of 2026-11-26 stopped it, and 352's conclusion
  places it in chapter 12 and gives its code to C10.
- Snapshot export leaves the core and the appendix (the owner's words in 352,
  `r1_words` version 4 there); its form as an ordinary host function is
  research item R1. Held contracts leave the core (the owner's answer
  `held-contracts` in 352).

## Chapters and the items that write them

| Item | Chapters | Map files |
| --- | --- | --- |
| S1 | 1 scope, trusted base and safety statement; 2 execution model | `01.tsv`, `02.tsv` |
| S2 | 3 lexical structure; 4 grammar and the construct table; 5 modules | `03.tsv` to `05.tsv` |
| S3 | 6 types and the type property table | `06.tsv` |
| S4 | 7 places, ownership and references | `07.tsv` |
| S5 | 8 operations and the operation table | `08.tsv` |
| S6 | 9 functions, calls, effects and host execution events | `09.tsv` |
| S7 | 10 relations and contracts | `10.tsv` |
| S8 | 11 proof | `11.tsv` |
| S9 | 12 concurrency and overlap permission | `12.tsv` |
| S10 | 13 rejections, diagnostics and checked compilation | `13.tsv` |
| S11 | appendices A, B and C | `A.tsv` to `C.tsv` |

`retired.tsv` rows name the item whose text makes the retired rule
unnecessary. An S item may add `new` rows to its own files, and splits a row
into part rows when it writes the rule that receives a part whose judgment
moves; a list that becomes cells of a table leaves its row whole. The check
holds that no id is reserved twice and that no reserved id is an id that
retires.
S2 and S7 own the grammar change together: chapter 4 keeps the grammar and
chapter 10 the productions of relations.

Three ids differ from a reading of 352 section 4 that takes old numbers along.
Host execution events are the new rule `HOST-2` in chapter 9: today's `HOST-1`
states that host effects are ordered only through shared state, a fact of
overlapped execution that `PAR-1` cites, and it keeps its number in chapter
12. The access definition is `EXEC-3` in chapter 2, one of the machine's five
definitions; chapter 7 keeps the one overlap relation `OWN-7`, which `EXEC-3`
cites. The sources of facts, today's ENT-3 and its sub-ids, are the new rule
`STATE-2` in chapter 11, except ENT-3.S7, whose operation facts become the
result facts of the operation table's rows, and ENT-3.S5, whose copy is one
value by `STATE-3`. That an atomic statement counts as
a handle on its object is already in SHARE-1 (v0.174), so S1 and S9 carry it
with SHARE-1 and no new id is reserved for it.

## Values, storage and where a fact holds

The machine holds concrete values only, and no fact or proof; facts belong to
the checker's state. Chapter 2 states the machine, chapter 11 what the state
means.

### The machine (EXEC-1 and EXEC-2)

- A value is equal to another exactly when their contents are equal: two calls
  of an ordinary function that returns a constant give equal values.
- One row of the operation table gives equal results for equal operands. A
  call is no row: EFF-3 permits an optimization to merge calls under its
  conditions, and gives no equality of values.
- Storage identity is a root's, not a value's. A binding has new storage in
  each activation of its function, an allocation in each run of it, and a
  shared object is new at each creation.
- A handle is a value that names one shared object. A creation gives an object
  distinct from every object that exists; a share gives a further handle to
  the object its argument names (SHARE-1).
- The value of a reference is a path, and in one execution it selects one
  target.

### The state (STATE-1)

STATE-1's sentence, which the C2 interface below uses as its meaning:

> The state at a program point maps places to symbolic values and holds facts
> about those values, each with the condition, over the branches taken, under
> which it holds; along one path facts are only added. For each concrete
> arrival at the point there is a valuation of the symbolic values consistent
> with that arrival's activation, the current iteration of each enclosing loop
> and the edges its activation took, under which every place holds the content
> the state gives and every fact whose condition holds is true. Two distinct
> symbols show neither that their values differ nor that the objects they name
> are distinct, and the state holds no fact about object identity.

- A reference's symbolic value is a finite set of paths, each with its branch
  condition; in a loop it is REF-1's summary at the header. The set covers the
  one target a concrete execution selects.
- A write through a reference gives each possible target a conditional
  content: the new value on the edges that select it, the old one elsewhere.
- A join does not take a fact from one arm unconditionally; a loop header
  gives a value of its own only along paths that may be at or below a place
  the body writes on a path back to the header, and composes a path above
  one from its parts (STATE-5).
- The state holds no fact about object identity, on two grounds. An atomic
  statement writes one shared object, so no judgment has to prove two
  objects apart. And the second rejected line of decision
  `atomic-statement-names-its-targets` records that `shared_share` makes
  handles at run time, so no static rule can tell two handles apart. A
  handle's ownership is checked by the ordinary rules.
- The checker's one rule here is negative: each call's result is a new
  symbol, and distinct symbols show neither that values differ nor that
  objects are distinct.

### What changes from 352 section 4

| Definition | 352 section 4 | The draft |
| --- | --- | --- |
| Value (EXEC-1, EXEC-2) | the same pure operation on the same operand values gives the same value | one operation table row gives equal results for equal operands; a call gives none; equality by content; storage identity per activation, allocation and creation; handle and object; a reference selects one target |
| Relation (REL-1) | a Boolean combination of comparisons of two affine integer expressions | adds the domain atom of every operation table row, below |
| State (STATE-1) | a map from places to symbolic values with a set of facts, only added along a path | facts carry conditions, and the meaning is a valuation for each arrival, given above |

### Five fragments

Each names the fact a correct implementation has and the wrong fact a named
wrong implementation derives.

| Fragment | Program | Required | A wrong implementation and its fact |
| --- | --- | --- | --- |
| F1 create twice, share once | `a = shared_new(0)`, `b = shared_new(0)`, `c = shared_share(&a)` | machine: `a` and `b` name two objects, `c` names `a`'s; checker: no fact about objects | a machine that merges equal-argument creations makes `a` and `b` one object; one that treats a share as a creation makes `c` a new object; a checker that derives `a ≠ b` or that `a` and `b` are disjoint from distinct symbols |
| F2 two calls of a constant function | `x = k()`, `y = k()`, `k` returning 7 | no fact `x ≠ y`; the machine gives 7 twice | a checker that derives `x ≠ y` from distinct symbols and then treats `x == y` as false |
| F3 one instruction in two iterations | `prev` carried around a loop whose body computes `v = g(i)` and branches on `v < 10` | at iteration k the fact `v < 10` holds of this iteration's `v` only on this iteration's edge; `prev` holds iteration k−1's value, and a fact about it at the header only if the header carries it | reading "the value the instruction computed last" makes iteration k−1's branch fact a fact of the current `v` |
| F4 one instruction in two activations | `x = h(n)` before a recursive call of the same function, `x` used after it | after the call `x` is the caller activation's value, and its facts survive the call | reading "the value the instruction computed last" takes the callee's `x` |
| F5 a whole assignment, then a read through an old reference | `r = &s.a.x`, then a write of `s.a.x`, or of `s.a` | a write of the referent leaves `r` valid and it reads the new content; a write of a proper prefix makes `r` invalid [REF-2] | a reference that reads a snapshot reads the old content; one kept valid across a prefix write reads storage that no longer holds `x` |

## Host execution events

The host layer stays thin, and its interface is constrained execution events.
Each event carries its source, a context or the host; its context; the
outstanding call it concerns; and its change of state.

| Event | Source | What it does |
| --- | --- | --- |
| call | a context | a host operation becomes outstanding |
| produce | the host | the outstanding operation's outcome is fixed at this moment; a deadline or a cancellation produces an outcome only while none has been produced |
| resume | a context | the context takes the produced outcome and goes on |
| context end | a context | `exit_now`, or the entry's return, ends the whole execution with a status |
| host termination | the host | ends the whole execution, also at a point with no host call, such as a signal's default action while no stop listener is open (PRE-2) |

- An outcome once produced wins: a later cancellation or deadline does not
  change it (the active specification's waiting rules say the same).
- After either end no context takes another step. A produced operation's
  effect stays; an outstanding operation's effect is whole, partial or none,
  within that operation's contract.
- The events form the execution's external history. Appendix B gives each
  host module its permitted histories, such as clock readings that never
  decrease in a context, and a `now` after a successful `sleep_until(d)` in
  the same context that is not before `d`. Lean proves the theorems once for
  every host whose histories meet the appendix, so an ordinary host function
  is added in the appendix alone.
- The machine stops in one of four ways: stuck, a legal wait, resource
  exhaustion, or the end of the execution. A legal wait is one of three: for an
  outcome the host has not produced, at an `atomic` whose guard is false, or
  at a join of a context that has not finished. Chapter 2 states progress as
  WAIT-2 does today: a context at none of the three takes a step. So marking a
  stuck instruction as waiting does not pass the theorem that no accepted
  program reaches a bad state.

Three histories, each a sequence of events with its verdict:

- H1, forbidden: `call(A, sleep_until(d))`, `produce(Ok)`, `resume(A)`,
  `call(A, now)`, `produce(t)` with `t < d`, `resume(A)`.
- H2, forbidden: `call(A, read#1)`, `produce(read#1, n bytes)`, the
  cancellation fires, `resume(A, read#1) = Cancelled`.
- H3, allowed: no context is in a host call, and the host terminates the
  execution.

## The tables

**The construct table.** A row gives the construct; the operands it reads;
the value it computes or the identity it creates; one or more accesses, each
a read, a write or a consumption with its place (OP-11's `swap` has two write
paths); what each access contributes to the declared effect (EFF-2), to the
interference of a call's arguments (EFF-5) and to the parallel footprint
(PAR-1); where control goes; the obligations it owes; and its owning rule. A
`move` adds nothing to the effect, is a consumption in interference and a
write in the parallel footprint. A contract's footprint of a read through a
reference is a read in interference only, and never a scheduling edge.

**The operation table.** A row gives the operation, its operand and result
types, its domain, proved in the state before the step and never from the
row's own result facts, its result value, the result facts it publishes once
the domain is proved, and its domain predicate.

**The type property table.** Its columns are written in chapter 6's header.

### The domain atom

A relation has, beside comparisons of affine integer expressions, one more
atom, the same for every row of the operation table:
`Dom(row predicate, [type arguments], [operand value identities], ±)`. A
branch's true edge publishes the positive atom and its false edge the
negative one; an operation's domain obligation is the positive atom. A fact
discharges an obligation only when it is positive and every component is the
same, the order of the operands included. Conversion is the instance with two
type arguments and one operand.

| Case | Step by step |
| --- | --- |
| `op6-pos-exact-domain-proofs` line 32 | `if cvt.defined::<f64, i32>(value)` publishes `+Dom(cvt.defined, [f64, i32], [value])` on its true edge, which discharges the exact conversion's goal there |
| `op6-pos-generic-conversions` lines 5 to 13 | `requires cvt.defined::<S, D>(value)` gives the entry fact `+Dom(cvt.defined, [S, D], [value])`, which discharges the conversion's goal; the forwarding call's requirement is the same atom instantiated at its caller |
| a two-operand row | `fn f(a: u32, b: u32) -> u32 requires *defined::<u32>(a, b)` gives `+Dom(*defined, [u32], [a, b])`, which discharges the goal of `a * b` in the body |

Four facts that do not discharge the obligation:

- the false edge, which publishes `−Dom(...)`;
- `let b = cvt.defined::<f64, i32>(v)` with no branch on `b`, which publishes
  no atom;
- `+Dom(cvt.defined, [f64, i64], [v])` against a conversion to `i32`, a
  different type argument;
- `+Dom(*defined, [u32], [b, a])` against `a * b`, the operands swapped.

### Reads in a relation

One grammar has two readings today: an ordinary `requires` must first prove
that its reads are defined, while a quantified range conclusion holds only
where its reads are defined, and `unchanged` may compare storage versions.
Chapter 10 fixes for that one grammar each read's binding environment, its
domain, the version it reads, at entry or at exit, and who proves the domain.
Both expressive powers stay, checked against the existing cases. The skeleton
fixes the interface only: each read in a relation carries its domain
obligation and the side that proves it. S7 chooses the spelling.

## Three samples

The sample rows live here; the specification's tables keep their header rows
until the S items fill them. Each sample gives the machine's steps with the
rows they use, the symbolic state after each step, the obligations or events,
the Lean statement, the old case, and its divergence point: which wrong
implementation reaches a different machine state, symbolic state, obligation
or history at which step.

### S1: two objects created with one argument

A new positive program, which a T item adds as a `new-case` entry; the syntax
is today's:

```
let first = shared_new::<u8>(value: 0_u8);
let second = shared_new::<u8>(value: 0_u8);
let alias = shared_share::<u8>(shared: &first);
atomic a = &first { set a^ = 5_u8; }
let seen_second = 0_u8;
atomic b = &second { set seen_second = b^; }
let seen_alias = 0_u8;
atomic c = &alias { set seen_alias = c^; }
return std::process::exit_status(code: seen_second +wrap seen_alias);
```

| Step | Row | Machine | Symbolic state | Obligations |
| --- | --- | --- | --- | --- |
| 1 | creation | object O1 holds 0; `first` names O1 | `first ↦ h1` | none from identity |
| 2 | creation | object O2, distinct from O1, holds 0; `second` names O2 | `second ↦ h2`, no fact relating `h1` and `h2` | none |
| 3 | share | `alias` names O1 | `alias ↦ h3`, no fact relating `h3` and `h1` | none |
| 4 | atomic write | O1 holds 5 | no fact about O1's state outside the statement | the ordinary ones of the write |
| 5 | atomic read | `seen_second` is 0, read from O2 | `seen_second ↦ v2`, its type's range | none |
| 6 | atomic read | `seen_alias` is 5, read from O1 | `seen_alias ↦ v3`, its type's range | none |
| 7 | return | exit status 5 | | the `+wrap` row owes none |

- Each atomic statement touches one object, beside any cancellation states it
  only reads, the language's rule.
- Lean: L1's interpreter runs the program to exit status 5; L12's statement
  that an atomic statement is atomic on its one object.
- Divergence, in the machine's run, which L1's interpreter checks: a machine
  that merges equal-argument creations reads 5 at step 5 and exits 10; one
  that treats a share as a creation reads 0 at step 6 and exits 0.
- The old case `share-pos-targets-guard-over-two-objects` holds two objects in
  its last atomic statement; T7 records it with class `tightened`.

### S2: a write through a joined reference, then a partial operation

The old case `range2-neg-joined-reference-written-struct`, rejected with
OP-2 in both languages:

| Line | Row | Symbolic state after it | Obligations |
| --- | --- | --- | --- |
| 9, 10 | aggregate construction | `s.count ↦ c1`, `t.count ↦ c2`, facts `c1 = 1`, `c2 = 1` | none |
| 11 to 15 | branch on `x < 10_u64`, join | the true edge e publishes `x < 10`; `r ↦ {s if e, t if not e}` | none |
| 16 | write through a reference | `s.count ↦ (e ? y : c1)`, `t.count ↦ (e ? c2 : y)`; the facts about `marks` stay, since neither `s` nor `t` overlaps the storage `marks` names | none |
| 17 | read | `v ↦ s.count`: on e, `v = y`; elsewhere `v = 1` | none |
| 18 | `251_u8 + v` | | OP-2's domain `251 + v ≤ 255`, key `(the case, bump, the node of +, OP-2, 0)`, open on e, where `y` may be 9: rejected |

- Lean: L8's statement that a step stays covered, here for the arrival that
  takes e, whose valuation maps `s.count` to `y`'s value.
- Divergence at line 16: an implementation that skips the update after the
  write keeps `s.count ↦ c1 = 1`, proves the domain and accepts.
- The pair, `range2-pos-joined-reference-write-keeps-unrelated-facts`, makes
  the same write and then calls `need(marks)`, whose requirement is the range
  fact `small` on `marks`. Because the write touches neither the storage
  `marks` names nor its facts, the requirement holds and the case accepts. An
  implementation that forgets every fact at a write rejects it at the call.

### S3: one context ends the execution while a host call is outstanding

A paper trace, since no case can schedule this deterministically:

`call(A, write#1)`, `produce(write#1, n bytes)`, `resume(A, write#1)`,
`call(B, read#2)`, `call(C, exit_now(1))`, `end(C, 1)`.

- Allowed: write#1's effect is present; read#2's effect is whole, partial or
  none, within its contract; the execution's status is 1.
- Forbidden: (i) write#1's effect absent; (ii) any event after `end`, such as
  `resume(B, read#2)`, a release or a join; (iii) read#2 with an effect its
  contract does not allow.
- Lean: L6's statement that the end of an execution keeps every produced
  effect and runs no further step.
- Divergence: a model in which an exit erases the host's effects admits (i);
  a model that lets other contexts finish first admits (ii).
- `wait2-run-exit-beside-false-guard` stays as the check that an exit passes
  a join; it has no outstanding host call.

## The checker's blocks and their interfaces

New code goes in `compiler/src/semantic/kernel/`, one module per block. The
switch (C13) deletes the entailment, the range judgment and the old
permission derivation.

| Block | Module | Owns |
| --- | --- | --- |
| C1 value form | `compiler/src/ir.rs` | the analysis phase of the one IR (C1a, C1p, C1b, C1c below) |
| C2 state | `kernel/state` | the table from places to values along the analysis phase, and the facts with their conditions |
| C3 derivation | `kernel/derive` | the one derivation, its ceilings, the interval of a value, the shortcuts |
| C4 fact sources | `kernel/sources` | facts from operation table rows, type ranges, branch edges, `match`, measures and contracts |
| C5 relation language | `kernel/relation` | forming the five places a relation is written, the domain atom and the reads' domains |
| C6 certificates | `kernel/certificate` | `use` steps, products, range fact and type invariant instances, `apart` |
| C7 invariants | `kernel/invariant` | loop, local and type invariants |
| C8 redundancy | `kernel/redundancy` | OP-5 and PRF-1, `apart` included, judged by their basis (DER-3); EFF-2; the deletion command |
| C9 permission | `kernel/permission` | overlap permission by accesses and by values |
| C10 concurrency | runtime and checker | one shared object per atomic statement, a map a field of a shared state, from PR 523's code |
| C11 property table | `kernel/property` | the type property table read in place of type-name branches |
| C12 diagnostics | `kernel` | rejection payloads and repairs of the new rules |
| C13 switch | | the one merge that makes the new specification and checker active |

```mermaid
graph LR
  K[structural checking<br/>a formed, unproved tree] --> V[C1 value form<br/>analysis phase]
  V --> S[C2 state]
  F[C4 fact sources] --> S
  R[C5 relations] --> P
  S --> P[problem]
  P --> D[C3 derivation<br/>proved, refuted, open, over a ceiling]
  D --> O[obligation records]
  O --> X[C6 to C9]
```

### The input boundary

The new checker takes the tree once structural checking has formed it and
before any separation obligation or entailment is proved: OWN-7's index
separation already calls a proof, so a source the old checker rejects in
entailment still reaches the new one. At a write, the separation question is
answered in the state before the write, and the state after it is committed
then. Before C1 to C4 are split, one vertical slice takes a case the old
checker rejects and the new one accepts from source to the new verdict. Its
handoff names the case, the old rejection's rule and its span, so the slice is
shown to pass the old entry point. The manifest holds no such case today, so
the slice item takes one from a T ledger entry of class `transfer-keeps-facts`
or `derivation-stronger`.

### C1: the value form

The value form is the analysis phase of the one IR, adopted from 451 sections
4.2 to 4.4 with one narrowing. Its parts: a root (a binding of the
activation, the referent of a reference or range parameter, the state of an
atomic statement's shared object, a `const` or frozen value, a one-word
cell); a place (a root and steps, never an address in this phase); a
definition (one result of one instruction, or a block parameter, with its
checked type and source node); a value (a class of definitions, equal by
three rules that need no proof: one operation table row on the same operand
values, one read of the same content on the same path, a block parameter all
of whose predecessors pass one value; a call's result is always a new value);
the content a root holds at a point; instructions, each one row of the
construct table; blocks; and regions, the statement tree. The validator holds
451 section 4.3's six invariants. The checker reads only the analysis phase.

This replaces the sentence of 352 section 4 that said ownership keeps an old
version from being read at run time, which does not hold: after `let b = a;`
a write to `a` leaves `b` holding the old content of `a`. What holds is this.
Every run-time read of storage is one positioned read instruction, which reads
the content at that point and gives one separate value, a snapshot. Old
content is mentioned only by proof instructions, or lives on as such a
snapshot, whose backing the storage placement rules already manage.

### Interfaces

The shapes below are examples of the interface, not committed Rust:

```rust
// C2. The state reads the analysis phase and gives two things; its meaning is
// STATE-1's sentence.
fn content(&self, point: Point, place: PlaceId) -> ValueId;
fn facts(&self, point: Point) -> &[Conditional<Fact>];
// C3. A problem is facts about values and one goal relation.
struct Problem { facts: Vec<Conditional<Fact>>, goal: Relation, atoms: Vec<Atom> }
enum Outcome { Proved, Refuted, Open, Ceiling(Which) }
fn derive(problem: &Problem) -> Outcome;
// C4. A fact source emits facts on values at one instruction or edge.
fn facts_at(instruction: InstId) -> Vec<Conditional<Fact>>;
// An obligation record, as every obligation is one checker record today
// (decision every-obligation-is-a-checker-record).
struct Obligation { rule: RuleId, key: Key, class: Class, relation: Relation }
enum Class { Required, Permission, TargetStage }
```

At a function's entry, C2 holds content for a reference parameter's referent
only on the paths its effect row and contracts read (451 section 4.7). Two
reference parameters may name disjoint parts of one object, so an unwritten
`a` does not show that all of `a`'s referent is unchanged. Chapter 11 owns
this as a concept of the state; S8 writes its rule.

A fact is about values, never about a place's name. A write gives the written
root a new version, whose read along a path is defined by cases over where
the path meets the written place (OWN-7), and removes nothing (STATE-3, the
owner's answer to item 464's question `write-versions`); a call does the same
for each place its substituted effect row writes, then adds its postcondition
as facts relating the arguments' values, the result and the new versions
(CALL-6).

The derivation answers only proved, refuted, open, or over a named ceiling.
Its shortcuts can be switched off in tests, and on and off give the same
outcome for the same problem, including a problem over a ceiling whose goal a
shortcut sees as plainly true: both settings answer the same
`Ceiling(which)`. Each shortcut carries its ground that it proves only what
the derivation proves (L9).

An obligation record is in one of three classes: a required source
obligation, an author's `apart` among them; a permission the implementation
tries; or a target-stage obligation such as STOR-6's.

## The ceilings

- 352 section 4's claim of constant work per obligation and linear work in
  all is withdrawn; it is a cost goal still to be argued.
- There is no structural ceiling N. Item 450 measured the owner's join rule
  (`research/investigations/derivation-ceiling/DESIGN.md`, section "Version
  2"), and the owner's answers there keep only an obligation's own problem's
  two ceilings: 4,096 atoms, counted after its definitions are added, and 256
  instances of one fact (DER-2). A join has no ceiling: its bound is computed
  over its forms alone, and what a derivation leaves out of reach is open,
  naming the joins it left undecided (DER-1).
- DER-2 states how a problem is counted and that the atoms' ceiling is named
  where both are exceeded.
- The outcomes over a ceiling are the owner's choice listed above.

## The side-by-side comparison

Before the switch the old checker is the acceptance path, and the manifest is
its verdict on every case, enforced by the existing conformance walk on every
gate run. The comparison has two levels and runs inside the three existing
walk parts (the owner's choice): the walk already runs the old checker on each
case, records its obligations, and then has the new checker judge the same
case. The comparison reports under test names of its own, apart from the
walk's verdict failures. At the switch the old half is deleted and what
remains is the new walk.

**Its cost.** An estimate, to be measured once the comparison is wired (each
walk job's time over three runs): each walk grows by about 40 to 80 s, from
125 to 206 s to about 165 to 290 s, still below today's slowest job of about
320 s, so the time to a merge does not grow; each gate run uses about 2 to 4
more runner minutes. The inputs are the engine's job records of works 540 and
later. The corpus group keeps its parts, so decision
`slowest-gate-groups-run-in-parts-on-linux` is untouched. A raise of a walk's
time budget is the owner's.

**The program level.** The new checker's verdict is compared with the
overlay's target (`spec/next/README.md`) by the runner's full diagnostic
matcher, ordered diagnostics included; a difference fails. A run case is
compared on its source verdict before the switch, since lowering does not
change; its exit code is checked on the new path at C13, and nothing before
C13 claims a run behavior checked.

**The obligation level.**

- The key is `spec/next/README.md`'s obligation KEY: module source, function
  instance, node, role and ordinal, together DIAG-2's terminal-root identity,
  the role mapped through the rule map. The ordinal comes from the source's
  structure, so one side generating one obligation fewer does not shift the
  rest.
- Under one key the typed, normalized relations and their operands are
  compared; different relations fail, unless a ledger `obligations` pair names
  exactly that pair.
- For a rejected program the old checker emits, during its check, a record
  for the comparison only: each obligation it reached (key, relation,
  outcome), where it stopped (rule and span) and why. It does not depend on
  DIAG-2's retained package, is emitted on success and on failure, is no part
  of the checked program and grants no lowering. The wiring C item adds it.

| Record class | What fails |
| --- | --- |
| required source obligation, an author's `apart` included | when the target accepts: an obligation the old checker proved, whose role does not retire, is missing under its key in the new checker, has another relation, or is not proved; or a required obligation of the new checker's own is not proved. When the target rejects: the new checker reaches an obligation the old one proved and does not prove it, where that is not the target's rejection |
| a permission the implementation tries | the old checker granted it and the new one does not, with no ledger entry for it; an open or over-ceiling outcome by itself fails nothing |
| target-stage obligation (STOR-6) | not compared before C13, since lowering does not change before it |

- Each key is in one of three states: before the rejection point, not
  reached, or not yet supported. The last two are counted only.
- **Shortcuts.** The derivation compares its four outcomes with its shortcuts
  on and off.
- **Unsupported (the owner's choice).** A case the new checker stops on as
  unsupported is counted apart and fails nothing; at C13 the count must be
  zero, and the part is then an ordinary walk with pass and fail only. The
  report lists those cases. A case that goes back from supported to
  unsupported does not turn the gate red before C13; the report shows it, and
  this design does not claim the gate stops it.
- **Downstream.** The three downstream programs are compared in a manual
  workflow the C group adds before C13.

The wiring C item, the first that gives a new verdict, also writes into the
design tree:

- decision `acceptance-follows-numbered-rules`: before C13 the new checker runs
  beside the old one and is not the acceptance path;
- decision `conformance-cases-are-only-runnable`: the comparison counts the
  new checker's unsupported stops before C13. The reasons: the new checker is
  not the acceptance path; the existing walk still fails every manifest case
  on an unsupported stop of the compiler's own path, so no normative case is
  suspended; a comparison that failed on every case the new checker cannot
  yet judge would stay red from the first C item and could not be in the gate;
  and the count must be zero at C13, after which the part is the walk.

## The Lean model

The new model is a library `Whitefoot` in `proof/`, beside `WhitefootProof`,
which the switch deletes. One part per chapter, files
`proof/Whitefoot/<Part>.lean`:

| Part | Models |
| --- | --- |
| L1 | the machine and its interpreter (chapter 2); runs the run cases |
| L2 | lexical structure and grammar |
| L3 | types, the type property table, generics, constants |
| L4 | places, ownership, release, reference validity; the effect-cover lemma |
| L5 | each row of the operation table |
| L6 | calls, effect rows, recursion and tail calls, `propagate`, host execution events |
| L7 | the relation language |
| L8 | the state: STATE-1's meaning; fact sources, joins, loop headers |
| L9 | soundness of the one derivation and of each shortcut |
| L10 | certificates |
| L11 | invariants |
| L12 | concurrency: no race; a permission gives the sequential result |
| L13 | module composition and verdicts that read only interfaces |
| L14 | the three safety theorems, STOR-6's statement, and the check that every rule that can change a verdict or a run lies in L1 to L13 |

**Statements first.** The three safety theorems are written with their
quantifiers, their entry premises, the execution's inputs and the trusted
base as parameters:

- SAFE-1: for every accepted program, every input and every host whose
  histories meet appendix B, no execution reaches a stuck state; it may wait
  legally, run out of a resource, or end.
- SAFE-2: for every accepted program and every arrival at a point of an
  execution that overlaps no members (PAR-1, PAR-2), the facts the checker
  records at that point hold under that arrival's valuation (STATE-1).
- SAFE-3: for every accepted program, no execution has a data race (EXEC-4).

No data race is a statement of its own, SAFE-3, and is not folded into the
statement that under a permission the result equals the sequential
program's, with host effects ordered by HOST-1, which stands apart in L12.

**Small fragments, written before any proof.**

- L8, "a step stays covered by the symbolic state", with at least two
  instances: an arbitrary loop iteration, and the return of a recursive call.
- L12 in two statements, then joined to "under the same external inputs and
  HOST-1 the observable behavior is the same": under a permission by
  accesses, every pair of accesses that may conflict, at least one a write, is
  separated, and read/read overlap is allowed (PAR-1); under a reduction by
  values, recombining each accumulator cell keeps the sequential value
  (PAR-2). Three instances check them: a local write, a read/read overlap, and
  a reduction into one cell.
- The effect-cover lemma covers only the accesses projected to paths rooted
  at formal parameters; a function that touches only local storage may be
  `pure` (EFF-2).
- STOR-6 is not among the source machine's three theorems; its statement
  stands apart, in L14.

**The two tables.**

- The coverage list keeps today's line grammar (`proof/coverage.txt`: `rule`,
  `family`, `outside ID HASH reason`, `skip ID reason`, marks `-- spec ID
  HASH` in the model) and adds `pending ID Lk`, a rule not yet modeled, owned
  by part Lk. The new library's list names every family of the new
  specification from the first L item on, so every rule had a `rule`, `skip`
  or `pending Lk` entry while the model was written. The active list names one
  family, OP, and the other rules pass unlisted; the new list does not allow
  that. With every part written it takes only `rule` entries, and each line
  outside has its reason.
- Each statement is a `Prop` definition. It is proved when a theorem's type is
  exactly that statement, and open when it has its file under
  `proof/Whitefoot/open/`; `lake exe theorems` fails on a statement with
  neither or both. Every theorem uses only Lean's three standard axioms, so an
  open statement has no `sorry` placeholder.

**P14's check.** The top theorems instantiate this project's machine and
acceptance judgment, and every hypothesis inside them is proved.

L1 builds the statements' check, its `lake exe` target, the `StandardAxioms`
prefix for the new library and the `proof.yml` path change to `spec/next/**`,
a protected workflow. L1 delivers runnable fragments first; the full matrix of
run cases is checked once the L parts it needs exist.

## Milestones

```mermaid
graph LR
  A1[A1 baselines and the migration build's name] --> D[D1 to D3 downstream migration]
  C13[C13 verdicts switch] --> D
  D --> Z1[Z1 other work resumes<br/>models and statements complete]
  Z1 --> P14[P14 proofs complete, first release]
```

- Modeling follows 352 section 8: models may be completed between C13 and Z1,
  and at Z1 every model and statement is written. The proofs go on to P14,
  and the first release waits for P14.
- Z1's acceptance: the coverage list has no `pending` and no `skip` line, which
  the check refuses. A line of a rule that was `pending` may be `outside` only
  where it changes neither a verdict nor a run, with the reason beside it.
- The build downstreams migrate to between C13 and the first release gets a
  name of its own; A1 names it and changes the release flow before D1.
- A1 confirms the baselines by commits, tags and release assets that resolve,
  and records the research, downstream-migration and current baselines apart.
  The fallback tag is made by item 683 and does not exist yet. The three
  downstreams' pins are already in `.github/compiler-release-keep.txt`.
- E1 still lacks Snowghost's reference and the terms of the Rust and C++
  comparison, and delivers them first.
- The number of cases the switch must pass is derived from the chosen
  baseline's manifest.

## The runtime

There is one runtime. The switch changes verdicts, not lowering, so before it
a runtime change must serve the old language too.

- One shared object per atomic statement narrows what source may write; the
  runtime that serves several objects serves one. Its multi-object parts are
  removed after the switch.
- The snapshot export's runtime, library interface and tests are removed in
  the switch merge.
- C1a to C1c change the generating path; they merge before C13, so the switch
  does not change two things at once.

## Granularity

Item 446 measured from the engine's records how long one merge holds the
serial merge order: a median of 23.5 minutes, and 8.5 minutes on average over
the last nine works. So each item, when it merges, touches one chapter, one
family of cases or one module; the rule map and the ledger are split so that
each item edits only its own files; and the Lean group starts with one item
per part, split further only once the merge queue is measured to be the
bottleneck.

## The items

From 352 section 9, with B1 this item and C1 split by 451 section 5.

| Item | Depends on |
| --- | --- |
| S1 to S11 | B1 (S8's final text also on A2) |
| A1 baselines and the migration build's name | B1 |
| A2, E1 the structural ceiling and its experiment | B1 |
| C1a analysis phase of the IR | B1 |
| C1p one-value block parameters removed from today's lowering | none |
| C1b rewrite steps compared with today's lowering | C1a, C1p |
| C1c generation switched to the rewrite | C1b |
| C2 state | C1a |
| C3 derivation | C2, A2 |
| C4 fact sources | C2 |
| C5 relation language | B1 |
| C6 certificates, C7 invariants, C8 redundancy, C9 permission | C3 (C7 also C5) |
| C10 concurrency | B1 |
| C11 property table | S3's table |
| C12 diagnostics | C2 to C11 |
| C13 switch | C2 to C12, T1 to T8, every S chapter final |
| T1 to T8 | the S chapter drafts of their families; final with their C blocks |
| L1 to L14 | the S chapter drafts of their parts |
| D1 to D3 | C13 and A1 |
| Z1 | D1 to D3, and no `pending` coverage line |
| P14 | Z1 and every L part's proofs |

T1 is ENT, MSR, CALL and GIVE; T2 RANGE; T3 FN, INV, PRF and HOLD; T4 TYPE,
STOR, PROV, WIN, LIV and CONST; T5 OP and SET; T6 OWN, REF, EFF and ERR; T7
PAR, SHARE and WAIT; T8 GRAM, FORM, MOD, PROG, DIAG, PRE, SNAP and SCOPE. Each
T item writes `tests/conformance/next/ledger/tN.jsonl`.

A case belongs to the T item of the family of the first rule in its manifest
list. A case whose first rule is another family's, but which cites an id this
item changes, is listed for the item of its family in this item's research
record and written by that item only. A target the draft rules do not reach
today stays out of the ledger, because the ledger test judges every entry under
them: the item holds it as a ready ledger row in its research record, and
names the checker block whose merge moves it into the ledger (T6's is
`T6-LEDGER-ROWS.md`).

### What each item owes besides its code

| Item | Owes |
| --- | --- |
| A2, E1 | the definition of how a problem is formed and counted, and which ceiling is reported first; the measurements of `research/investigations/derivation-ceiling/DESIGN.md`, with every rejected kind's rewrite that passes; E1 first delivers Snowghost's reference and the Rust and C++ comparison terms |
| A1 | the baselines by resolvable commit, tag and release asset; the migration build's name and the change to the release flow, before D1 |
| R1 | snapshot export's form as an ordinary host function instance (research only) |
| the slice item | the case, the old rejection's rule and span, and the new verdict |
| C10 | one shared object per atomic statement in the new checker, from PR 523's code, with a map a field of a shared state |
| the wiring C item | the comparison of this design, its observation record, and the two decisions above |
| C13 | the overlay written into the manifest, with no owed case; the design tree brought to the new language, below; the repair of a `Bool` written alone, and for item 742 the changes to the manual and the safety claims, both in `MANUAL-AFTER-SWITCH.md` |
| L1 | the theorem check, the `pending` line, the new library's axioms prefix, and the `proof.yml` path change |
| S7 | chapter 10's hand-offs in `CHAPTER-10.md`: the exclusions' destinations, the collected items' examples for T2 and T3, the map's ambiguous ids by case kind for T2, T3 and C5, the grammar split and the construct table's cells for S2 |
| S8 | chapter 11's hand-offs in `CHAPTER-11.md`: the owner's answers and where each is written, 352 section 5's six examples traced to their rules, the collected items' examples for T1 to T3, the map's ambiguous ids by case kind, the certificate grammar for S2, the sources that use the retired step forms, and the repair C12 owes |

C13 makes these entries of the design tree true or removes them, when the code
it merges makes the change:

- it rewrites decisions `atomic-statement-names-its-targets`,
  `atomic-statement-is-a-waiting-call` and `unused-target-is-refused` for one
  shared object per atomic statement. Its grounds are the owner's item 111,
  whose reasons are that a statement over several targets rests on a premise
  known only at run time, that its objects are distinct, which the checker
  cannot see, and that Firn could not write its 16 databases in one state;
  PR 523; and 352's conclusion. The two reasons of the replaced line in
  `atomic-statement-names-its-targets` are answered by item 111's design:
  a map is a field of a shared state, and locks are taken per field and per
  entry, as its `--lock-ledger` tests hold, so unrelated state does not share
  a lock;
- it deletes the nine decisions of
  `design/decisions/library/system-interface/snapshot-export.md`, on the
  owner's words in 352 that snapshot export leaves the core and the appendix
  and that its form as an ordinary host function is research item R1;
- it deletes the five decisions of
  `design/decisions/language/contracts/held-observations.md`, on the owner's
  answer `held-contracts` in 352;
- it rewrites or deletes the range decisions the one derivation replaces,
  those of `design/decisions/compiler/checker/range-judgment.md` and
  `design/decisions/language/checks-and-proofs/range-facts.md`, such as
  `range-judgment-is-a-separate-post-pass`, `range-walk-depth-ceilings`,
  `range-problem-size-ceilings` and `some-arm-facts-survive-joins`;
- it rewrites, from chapter 8's operation table (item 461) and the answer to
  that item's question `interval-definition`, decisions
  `one-operation-fact-table`, `one-power-atom-per-amount`,
  `quotient-bound-as-affine-target`, `quotient-bound-unsigned-upper-only`,
  `runtime-divisor-quotient-facts`,
  `range-walk-reads-recorded-operand-intervals` and
  `range-walk-operation-relations`: operand intervals become OP-18's, read
  by the one derivation with no split; the power atom becomes the value of
  the `ishl` row at one and the amount; the quotient rewrite becomes a family
  of the unsigned division row's result facts; and no walk reads recorded
  intervals. It also rewrites decision `window-transfer-length-facts`, since
  the window rows give the exact lengths of both windows;
- it writes a decision for the host call model, HOST-3 in chapter 9: a host
  function is called by the ordinary call rules, reads and writes only through
  its arguments within its row, has an outcome that is an input of the
  execution constrained only by its contract and appendix B's histories, and
  returns handles that are ordinary owned values. Its rejected lines are the
  two options for snapshot export that 352 turned down: a type property cell
  with a built-in bound, and a capability that stands apart outside the safety
  guarantee;
- for chapter 10 (`CHAPTER-10.md`), it rewrites or removes the decisions the
  one relation language replaces: `readonly-subscripted-terms` (a read takes
  every subscript), `requirement-entry-projection` and
  `entry-requirements-give-affine-premises` (no projection),
  `return-relation-scalar-addend` and `affine-postcondition-sums-are-ordinary-terms`
  (either side of a relation is any affine expression, which also ends the
  rejected line of `window-transfer-length-facts` named above),
  `routed-variant-field-postconditions` (a route binds several fields, as
  352 section 6 drops "`when` binds one field"), `own-parameters-at-entry-value`
  (by the answer to `own-entry-value`), `widening-conversion-terms` (every
  integer is its mathematical value), `bool-guard-is-true` (its spelling
  now holds in all five places), `result-field-postconditions` (a read takes
  field steps in every place and a route binds several fields, so its
  rejected lines on loop-invariant field atoms and one field per route no
  longer hold), `explicit-invariant-binder` (its relation is any relation,
  not `left op right`) and `structural-proof-ceilings` (every relation has
  one ceiling of 4096 expression nodes, which also bounds its terms); and it
  records the owner's answers to item
  463's questions `i128-bound`, `own-entry-value` and
  `boolean-combination-spelling`.
- for chapter 11 (`CHAPTER-11.md`), it rewrites or removes the decisions
  that versions, the one derivation, its basis and the carried invariants
  replace, and records the owner's answers to item 450's join questions and
  item 464's questions:
  - facts kept by kills, supports and identities give way to versions
    (STATE-3) and joins (STATE-4): the decisions of
    `language/checks-and-proofs/join-relations.md`,
    `language/checks-and-proofs/proof-identity.md` and
    `language/checks-and-proofs/obligation-discharge/origin-transport.md`;
    the image, projection, join and exclusion decisions of
    `language/checks-and-proofs/automatic-facts.md`, such as
    `weakest-bound-outcome-joins`, `invariant-bounds-enter-l0`,
    `give-binds-like-let`, `return-reads-computed-value`,
    `finite-join-disequality-candidates` and `exclusion-fact-lifetime`;
    `call-writes-kill-overlapping-facts` in `language/effects.md` (a call's
    write gives a new version); and those of
    `compiler/checker/facts.md` and `compiler/checker/entailment.md`, which go
    with the old checker;
  - `pre-loop-facts-survive-exits`, `head-kill-without-facts` and
    `header-conclusions-leave-loop` in
    `language/checks-and-proofs/obligation-discharge/loop-fact-retention.md`
    stay true and are reworded from kills to header versions (STATE-5);
  - in `language/checks-and-proofs/range-facts.md`, beside the range
    decisions above, `fixed-range-derivation` (one derivation proves every
    obligation, DER-1) and `split-on-any-open-item` (a join's choice is
    probed and never split, the answer to `join-split`);
    `two-instantiation-rounds` stays true;
  - in `language/checks-and-proofs/certificate-fold.md`,
    `fold-matches-by-declaration` becomes a fold by value, its rejected line
    becoming a replaced one (the answer to `fold-by-value`), and
    `fold-handle-only-at-fold` is deleted, since no handle is left;
    `certificate-steps-share-context` in
    `language/checks-and-proofs/obligation-discharge.md` stays true: each
    step is derived in the entering state and only the target enters the
    state (PRF-1);
  - `redundant-certificate-rejected` in `language/checks-and-proofs.md` and
    `decided-conditions-rejected` in
    `language/checks-and-proofs/redundant-tests.md` judge redundancy by the
    basis (DER-3; the answers to `redundancy-basis` and
    `certificate-redundancy-basis`), and in the same file
    `contradictory-state-test-admitted` admits a condition whose entering
    state the basis finds contradictory (OP-5), not one that only the full
    derivation finds contradictory (the answers to `forced-cases` and
    `redundancy-basis`);
  - a decision for the three certificate step forms and the retired ones
    (the answer to `certificate-step-forms`), and one for naming a type
    invariant as `use NAME(value, ...)` (the answer to `type-invariant-use`);
  - in `language/checks-and-proofs.md`, `payload-invariant-positions` and
    `invariants-through-enum-payloads` give way to the carried set (INV-2,
    the answer to `invariant-positions`), whose decision also records item
    499's answer to `nominal-repeat`: a path stops before a part whose type
    is a nominal type already on it, compared by type instance (INV-2's
    third bullet, finite by FN-6), so `Option<Span>` and
    `Option<Option<Span>>` are two types and the inner `Span` carries its
    invariant; its rejected line is comparing by declaration, under which
    the inner value of `Option<Option<Span>>` or `Pair<Pair<Span>>` would
    carry no invariant and its writer would restate it in `requires`;
    `struct-type-invariants` reaches the carried parts; in
    `language/checks-and-proofs/range-facts.md`, `range-type-invariants`
    reaches them too, and
    `generic-range-clause-instances` covers the invariants of a type with
    type parameters (the answer to `generic-type-invariants`);
  - `bounded-range-facts` in `language/checks-and-proofs.md` says range facts
    are proved by the one derivation (DER-1), not by a separate range
    judgment;
- for one shared object per atomic statement with a map an ordinary value
  (`ONE-OBJECT.md`), and for the permission by accesses and values, it does
  with these entries what the table says;
- it rewrites or deletes each entry that speaks of the draft beside the active
  rules, as the second table says.

| Decision | At C13 |
| --- | --- |
| `concurrent-hash-map-is-only-a-shared-state` | rewritten: `ConcurrentHashMap<V>` is an ordinary owned value that `map_new` makes and that stands where the type property table places it [TYPE-12]; the first line becomes a `replaced` line |
| `statement-names-map-parts-by-target` | rewritten: a statement names one object and reaches its maps' entries by paths from its one binding [SHARE-2, OP-4]; naming parts by targets becomes a `replaced` line |
| `whole-target-map-is-indexable` | rewritten: any place that is a map is indexable by a key and by a key set [OP-4]; there is no whole target |
| `positions-separate-entries-of-one-selection` | still true; the words on two specifications go |
| `read-only-statements-share-an-entry` | rewritten without targets: a statement that reaches a map through one key it cannot change, and only reads there, holds that entry beside other such statements, which SHARE-3 leaves to the implementation |
| `statement-owns-the-whole-target-states`, `shared-read-is-a-read-only-handle` | still true, with "target" reworded to the one object [SHARE-2, SHARE-3] |
| `guards-observe-cancel-state`, `cancel-handles-are-droppable-structs`, `cancel-fire-is-a-waiting-transition` | still true by appendix B as it stands; item 1823 may change them |
| `cancellation-state-is-one-ordinary-shared-unit` | still true |
| `guards-and-overlap-exclude-decision-cells` | still true: a guard reaches no `DecisionCell` (question `guard_cell` of item 1800, option 1), and a member whose call reaches a one-word cell has no permission [PAR-1] |
| `each-shared-object-is-one-lock-unit` | rewritten to its draft half: each map at a struct field path of the state is a lock unit, and all the rest is one |
| `atomic-locks-follow-type-then-identity-order` | rewritten to its draft half: units are taken in field order, an entry's alone only where no path changes or ends its key; order by type and identity goes, since a statement has one object |
| `lazy-type-groups-keep-a-taken-word` | rewritten for units: a lazily taken unit keeps its taken state in one naturally aligned word (`unit_setup` in `compiler/src/lowering/rewrite/expand/atomic.rs` gives each its word) |
| `the-lock-ledger-reports-when-groups-are-taken` | rewritten to its draft half: units in place of groups |
| `a-key-set-hold-locks-cells-in-tag-order` | still true, within one map: the runtime locks a hold's keys so (`compiler/src/backend/concurrent_map.h`) |
| `a-map-swap-exchanges-entries-in-place` | rewritten to its draft half: every write or in-place update of a value with maps at struct field paths exchanges their entries |
| `atomic-targets-checked-per-partition`, `atomic-roots-keep-one-substitution`, `unresolved-const-expressions-may-be-equal` | deleted: one statement has one object, so no two targets can alias; the third serves the atomic root judgment alone, by its own first line |
| `loop-elements-follow-one-affine-map` | rewritten: a counted loop may overlap when the derivation proves any two iterations' accesses disjoint, whatever the form of their places [PAR-1, PAR-2] |
| `loops-reduce-into-indexed-cells` | rewritten: a cell accumulates by the values written to it, through any row with an accumulation identity or by a mark [PAR-4] |
| `apart-certificates-prove-scatter` | rewritten: the certificate is an obligation of the one derivation [PAR-3], not of a range judgment |
| `variants-belong-to-their-enum` | still true, and its first sentence then holds of the prelude's enums too [TYPE-6] |

| Decision | At C13 |
| --- | --- |
| `the-redesign-is-drafted-beside-the-active-specification`, `the-ledger-holds-only-targets-the-draft-reaches`, `a-reached-target-keeps-its-entry-beside-a-ready-line`, `draft-shared-state-rules-run-beside-the-active-ones`, `new-derivation-runs-beside-the-active-checker` | deleted with the draft, the ledger and the side-by-side checkers they describe |
| `ledger-pairs-only-permission-regressions` | deleted: there is no ledger |
| `acceptance-follows-numbered-rules`, `invariant-rejections-carry-payloads`, `new-permission-reports-only-in-tests`, `fast-checks-never-run-a-whole-walk`, `conformance-cases-are-only-runnable`, `manual-states-only-what-the-current-compiler-checks` | rewritten: the words on the draft, its tests and its ledger go, and what stands is what the one checker does |
| `python-checks-spec-document-integrity`, `linked-bodies-share-the-callable-abi`, `each-rule-states-one-judgment`, `each-rejecting-rule-states-its-stage`, `one-node-rejections-cite-the-first-defined-rule`, `relation-subscripts-are-rejected-at-rel-6`, `a-rule-lists-its-rejection-conditions` | still true, of the specification and the compiler's lock choice, without "redesigned" or "draft" |
| `generic-certificate-judged-once`, `inactive-steps-state-nothing`, `declared-operations-owe-their-requirements`, `contract-truth-is-written-with-is`, `different-roots-do-not-overlap`, `a-reference-variable-is-a-root-in-overlap`, `unchanged-places-survive-row-calls`, `table-calls-give-their-rows-values`, `carried-invariants-are-limited-by-their-ways`, `map-entries-carry-no-invariant`, `supplied-callables-promise-no-invariants`, `range-clauses-judged-at-symbolic-instances`, `expansion-limit-grows-with-written-code`, `join-state-forms-read-only-unconditional-comparisons`, `join-choices-are-probed-never-split`, `near-values-only-grow`, `computed-truth-values-are-tried-like-written-ones`, `construct-rows-run-on-the-lean-machine`, `l3-layout-reports-keep-the-whole-cycle`, `range-references-carry-element-invariants`, `constructions-hold-what-they-are-given` | still true, without the words "in the draft", "the draft's" and "under the draft's rules"; `range-clauses-judged-at-symbolic-instances` and `expansion-limit-grows-with-written-code` lose what they say of the active rules |
| `readonly-subscripted-terms`, `postcondition-places-at-returns`, `unchanged-by-whole-selection-read`, `loop-carried-location-summaries`, `loop-reference-places-computed-in-the-state`, `pure-licence-covers-only-repeatable-calls`, `map-reserve-release-writes-the-meter`, `a-whole-hold-counts-its-own-entries`, `a-map-with-one-user-is-written-without-key-records`, `a-map-clear-releases-values-after-the-hold` | rewritten to the half they give the draft; the active half becomes a `replaced` line where the two differ by choice |
| the entries of `design/decisions/compiler/checker/` that say "beside the active checker", "the new checker" or "the new derivation" | reworded for the one checker; those of `facts.md` and `entailment.md` go with the old one, as the list above says |
| `draft-only-obligations-come-from-one-table` | deleted: the switch gives each such obligation its record and drops the table, as its first line says |
| `build-derives-the-draft-type-property-table` | rewritten: the build script derives the table from the active specification's two files, from which it takes the identity and the grammar |
| `tighten-literals-then-rational`, `caller-expands-unchanged-lazily` | rewritten to the draft's half, the theory step [DER-1] and the new derivation's defining no read; the active half becomes a `replaced` line |
| `a-length-zero-array-still-closes-a-type-cycle` | rewritten to the draft's half: a type that contains itself through an array is refused at every constant length [TYPE-2]; what it says of the active rules goes |
| `a-map-reserve-release-never-waits` | rewritten: "a draft statement's direct call" becomes any statement's direct call |
| `redundant-deletion-is-library-code-until-the-switch` | rewritten: the request is one a user can reach, once the one checker reports redundant source |
| `accesses-are-judged-where-both-are-made`, `the-host-layer-is-modeled-once`, `syntax-attribution-is-outside-the-lean-model`, `draft-lines-before-a-rule-form-a-lead-block`, `machine-records-what-ownership-reads`, `header-summary-naming-a-dead-local-invalidates`, `open-lean-statements-have-files-of-their-own`, `lean-proofs-use-merged-results-as-they-are` | still true, of the specification and its one Lean model, without "the draft's" or `spec/next/` |
| `soundness-proof-is-checked-in-the-same-work`, `lean-models-and-fixtures-share-a-precompiled-library` | rewritten: one specification and one model |
| `references-are-compared-on-one-graph-of-places`, `relation-values-are-shared`, `over-ceiling-goal-moves-its-computation-out`, `separation-repairs-only-for-refuted-pairs` | still true, with "the new checker" or "the new derivation" reworded for the one checker |
| `manual-reserved-word-table-follows-the-active-specification` | still true: the table then lists the words the new active specification reserves |

The first table's rows come from the draft's text and the draft lowering. The
second is from a search of `design/decisions/` for "the draft", "active rules",
"active specification", "active checker", "active judgment", `spec/next/`, "new checker", "new derivation",
"the switch" and "redesigned" in first lines; the
switch repeats it, since later works add entries.
