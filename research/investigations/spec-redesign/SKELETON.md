# The skeleton of the redesigned specification and checker

This is item 456 (B1): the interfaces between the four groups that build the
redesigned language at the same time, the specification (S), the checker (C),
the conformance verdicts (T) and the Lean model (L). It is a design, approved
by the owner before it merged; nothing here is an implemented capability
unless it says so. Its sources are the conclusion of item 352 (the redesign of
the whole specification, version 177 with the owner's answers) and the
conclusion of item 451 (the value form is built once, version 55). Section
numbers below such as "352 section 6" point into those conclusions, which the
wf-agents engine keeps.

What this merge makes concrete is in the repository, not restated here:

- `spec/next/kernel-spec.md` and `spec/next/kernel-appendix.md`: the 13
  chapters and appendices A to C, each with the paragraph naming the concepts
  it owns, the seven concept definitions as rules, and the header rows of the
  construct, operation and type property tables.
- `spec/next/rules/*.tsv`: the disposition of each of the 152 active rules and
  the ids reserved for new rules.
- `spec/next/README.md`: the fixed rule form, the formats of the rule map and
  of the verdict ledger, the overlay of the ledger on the manifest, and who
  edits which file.
- `.github/check-spec-next.py`, run by `make static`: the check of all of it.

## Chapters and the items that write them

| Item | Chapters | Map files |
| --- | --- | --- |
| S1 | 1 scope, trusted base and safety statement; 2 execution model | `01.tsv`, `02.tsv` |
| S2 | 3 lexical structure; 4 grammar and the construct table; 5 modules | `03.tsv` to `05.tsv` |
| S3 | 6 types and the type property table | `06.tsv` |
| S4 | 7 places, ownership and references | `07.tsv` |
| S5 | 8 operations and the operation table | `08.tsv` |
| S6 | 9 functions, calls, effects and the host call model | `09.tsv` |
| S7 | 10 relations and contracts | `10.tsv` |
| S8 | 11 proof | `11.tsv` |
| S9 | 12 concurrency and overlap permission | `12.tsv` |
| S10 | 13 rejections, diagnostics and checked compilation | `13.tsv` |
| S11 | appendices A, B and C | `A.tsv` to `C.tsv` |

`retired.tsv` rows name the item whose text makes the retired rule
unnecessary. An S item may add `new` rows to its own files; the check holds
that no id is reserved twice and that no reserved id is an id that retires.

Two ids differ from a reading of 352 section 4 that takes old numbers along.
The host call model is the new rule `HOST-2` in chapter 9: today's `HOST-1`
states that host effects are ordered only through shared state, a fact of
overlapped execution that `PAR-1` cites, and it keeps its number in chapter
12. The access definition is `EXEC-3` in chapter 2, one of the machine's five
definitions; chapter 7 keeps the one overlap relation `OWN-7`, which `EXEC-3`
cites.

## The checker's blocks and their interfaces

New code goes in `compiler/src/semantic/kernel/`, one module per block. The
type and ownership checking of today is used as it is; the switch (C13)
deletes the entailment, the range judgment and the old permission derivation.

| Block | Module | Owns |
| --- | --- | --- |
| C1 value form | `compiler/src/ir.rs` | the analysis phase of the one IR (C1a, C1p, C1b, C1c below) |
| C2 state | `kernel/state` | the table from places to values along the analysis phase |
| C3 derivation | `kernel/derive` | the one derivation, its three ceilings, the interval of a value, the shortcuts |
| C4 fact sources | `kernel/sources` | facts from operation table rows, type ranges, branch conditions, `match`, measures and contracts |
| C5 relation language | `kernel/relation` | forming the five places a relation is written |
| C6 certificates | `kernel/certificate` | `use` steps, products, range fact instances, `apart` |
| C7 invariants | `kernel/invariant` | loop, local and type invariants |
| C8 redundancy | `kernel/redundancy` | OP-5, PRF-1 and EFF-2 judged by the one derivation; the deletion command |
| C9 permission | `kernel/permission` | overlap permission by accesses and by values |
| C10 concurrency | runtime and checker | one shared object per atomic statement |
| C11 property table | `kernel/property` | the type property table read in place of type-name branches |
| C12 diagnostics | `kernel` | rejection payloads and repairs of the new rules |
| C13 switch | | the one merge that makes the new specification and checker active |

```mermaid
graph LR
  K[type and ownership checking<br/>checked tree] --> V[C1 value form<br/>analysis phase]
  V --> S[C2 state]
  F[C4 fact sources] --> S
  R[C5 relations] --> P
  S --> P[problem]
  P --> D[C3 derivation]
  D --> O[obligation records]
  O --> X[C6 to C9]
```

### C1: the value form

The value form is the analysis phase of the one IR, adopted unchanged from
451 sections 4.2 to 4.4. Its parts: a root (a binding of the call, the referent
of a reference or range parameter, the state of an atomic statement's shared
object, a `const` or frozen value, a one-word cell); a place (a root and steps,
never an address in this phase); a definition (one result of one instruction,
or a block parameter, with its checked type and source node); a value (a class
of definitions, equal by three rules that need no proof: one pure operation on
the same operand values, one read of the same content on the same path, a
block parameter all of whose predecessors pass one value); the content a root
holds at a point; instructions, each one row of the construct table; blocks;
and regions, the statement tree. The validator holds 451 section 4.3's six
invariants. The checker reads only the analysis phase.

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
// C2. The state reads the analysis phase and gives two things.
fn content(&self, point: Point, place: PlaceId) -> ValueId;
fn facts(&self, point: Point) -> &[Fact];
// C3. A problem is facts about values and one goal relation.
struct Problem { facts: Vec<Fact>, goal: Relation, atoms: Vec<Atom> }
enum Outcome { Proved, Refuted, Open, Ceiling(Which) }
fn derive(problem: &Problem) -> Outcome;
// C4. A fact source emits facts on values at one instruction.
fn facts_at(instruction: InstId) -> Vec<Fact>;
// An obligation record is (rule, site, relation), as every obligation is one
// checker record today (decision every-obligation-is-a-checker-record).
struct Obligation { rule: RuleId, site: InstId, relation: Relation }
```

At a function's entry, C2 holds content for a reference parameter's referent
only on the paths its effect row and contracts read (451 section 4.7). Two
reference parameters may name disjoint parts of one object, so an unwritten
`a` does not show that all of `a`'s referent is unchanged. Chapter 11 owns this
as a concept of the state; S8 writes its rule.

A fact is about values, never about a place's name. A write gives the written
root a new content and removes from the table every place that may overlap
it (OWN-7); a call does the same for each place its substituted effect row
writes, then adds its postcondition as facts relating the arguments' values,
the result and the new contents. The derivation answers only proved, refuted,
open, or over a named ceiling.

## The side-by-side comparison

Before the switch the old checker is the acceptance path, and the manifest is
its verdict on every case, enforced by the existing conformance walk on every
gate run. The comparison therefore runs only the new checker:

- The harness calls the new checker's entry directly; the driver's acceptance
  path stays the old one.
- The target of each case is the overlay of `spec/next/README.md`: the
  manifest with the ledger laid over it.
- The new verdict's kind, rule and span must equal the target. A verdict that
  differs fails the part. A run case is compared on its check verdict, since
  lowering does not change before the switch.
- A case the new checker stops on as unsupported is counted and does not fail
  the part. The count must be zero at C13 (owner question
  `unsupported-in-compare`, its recommended option).
- An obligation the old fast steps prove and the one derivation cannot makes
  an accepted case or downstream program rejected, so it shows as a
  difference. This is the owner's criterion that the one derivation proves
  everything today's fast steps prove.
- The three downstream programs are compared in a manual workflow the C group
  adds before C13.
- At C13 the overlay is written into the manifest and the part becomes the
  conformance walk, with pass and fail only. Nothing is built for the
  comparison alone.

The part is a separate part of the gate's corpus group (owner question
`compare-in-ci`, its recommended option). The gate's matrix comes from
`make check-parts` (`.github/gate-matrix.sh`), and corpus parts are parsed by
`.github/shard-tests.pl`, so the C item that wires the part extends that
script, `CHECK_SHARDS_corpus` in the root `Makefile` and
`.github/time-budgets.txt`, and no workflow.

That C item, the first that gives a new verdict, also writes into the design
tree:

- decision `acceptance-follows-numbered-rules`: before C13 the new checker runs
  beside the old one and is not the acceptance path;
- decision `conformance-cases-are-only-runnable`: the comparison part counts
  the new checker's unsupported stops before C13. The reasons: the new checker
  is not the acceptance path; the existing walk still fails every manifest case
  on an unsupported stop of the compiler's own path, so no normative case is
  suspended; a part that failed on every case the new checker cannot yet judge
  could not be in the gate at all; and the count must be zero at C13, after
  which the part is the walk;
- decision `slowest-gate-groups-run-in-parts-on-linux`: the corpus group runs
  as six parts on Linux.

### Its cost

An estimate, to be measured when the part is wired (its job time over three
runs). Inputs, from the engine's job records of works 540 and later: unit
shards 195 to 321 s, corpus receipts 240 to 287 s, corpus rest 185 to 224 s,
conformance walks 125 to 206 s, static 111 to 134 s. The corpus test build,
which the part repeats, takes 75 to 135 s
(`research/investigations/test-economy/time-budgets.md`). The part is that
build plus one pass of the new checker over the cases, about 200 to 300 s,
under today's slowest job of about 320 s, so the time to a merge does not
grow. It adds about 3 to 5 runner minutes, about a tenth, to each gate run.

## The Lean model

The new model is a library `Whitefoot` in `proof/`, beside `WhitefootProof`,
which the switch deletes. One part per chapter, files
`proof/Whitefoot/<Part>.lean`:

| Part | Models |
| --- | --- |
| L1 | the machine and its interpreter (chapter 2); runs the run cases |
| L2 | lexical structure and grammar |
| L3 | types, the type property table, generics, constants |
| L4 | places, ownership, release, reference validity |
| L5 | each row of the operation table |
| L6 | calls, effect rows, recursion and tail calls, `propagate`, the host call model |
| L7 | the relation language |
| L8 | the state: a place in the table holds that value; fact sources, joins, loop headers |
| L9 | soundness of the one derivation |
| L10 | certificates |
| L11 | invariants |
| L12 | concurrency: no race; a permission gives the sequential result |
| L13 | module composition and verdicts that read only interfaces |
| L14 | the three safety theorems, and the check that every rule that can change a verdict or a run lies in L1 to L13 |

The coverage list keeps today's line grammar (`proof/coverage.txt`: `rule`,
`family`, `outside ID HASH reason`, `skip ID reason`, marks `-- spec ID HASH`
in the model) and adds one line form allowed only before the switch:
`pending ID Lk`, a rule not yet modeled, owned by part Lk.

The theorem table `proof/Whitefoot/theorems.txt` has one line per statement:
`STATEMENT PART proved THEOREM` or `STATEMENT PART open`. Each statement is a
`Prop` definition; a `proved` theorem's type is exactly that statement; every
theorem uses only Lean's three standard axioms, so an open statement has no
`sorry` placeholder. At the switch the coverage list has no `pending` line and
every statement is written; the proofs continue after it (the owner's answer
in 352). L1 builds the table's check, its `lake exe` target, the
`StandardAxioms` prefix for the new library and the `proof.yml` path change to
`spec/next/**`, a protected workflow.

## The runtime

There is one runtime. The switch changes verdicts, not lowering, so before it
a runtime change must serve the old language too.

- One shared object per atomic statement narrows what source may write; the
  runtime that serves several objects serves one. Its multi-object parts are
  removed after the switch.
- The snapshot export's runtime, library interface and tests are removed in
  the switch merge (352 section 10).
- C1a to C1c change the generating path; they should merge before C13, so the
  switch does not change two things at once.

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
| C13 switch | C2 to C12, T1 to T8, every S chapter final, the L coverage list |
| T1 to T8 | the S chapter drafts of their families; final with their C blocks |
| L1 to L14 | the S chapter drafts of their parts |
| D1 to D5, Z1 | after C13, as 352 section 9 lists them |

T1 is ENT, MSR, CALL and GIVE; T2 RANGE; T3 FN, INV, PRF and HOLD; T4 TYPE,
STOR, PROV, WIN, LIV and CONST; T5 OP and SET; T6 OWN, REF, EFF and ERR; T7
PAR, SHARE and WAIT; T8 GRAM, FORM, MOD, PROG, DIAG, PRE, SNAP and SCOPE. Each
T item writes `tests/conformance/next/ledger/tN.jsonl`.
