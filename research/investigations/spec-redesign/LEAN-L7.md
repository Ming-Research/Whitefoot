# Part L7 of the Lean model: the relation language of chapter 10

Item 495 (L7) models chapter 10 of `spec/next/kernel-spec.md`, relations and
contracts: REL-1 to REL-6 and MSR-3, 82 counted lines, in five files of the
library `Whitefoot` (`proof/Whitefoot/RelSetting.lean`, `Relation.lean`,
`RelMeaning.lean`, `Contract.lean` and `RelStatements.lean`). This note
records how the part meets the other parts, the readings it makes
where the text leaves a choice, what its checks on the conformance fragment
cover, and how large it came out. Item 509 corrected the model and the
statements where its research found a statement false (see "Corrections
before the proofs" below); item 795 proves the part's statements other than
the two substitution statements, which item 794 proves; and the note serves
the parts that fill its interface. It is a design
record and a measurement on the day it names; it is deleted with `spec/next/`
at the switch (C13).

## How the part meets the other parts

A relation reads values and places as part L1's machine holds them: a field
or a payload is a part of an `Owned` aggregate, a variant is its tag, a
subscript selects a part through TYPE-12's slot map, and a referent selection
follows the place a `Held.ref` root holds into the store at entry or at the
point. A read is defined exactly where those steps reach a value, so
`DefinedReadIsMachineRead` states that a defined read is one the machine
makes with no stuck step.

Everything else chapter 10 reads is defined by other chapters, which no part
modeled when this work began. The owner chose, in this work, to collect it in
one interface that each later part instantiates rather than wait for those
parts (decision `lean-parts-read-unmodeled-chapters-through-an-interface`).
The interface has two halves: `RelSetting`, what the types, ownership, the
operation table, the constants and the invariants a type carries give every
relation, and `PlaceCtx`, what chapter 9 gives the one place a relation is
written at. Parts L3 and L13 merged before this one; the hand-offs below say
where their definitions meet the interface.

| Field | What it is | Rule | Part that fills it |
| --- | --- | --- | --- |
| `RelSetting.Ty`, `sameTy`, `named`, `int`, `isInteger` | types, a written type name after substitution, the integer types | TYPE-1, FN-2 | L3, L6 |
| `isEquality` | the equality types | OP-16 | L3 |
| `variants`, `field`, `payloadField` | declaration order of variants and fields, and their types | TYPE-12 | L3 |
| `accessible` | whether a field is accessible where the relation is written | MOD-5 | L13 |
| `referent`, `element`, `slot`, `hasMeasure`, `measure` | referent and element types, the slot map, the measures | TYPE-7, TYPE-12 | L3, L4 |
| `History`, `refValid` | the execution so far, and whether the reference a root holds is valid on it | REF-2 | L4 |
| `rowType`, `rowTotal`, `rowQuery`, `rowValue` | an operation row's result type, whether its domain is total, whether it is a domain query, its value | OP-17 | L5 |
| `constant` | a named const's or an integer const generic's type, and the integer it folds to where its type is an integer; a named const's value, of any type, is read at its place `Root.constant` in the store | CONST-2, MSR-6 | L3 |
| `Carried`, `carries` | the invariants a type carries, which REL-3's type invariant row owes at a function boundary, in the carried set's order | INV-2 | L11 |
| `PlaceCtx.params`, `results`, `routeFields` | parameters and results with their types after substitution | FN-1, FN-2 | L6 |
| `written` | the reference parameters whose declared row writes the referent | EFF-1 | L6 |
| `consts`, `defines` | the consts in scope and the block's definitions | CONST-2, REL-3 | L3, L6 |
| `binder`, `declAdmits` | a type invariant's binder, and whether its type admits invariants | MOD-6 | L3, L13 |
| `live`, `counted` | the bindings live at a header or an invariant, a counted loop's binder | LIV-1, FN-11 | L4, L6 |
| `supplied` | whether the build supplies the definition | SCOPE-3 | L14 |
| `Derivation` | a state, whether an obligation is derived in it, and the frames it describes | DER-1, STATE-1 | L8, L9 |

Validity is a fact about the reference a root holds, kept by the history of
the execution, and not a function of the target place and the store: REF-2
establishes it where the reference is formed, ends it at a write of a proper
prefix, and keeps it across a write of the contents.

### Hand-offs

- **Part L2.** `Relation.lean` holds the tree each production of REL-1
  yields, marked by the production's lines; which token sequences derive it
  is chapter 4's grammar, which L2 recognizes over the same productions. L2
  merged second and wrote the map from its node to this tree,
  `Whitefoot/RelRead.lean`; L7's checks on the conformance fragment now run
  on L2's front end and rows (below).
- **Part L4 and item 492.** Item 492 adds to L1 a form of reference that
  records its base and the selected elements in order, and two events, a reference bound
  to a root and bindings leaving scope. The new reference form meets L7 at
  its referent selection: `stepDeref` in `RelMeaning.lean` reads every
  reference through L4's `derefStep` (`Interface/Deref.lean`), and a range
  reference's referent is the cursor `through`, which only a subscript
  (`stepIndex`) and its `len` (`Cursor.measure`) read, through the recorded
  elements. The events define `History` and `refValid`, which L7 only reads,
  so they need no change to L7; `RelSetting.withOwnership` puts L4's into a
  setting, and `PlaceCtx.atNode` gives a header or local invariant its live
  roots and counted binder from L4's analysis (both in
  `Interface/Relations.lean`). 492's change to what a release walks does not
  meet L7.
- **Part L6 and const generics.** `constant`'s key is a bare spelling for
  the whole setting, while a const generic's value belongs to one function
  instance: a caller and a callee whose const generics are both spelled `N`,
  at different values, would give one spelling two values in the one setting
  the call statements use. The part that gives function instances (L6, with
  FN-2 and MSR-6 once the draft writes them) resolves const-generic names per
  instance before they reach a setting, or gives their values with the
  instance through `PlaceCtx`.
- **Part L13 and accessibility.** L13 merged first. Its `mod5Field`
  (`Whitefoot/Modules/Resolution.lean`) decides a field selection's
  accessibility from the program, the module the selection is written in
  and the declaration that owns the field. `RelSetting.accessible` takes a
  type and a field name, so its instance gives `mod5Field`'s answer for the
  module the relation is written in, with each type's owning declaration
  from L3: a setting is then one module's, or the field moves to
  `PlaceCtx`, which is per place. Either is a change of the interface layer
  alone. L3 has since merged: its `Ty.named d` names a declaration by a
  `DeclId`, whose program form carries no module, while `mod5Field` takes
  L13's `DeclRef`, which does, so that setting maps one to the other.
- **Part L3.** L3 merged first, with chapter 6's types, property table,
  value equality and const items over an `Inventory` of declarations.
  - L7 takes two definitions now. A relation's `==` is L3's `eqValue`
    (OP-16), so the library has one value equality. A formation failure's
    stage is L13's `Modules.Stage`, DIAG-4's stages; L3 keeps a `Stage` of
    its own with two of them.
  - The setting built from L3 is built at an inventory, the bound context of
    the instance's type parameters and the consts' values. It takes `Ty`,
    with `Ty.beq` for `sameTy` and `Ty.int` for `int` and `isInteger`;
    `decideEq` for `isEquality`; the declaration's variants in order for
    `variants`; the index and substituted type of a field among its
    declaration's or variant's fields for `field` and `payloadField`, the
    order in which `HasType` gives a value's parts; `elementType` for
    `element`; `measureNamed` for `hasMeasure`; and `evalConsts`'s type and
    value for `constant`, the folded integer being an `Owned.int` value's.
    `named` resolves a written name (TYPE-6, L13) before L3's `Ty.subst`.
  - `slot` and `measure` read a measure's value in a value. L3 gives a
    measure only as its row's cell, `slotOf` only from the `head` and `cap`
    values, and an `Array<T, N>`'s length as its const argument
    (`constCapacityOf`). `MeasureCell.read` (`ChapterSetting.lean`) reads a
    runtime-sized value's measure from the word its layout keeps it in.
  - L3's prelude declares `Bool`'s variants `True` then `False`, as
    appendix A does, and L1's machine gives `true` the tag 1 (`Owned.bool`).
    `Decl.variantsByTag` lists a declaration's variants by their tags, `False`
    first for `Bool`, so a setting built from L3 agrees with the machine
    (`ChapterInput.truth_variants`).
  - `ChapterInput.relSetting` is that setting
    ([LEAN-L8/1880.md](LEAN-L8/1880.md)). It compares types and reference
    modes exactly (`MT.same`).
- **Part L5.** L7 merged first, so L5 (item 493) filled the four operation
  fields in `OpTable.lean`: `opRowType`, `opRowTotal`, `opRowQuery` and
  `opRowValue`. `rowValue` now takes the operands'
  types beside their values: a relation reads an integer as its value alone
  (`Val.int`), and a row's value at a fixed-width type needs that type, so
  `evalVal` passes `typesOf` of the arguments. L5's result facts are relations
  of this language, read by `evalRel` in `factSetting` (`OpMeaning.lean`),
  whose `hasMeasure` and `measure` read a window's `len`, `cap` and `head`
  through a window layout (`OpLayout.lean`); the machine's is L4's
  (`WindowLayout.machine`, after `Layout` in `Value.lean`).

## Readings the model makes

Where the text leaves a choice, the model takes a reading, stated in the doc
comment of the definition that makes it.

- **A bound variable and an affine expression have an integer type, and no
  rule reads which.** A range clause's bound variable takes `int 64 true`,
  and a sum, difference or product takes its left side's type (`typeOf`).
  REL-2 reads only that both sides are integers.
- **A read with no step is defined** (`Term.definedIn`). REL-4 states
  definedness through subscripts, payload selections and referent
  selections, so a root, a bound variable or a constant alone owes nothing.
- **`P unchanged` of a measure compares the measure's two values, and of a
  place the two values whole** (`evalRel`). MSR-3 compares "the version P
  selects at the exit with the version the same selection held at entry";
  for a place the model compares the two value trees, tags, handles and
  vacant parts included, which is the strongest reading and the one an
  `unchanged` of a type with no value equality needs. An integer in the
  trees compares by its mathematical value, whatever its width and
  signedness, as a relation reads every integer (REL-2; `Owned.same`).
- **A parameter is read at its entry value at every place**, header and
  local invariants included, as MSR-3's first sentence states without naming
  a place. REL-3's rows for a loop header invariant and a local invariant
  read "the header's current values" and "the current values" of the live
  bindings, which differ from the entry values only for a parameter set
  before the header or the invariant; whether a parameter passed by value may
  be set is SET-1's, which the draft does not state yet. The place table
  (`PlaceKind.row`) gives the live parameters at a header and at an
  invariant a root kind of their own, read at entry, and `PlaceKind.storeOf`
  gives each root's store from the row, which the monitor of `Runs.lean`
  uses.
- **The infix `defined` row's type argument is its left operand's type**
  (`evalRel`, `Rel.domAtom?`), the type both operands of such a row share.
- **A range whose ends are not defined does not hold** (`holdsFrom`): its
  reads are owed by REL-4 outside the clause, so an instance is never judged
  over an undefined range.
- **A binding derives each of the formal's postconditions only from the
  actual's postconditions that hold at the same exits** (`bindingOwed`).
  REL-6 says "from the actual's postconditions"; an unrouted postcondition
  of the formal, owed at every exit, is derived from the actual's unrouted
  ones, and a routed one from its variant, the actual's unrouted ones and
  the actual's routed ones of that variant, each read through the result
  binder, the actual's named by the formal's (`Ensures.atResult`). A
  promise about one exit does not stand for one about another.
- **An error exit is an exit whose returned value holds the error variant**
  (`ExitInfo.propagated`), which is how REL-6's route of the error variant
  is selected there, by the same rule as any routed postcondition.
- **A subscript under the entry former is a value of its own, read at the
  version its own spelling selects** (`Term.normAt`, `readAt`). MSR-3 puts
  the read the former encloses, and so each of its prefixes, at the entry
  version, and says that a subscript inside the former is "a value of its
  own, read at the version its own spelling selects", as `unchanged` reads
  "each subscript read as written": in `entry(buf^[cur^.pos])` the subscript `cur^.pos` is read at the exit,
  and `entry(buf^[entry(cur)^.pos])` reads it at entry. REL-3's
  postcondition row proves the domain of every read of a postcondition in
  the selected exit's state (`owedAtExit`), a read at the entry version
  included, so a subscript under the former may read a result binder or a
  referent at the exit, and a guard before the return bounds it. The body's
  entry owes the requirements' reads alone (`owedAtEntry`).
- **The 4096-node bound holds for each relation** (`statedFailure`). REL-2
  bounds a relation and counts "each end of a range, each guard and each
  conclusion of a range clause" on its own, so a definition that doubles at
  each step cannot pass the bound as an end of a range.
- **A variant atom of an operation table row tests the row's result**
  (`variantOperand`). A read's variant is the tag of what the read reads; of a
  row such as `fge(v, 0.0_f64)`, it is the tag of the row's Result value at
  the operands' values, with the variants of its result type. A domain query
  row is no value (`termFailure`), so it is no such operand.
- **A clause's reads are owed in the order they are formed, each after its
  prefixes and its subscripts' reads, left to right** (`Term.formedReads`).
  REL-6 orders clauses and their sites, and REL-4 takes the reads of one
  relation "from left to right, each after the reads of its prefixes and then
  of its subscripts"; with this order the first definedness not derived is
  the innermost, as a referent selection before the subscript below it.

## Corrections before the proofs

Item 509 found three statements false as first written: `InstanceIsSubstitution`,
`OwedInstancesHold` and `FormalBindingRefines`. Each section of
`proof/Fixtures/RelationCounterexamples.lean` holds one instance whose
hypotheses held and whose conclusion did not. Each section now checks what
the corrected model or statement gives on its instance, and the `proof` check
of a commit with those checks and without the corrections fails on them. No
correction changes the specification. Each instance lies outside what
formation produces, or outside what the parts that fill the interface give:

- **Two substitution statements require a setting in which no integer value
  has a measure** (`RelSetting.IntsHaveNoMeasure`; sections 1 and 2). A
  relation reads an integer as its mathematical value (REL-2), so a root
  holding an 8-bit 0 and a read giving a 16-bit 0 met the hypotheses. A
  setting whose measure read an integer's width then told them apart. TYPE-12
  gives measures only to types with parts, so the part that builds the setting
  proves the hypothesis once.
- **A range clause's bound variable starts no read** (`readAt`; sections 7
  and 8). `readAt` of a name looked only at the roots, so a step from a bound
  variable read a root of the same name. A substitution, which renames bound
  variables apart, then changed a relation's meaning. A bound variable is an
  integer, which no place holds (REL-3), and TYPE-6 forbids the shadowing in a
  formed program.
- **`unchanged` compares integers by value** (`Owned.same`; section 3).
  `KeepsUnwritten` gives the integer a kept read has at entry and at the
  point, and the bit width compared beside it made a kept `unchanged` false.
  A place keeps one type, so the two readings differ only on stores no
  execution makes.
- **A binding judges a kept postcondition on its goal** (`bindingOwed`;
  section 4). The written body was judged, while the goal reads each route's
  field binder through the result, so a written read of a binder was taken
  for a read the actual leaves unwritten. The entry former names only a
  written reference parameter (REL-5 condition 2), so in a formed contract no
  field binder is under it, and the two judgments agree.
- **An entry former inside an entry former is one former** (`evalVal`;
  section 5). `Term.normAt` collapsed `entry(entry(P.len))` and evaluation
  did not, so a kept equality had no truth value. The grammar gives no nested
  former (`pbase`, chapter 4).
- **A binding keeps an `unchanged` only of a read of a referent**
  (`bindingOwed`; section 6). REL-5 condition 2 forms `unchanged` only of
  such a read. An `unchanged` of a bare const name was kept, while its place
  may be missing from the store at the point.

## What the checks on the conformance fragment cover

`lake exe runs` judges the formation of every relation that an accept or run
case of the older fragment writes and, during each run, evaluates each owed
instance with part L7's meaning where REL-3's place table owes it. The
walk of part L2's rows (`resumeAtWith` in `Whitefoot/Rows.lean`) reports
the loop headers and invariant statements a transfer passes, none of which
takes a step, and the monitor runs the case on the same rows with each point
carrying them (`sourceRowWith`), so that each step tells it what is owed.
Each relation is read off the case's derivation tree by `RelRead.lean`, and
its place's types come from the tree (`Fixtures/FragmentRelations.lean`).
`Fixtures/RelRead.lean` holds that reading to L7's tree written by hand for
each form REL-1 derives, which the monitor cannot: a reading that weakens a
relation leaves every instance true.
The measurement below was made when this part merged, with the older model's
parser and the provisional rows over its syntax tree, which part L2's front
end and rows have since replaced.

Measured on 2026-12-07 at commit bdb0d6766, in this work's temporary proof
workflow: the 40 accept and run cases of the fragment that write a relation
write 120, and every one is formed. During the runs, the monitor evaluated
69 of them at least once, 3,333,431 instances in all, and every instance it
evaluated held with its owed reads defined.

| Place | Written and formed | Evaluated at least once | Instances evaluated |
| --- | --- | --- | --- |
| requirement | 76 | 41 | 53 |
| postcondition | 22 | 19 | 23 |
| loop header invariant | 13 | 8 | 3,333,354 |
| invariant statement | 9 | 1 | 1 |

By its program, nearly all the header instances are one case's:
`inv1-pos-break-free-inner-continue-outer` never ends, so the check runs it
for the 10,000,000 steps it allows an accept case, and each round of its
outer loop takes three steps and owes the outer header once (10,000,000 / 3
is 3,333,333). On the same runner, `lake exe runs` took 16.5 s, and main's,
which has no monitor, 11.6 s; the stage's budget is 25 s.

Measured again on 2026-12-07 at commit cdf7c2834, a fault commit of item 490
that prints these counts as the stage's problems (fast run 47945479194),
after the monitor moved onto part L2's front end and rows: every count above
is the same, place by place, and the same 51 relations are never evaluated.
The run covered 47 run and 44 accept cases, the 44th
`form7-pos-integer-type-bounds`, which writes no relation. `lake exe runs` took
14.0 s of its 25 s budget, 12.9 s of it in
`inv1-pos-break-free-inner-continue-outer`.

Each of the other 51 is written in a function that the case's `main` does
not reach, so no run makes an instance of it:

| Case | Function | Relations never evaluated |
| --- | --- | --- |
| `ent3-pos-s4-both-sided-displaced-requirement` | `pick` | requires 0 to 5 |
| `ent3-pos-s4-commuted-displaced-requirement` | `pick` | requires 0 to 5 |
| `ent3-pos-s4-displaced-requirement-chain` | `pick` | requires 0 to 5 |
| `ent3-pos-s4-subtracted-requirement` | `pick` | requires 0 to 5 |
| `ent3-pos-s7-division-rows` | `at_most`, `below`, `within` | requires 0; requires 0; requires 0 and 1 |
| `ent4-pos-offset-join` | `probe` | invariant statement `tightened` |
| `ent4-pos-offset-late-bound` | `probe` | invariant statement `tightened` |
| `ent4-pos-offset-loop` | `probe` | loop header invariant `bounded` |
| `ent5-pos-header-temporarily-false` | `probe` | loop header invariant `bounded` |
| `ent5-pos-quotient-alias-after-set` | `alias_before_set` | ensures 0 |
| `fn9-pos-direct-set-receiver` | `choose`, `relay` | ensures 0 of each |
| `inv1-pos-grouping-node-count` | `check` | invariant statement `zero` |
| `inv1-pos-l0-equality` | `probe`, `same` | loop header invariant `tied`; requires 0 |
| `inv1-pos-l0-join` | `probe` | requires 0; invariant statements `left`, `right`, `tightened` |
| `inv1-pos-l0-local` | `probe` | requires 0; invariant statements `bounded`, `tightened` |
| `inv1-pos-l0-two-term` | `probe` | requires 0; loop header invariant `bounded` |
| `inv1-pos-sequential-guarded-steps` | `sum_paced` | loop header invariant `paced` |
| `op5-pos-redundant-uninhabited` | `choose` | requires 0 |
| `v033-pos-uninhabited-contract` | `impossible` | requires 0 and 1 |

The one invariant statement evaluated is `op2-pos-runtime-division-aliases`'s.
No case reaches a postcondition that reads a parameter its function sets, so
the run cannot tell a parameter read at entry from one read at the exit; the
monitor's own probe, `entryProbe` in `Runs.lean`, is such a program.

This check catches a meaning that makes a true instance false. A meaning
that makes a false instance true is caught by the probes of
`Fixtures/Relations.lean`: each comparison at its boundary in both truth
values, each other atom and truth row true and false, each REL-5 condition
failing once with its stage, the chapter's examples, and REL-6's order.

## Density

Measured on 2026-12-07 over the part as this work's head has it, counted as
LEAN-L1.md counts: a Lean line is neither blank nor only comment, doc
comments included in the comments, and a specification line is a counted line
of a block as `Coverage.lean` cuts it. The same count gives 886 for the
library at eb2fa8316, LEAN-L1.md's figure.

| Quantity | Value |
| --- | --- |
| Lean lines of part L7 (`RelSetting`, `Relation`, `RelMeaning`, `Contract`, `RelStatements`) | 1,421 |
| counted lines of chapter 10 (7 rules) | 82, of which 5 are `Rejection: none.` |
| Lean lines per counted line of chapter 10 | 17.3 (18.5 per line that states behavior) |
| Lean lines per rule of chapter 10 | 203 |
| statements of part L7 | 9, none proved, 75 lines in `RelStatements.lean` |
| fixture and tool lines added beside the library (`Fixtures/Relations.lean`, `Fixtures/RelationCorners.lean`, `Fixtures/OldRelations.lean`, and what `Runs.lean` and `Fixtures/OldFragment.lean` gained) | 1,024 |

Chapter 10 is denser per rule than chapter 2 (89 Lean lines per rule)
because its seven rules are long: REL-1 alone carries 21 grammar lines and
REL-3 a table of five places. Per counted line it falls between chapter 2's
17.4 and the older model's definitions, about 8.
