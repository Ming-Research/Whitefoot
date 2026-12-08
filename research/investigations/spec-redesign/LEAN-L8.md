# Part L8 of the Lean model: the checker's state

Item 496 (L8) models the state of chapter 11 of `spec/next/kernel-spec.md`:
STATE-1, STATE-3, STATE-6, STATE-2, STATE-4 and STATE-5, and CALL-6, which
`proof/Whitefoot/coverage.txt` gives to this part. The part is seven files
of the library `Whitefoot`: `StateSetting.lean`, `State.lean`,
`StateSources.lean`, `StateJoin.lean`, `StateCall.lean`, `StateCode.lean` and
`StateStatements.lean`. Its fixtures are `proof/Fixtures/States.lean`,
`SourceStates.lean` and `IntervalTheory.lean`, and `proof/Runs.lean` decides
STATE-1 during the runs of the fragment's cases on part L2's construct-table
rows. This note records how
the part meets the other parts, the readings it makes where the text leaves
a choice, and what its checks cover. It serves the item that proves the
part's statements and the parts that fill its setting. It is a design
record; it is deleted with `spec/next/` at the switch (C13).

## How the part meets the other parts

### The setting

`StateSetting` extends part L7's `RelSetting`, so a fact is an L7 relation
and its truth is `evalRel`, L7's meaning. The fields it adds are what the
state reads from other chapters beyond the relation language:

| Field | What it is | Rule | Part that fills it |
| --- | --- | --- | --- |
| `truth` | the prelude's `Bool`, the type of a truth value | appendix A | L13 |
| `typed` | whether a value is a value of a type | TYPE-12 | L3 |
| `range` | an integer type's least and greatest value | TYPE-12 | L3 |
| `rowCmp` | the comparison a comparison row states of its operands | OP-17 | L5 |
| `rowTruth` | the truth row a row is | OP-17 | L5 |
| `rowFacts` | a row's result facts at its operands | OP-17 | L5 |
| `apply` | a row's Result value at machine operands its Domain admits | OP-17 | L5 |
| `measureFacts` | what a measure's Measures cell states in every state | TYPE-12 | L3 |
| `constBounds` | the least and greatest integer a constant's read may select | CONST-2 | L3 |
| `rowPaths` | the paths at or below a reference parameter's referent its effect row names | EFF-1 | L6 |
| `rowWrites` | the entries a function's effect row writes | EFF-1 | L6 |
| `component` | the functions of a function's call-graph component | CALL-6 | L6 |
| `carriedClause` | an invariant a type carries, as a clause over its binder | INV-2 | L11 |
| `theoryContra` | DER-1's theory step over a list of relations | DER-1 | L9 |
| `theorySup` | the least `c` for which the theory step refutes `F >= c + 1`, stated by `TheorySup` | DER-1 | L9 |

L11 is now on main: `Lifted.stated` gives a lifted invariant's clause over
its part, which is what `carriedClause` is for a setting built by
`CarryInputs.setting`. That filling, and each other row, is done where a
setting is built from the parts' own definitions; until then every L8
statement quantifies over all settings.

`StateLaws` (`StateCode.lean`) is what L8 takes from those parts as
premises: the theory step is sound and `theorySup` its least bound (L9); a
row's result facts hold of its Result value (L5); a value of a type lies in
its range and holds one of its variants, and a measure's facts hold of what
it measures (L3); a carried invariant holds of every value of its type
(L11).

### The derivation

L7's `Derivation` has three fields. L8 fills two of them in
`stateDerivation σ derives`: `State` is L8's `State σ`, and `models` is
`Models`, STATE-1's meaning of a state for an L7 frame. `derives` stays a
parameter, which part L9 gives once the map `toProblem` from an L8 state and
an L7 obligation to an L9 `Problem` exists, with the normalization from L7's
relations to L9's literals (`LEAN-L9.md`, "What the other parts hand to this
one"). Every place where STATE-5, CALL-6 or the local invariant row asks
whether a state is contradictory or an obligation is derived asks
`derives`; `contradictoryIn derives st` is `derives st .falsum`. No second
derivation interface is defined. STATE-4 asks no derivation: it leaves out
an input at whose end the basis decides `1 <= 0` [DER-3], which
`basisContradictory` reads as the setting's theory step on the input's facts
with no condition, the type ranges among them, and it bounds its forms by
the theory step's suprema (`theorySup`).

### Hand-offs

- **Parts L2 and L5: the symbolic code.** The construct table's rows (part
  L2, `Whitefoot/Rows.lean`) are programs that go on from the values they
  read, so L8 does not read them. `SymCode` gives how each point's state
  arises (`Into`: an entry, a step with its acts, a join, a header, a call's
  continuation, a local invariant), and `statesOf` computes every point's
  state from it. `Describes` states that a symbolic code is faithful to the
  machine: every arrival of every execution is a `SymRun`. No statement of
  L8 takes it, and `StateLaws` has no field for it. The construct table's
  parts give only its steps: each machine row taken from an arrival is its
  symbolic step's acts. L2 gives the rows but no `SymCode` over its
  `Source`. Until a part gives one, `Fixtures/SourceStates.lean` stands in
  for it in the runs: a `SymCode` over L2's `Source` whose edges are those
  `sourceRowWith` takes, with the provisional rows of `Provisional.lean` for
  L5's. The part that gives the library's symbolic code over L2's `Source`,
  with L5's operation rows, and proves its steps faithful to the rows (the
  construct table's half of `Describes`) replaces it; no item covers that
  part yet.
- **SAFE-2's assembly (L14 by the skeleton): `Describes` and the contract
  premises.** A `SymRun`'s entry takes the callee's requirements as holding
  (`EntryArrival`) and its continuation the callee's postconditions
  (`PostconditionsAtReturn`), so `Describes` also says that they hold at
  every real entry and return. The assembly concludes it by induction on the
  execution, from the construct table's steps, `StepStaysCovered` at the
  earlier arrivals, and, for the two premises:
  - the written requirements at an entry: part L7's `OwedInstancesHold`
    (second conjunct), from the call's `owedAtCall` derived in the caller's
    state;
  - the invariants REL-3 gives as requirements at an entry and as
    postconditions at a return: nothing yet. `owedAtCall` and `owedAtExit`
    owe the written clauses alone (the instance `InvariantAtExit` of
    `Fixtures/StateCounterexamples.lean`), so until part L7's owed lists
    hold REL-3's type invariant row these two premises have no provider;
  - the postconditions at a return from a function whose body the program
    gives: L8's `ExitDerivedGivesReturn`, from `owedAtExit` derived at the
    exit in the exit's view (`exitView`: the result binder reads the
    returned value and each parameter its version at entry, as REL-3 reads
    a postcondition), a routed postcondition in that view on its route
    (`State.onRoute`, which `routeState` also uses). For a callee of the
    caller's component this is CALL-6's induction hypothesis;
  - the postconditions of a function whose definition the build supplies:
    none. Its exits owe nothing (`owedAtExit` is `[]`), so they are the
    trusted base's.
- **Part L9: the problem of an obligation.** `toProblem` and the
  normalization are not written by this item.
- **Part L6: effect rows and the component.** `rowPaths`, `rowWrites` and
  `component` are read as given.

## Readings the model makes

- **Every root.** `CoversUnder` asks every root the state gives a version to
  hold that version's content, not only the roots a relation names. This is
  the "position holds the value" half of STATE-1.
- **Facts name values.** A clause is written over the state's values by
  `Stated.toValues`: each name a point reads becomes the value of its root's
  version. A write therefore removes no fact (STATE-3), and `P unchanged`
  becomes the equality of the two values it reads, at the exit and at entry.
- **A whole-root write.** A write of a value to a whole root gives the
  version whose content is that value, as a binding does; a write of a path
  gives `Ver.write old path w`, read by STATE-3's cases.
- **Known paths.** STATE-6 records, for each reference parameter's referent,
  the paths its effect row and relations name (`known`). The valuation
  gives the referent's entry content whole, so evaluation reads every path
  of it; `known` only bounds which reads the entry state names.
- **Literal values.** `State.termOf` gives an integer literal value as the
  literal, so a fact over it reads the constant.
- **A bounded binding.** `join` takes a binding of an integer or truth type
  as a bounded place where its remaining inputs pass different versions,
  and STATE-4 says different values. Two inputs that pass one value through
  two versions give the model a place, whose bounds name the joined value,
  and the rule none. This is read from `join`, with no instance built;
  `State.oneValue`, STATE-3's test that two values are one, is read by no
  transfer and no statement of the part.
- **Contradiction.** STATE-1's "a state with no arrival" is read through the
  derivation: a state `derives` finds contradictory. `ContradictoryHasNoArrival`
  is proved from `DerivationSound` alone.
- **CALL-6's stage.** `RejectionCall6` carries `stage := .semantic`, as L7's
  `Rejection6` does, under the marks of CALL-6's stage line and `Rejection:`
  line.

## The statements

`StateStatements.lean` states 13 closed `Prop`s, listed in `theorems.txt`
with part L8: `ContradictoryHasNoArrival` (proved), and
`UninhabitedBodyDerivesAll`, `WriteKeepsCovered`, `EntryCovered`,
`SourceFactsHold`, `LocalInvariantHolds`, `JoinKeepsCovered`,
`JoinBoundsHold`, `HeaderCoversEveryIteration`, `CallContinuationCovered`,
`ExitDerivedGivesReturn`, `StepStaysCovered` and
`Call6RejectsContradictoryRoute` (open). The skeleton's two instances of a
step staying covered are `HeaderCoversEveryIteration`, over the inductive
`HeaderArrival` of every iteration, and `CallContinuationCovered`, whose
postcondition premise is the induction hypothesis on the order in which a
component's calls return.

Their premises on the derivation, statement by statement:
- `DerivationSound` for `stateDerivation σ derives`:
  `ContradictoryHasNoArrival`, `LocalInvariantHolds`,
  `HeaderCoversEveryIteration` and `StepStaysCovered` (these two also that
  the header's obligations are derived, `headerRejection … = none` and
  `HeadersAccepted`), and `ExitDerivedGivesReturn` (also that each
  obligation of `owedAtExit c ex false variantOf` is derived in the state
  `exitState` gives it).
- `JoinKeepsCovered` and `JoinBoundsHold`: none, the join asking only the
  theory step, which `StateLaws` makes sound. Both take that the input's
  state holds the fork's facts and carried forms, and that the forms it
  carries hold (`CarriedHold`), since a state form's bound reads the fact or
  carried form it comes from; `JoinBoundsHold` also takes that the basis
  does not leave the input taken out, and concludes that the forms the join
  carries hold as well as its bounds.
- `UninhabitedBodyDerivesAll`, `Call6RejectsContradictoryRoute`,
  `WriteKeepsCovered`, `SourceFactsHold`: none; the first two hold for every
  `derives`.
- `EntryCovered`, `CallContinuationCovered`: the requirements in the entry
  frame and the postconditions in the return frame, as holding. Their
  obligations are derived in other states, the caller's at the call and the
  callee's at its exits, and the hand-offs above name what gives each.

`ExitDerivedGivesReturn` takes what a real exit gives: the exit's state
covers the arrival at the exit, the valuation keeps the activation's entry
(`EntryKept`: each parameter's entry version holds what the entry store
holds at its place), and the frame of the return is that exit's
(`ExitReturnFrame`: the function's parameters at their entry values, the
result binder at the returned value). Its conclusion is the frame between
the activation's entry store and its store at the exit; carrying it to the
caller's stores before and after the call, which differ only in the
callee's own bindings, is the assembly's. The exit's view, not the exit's
state, is where the obligations are derived: the exit's state names no
result binder, and a parameter the body set reads its new version there,
while a postcondition reads it at entry (the probe `ExitView`).

## The statements as first written

Item 510, which proves the part's statements, first checked each of the
twelve open ones against the model. `proof/Fixtures/StateCounterexamples.lean`
holds 26 instances, each a section whose `#guard`s check the decidable
hypotheses of one statement and that its conclusion fails under the
valuations the arrival leaves open; a comment in each section gives the
remaining hypotheses and why no other valuation helps. The `proof` check
built 25 of them on run 48030078836 (commit b57f81248) and `EmptyJoin`, with
every other section, on run 48041870704 (commit 8034a7a16). An earlier run,
48026243815 (commit 22fbbd115), failed at one guard of the section
`JoinedReferent`, which checked the state before a write against the arrival
after it; the section now has an arrival of its own.

Eleven of the twelve statements do not hold as first written. No instance
shows a defect in a rule of `spec/next/`: each lies in what the model or a
statement leaves unsaid, or in a law the model takes from another part.

| Statement | Instances | What they show |
| --- | --- | --- |
| `UninhabitedBodyDerivesAll` | `DanglingName`, `ContradictoryInputs`, `EmptyJoin` | A fact over a name that is no value has no truth value, so the state is contradictory until a step makes a value of that name. Two contradictory inputs that name two values by one name join to a state that is not. Every input of no inputs is contradictory, and the join of none is the fork, whatever it is. |
| `WriteKeepsCovered` | `AliasWrite`, `SharedPlace` | `ActTaken` reads the written value's name as written and the transfer reads it through `canon`. Nothing holds apart the places of two roots. |
| `EntryCovered` | `Referent` | `EntryArrival` does not ask that a reference parameter's referent holds a value. |
| `SourceFactsHold` | `IllTypedRead`, `TakenVersion`, `BranchRow`, `ConstantRoot`, `DeclaredOver`, `BranchOnOther` | Nothing says that a content is a value of its type, that the names an act makes are new, that a comparison row's value is its comparison's truth, that the store holds a constant at its root's place, that a new binding's place is apart from the other roots', or that a branch's condition has the truth type. |
| `JoinKeepsCovered` | `MixedJoin`, `UntakenValue`, `UnreadForm` | Inputs may name two values by one name. A bound may name a value that only a branch not taken makes, which has no content. `StateLaws.theory_sound` lets a theory step bound a form that no frame reads. |
| `JoinBoundsHold` | `ForeignBound` | The conclusion asks every fact whose source is a join to hold, a bound of another input's nested join among them, whatever its condition. |
| `HeaderCoversEveryIteration` | `Summary`, `Binder`, `OuterChoice` | The statement takes the header's summaries and its next-header inputs as given: a summary need not name the path the root holds, an input need not be a step from the header, and a later arrival need not keep the inputs the joins before the loop took. |
| `CallContinuationCovered` | `ResultRange`, `RoutedElsewhere` | The result's entry of the return frame has any type and value. A routed postcondition enters as a disjunction, which has no truth value where the result holds another variant, and the conclusion does not name the valuation that gives the result its returned value. |
| `ExitDerivedGivesReturn` | `RouteNumber` | `variantOf` may give a route no variant number, and then nothing is owed for a postcondition the conclusion still asks. |
| `StepStaysCovered` | `Order` | A code's order may leave out a point that has a symbolic run. It also inherits each instance above through `SymRun`. |
| `LocalInvariantHolds` | none | No instance refutes it. |
| `Call6RejectsContradictoryRoute` | none | It holds as written, by reading: `call6Rejection` is a `findSome?` whose witness is the conclusion. |

Three instances concern what several statements take:

- **`BareFrame`.** `Models` asks of a frame only that each root it has holds
  its version's content, so a frame with no root is one the state describes.
  A relation over a name has no value there, so `DerivationSound` for
  `stateDerivation` refuses every derivation that derives a relation over a
  name, the stand-in among them. `LocalInvariantHolds`,
  `HeaderCoversEveryIteration`, `ExitDerivedGivesReturn` and
  `StepStaysCovered` take that premise, so as written they say nothing of a
  real derivation.
- **`CarriedLaw`.** `StateLaws.carried` asks that a carried clause holds of
  every value of every type. `Pair { lo: 5, hi: 3 }` is a value of `Pair`
  and does not meet `w.lo <= w.hi`. The six statements that take `StateLaws`
  say nothing of a setting with such a type. INV-2's invariants are
  requirements and postconditions, which the caller and the exit owe.
- **`JoinedReferent`.** The read of a version along no path gives a content
  only where the version holds an owned value, so the read of a joined
  reference root has none, and no symbolic run reads a reference after a
  join. A call through such a reference adds its postcondition over the
  callee's parameter name, which is no value of the caller's state.

Three more instances are of another kind: each shows a bound that STATE-4
names and the model's join does not record, so `JoinBoundsHold` would be
proved of less than the rule states. The `proof` check built the first two
on run 48038699366 (commit 7b7494dd9) and the third on run 48041870704.

- **`LiteralBound`.** The join puts an input's value in a form by its name,
  so of a literal the theory step is given only its type's range. Two inputs
  write 7 and 3 to `x`: the model records `u64`'s greatest value as the
  joined value's bound, where STATE-4's supremum is 7, and the stand-in
  derivation does not derive `x <= 7` after the join.
- **`MeasurePlace`.** The join looks for the measures an input reads only
  under a binding whose value is an integer or a truth value, which has no
  measure (`RelSetting.IntsHaveNoParts`), so no measure is a bounded place.
  Two inputs write arrays of two and of three elements to `xs` and read
  `len`: the join makes no value for the joined `len` and records no bound.
- **`MeasureOfPart`.** The join looks only at the measures read of a root's
  whole value. Two inputs write arrays of two and of three elements to
  `rows[0]` and read `rows[0].len`, the measure of a read of the root's
  version along a path: no place is formed, whatever the binding's type.

One instance shows the converse, a bound the model's join records and
STATE-4 does not (run 48044784234, commit fdae461bc).

- **`PartlyReadMeasure`.** The fork reads `xs.len` as `len0` and holds
  `i + len0 <= 10`. One input writes `xs` and reads no `len`; the other
  writes `xs`, reads its `len` and writes `i`. STATE-4 counts the measure a
  bounded place, since some input reads it, and a state form has the joined
  value in place of `x0` for every bounded place, so the fact's one state
  form is over the joined `i` and the joined `len`. The input that reads no
  `len` holds no fact of it, so it has no supremum of that form and the rule
  records no bound from the fact. The model forms no place for the measure,
  its state form keeps `len0`, each input has a supremum, and the join
  records `i + len0 <= 10` over the joined `i` and the length `xs` had at
  the fork, as a bound that gives a state form at a later join. The bound is
  true at every arrival, so no statement of the part fails by it; the
  model's state after the join holds a fact that the rule's does not. A
  measure place formed only where every remaining input reads the measure
  gives the same join on this instance, since it too forms no place here.

Two instances decide the form of a correction (run 48041870704).

- **`UnreadOperand`.** A step's transfer keeps what the step reads
  unchecked: a branch on a name that is no value adds a fact over it, and a
  row applied to such names adds a value that reads them. A statement that a
  transfer keeps a state well formed therefore takes that the step reads
  values of the state, beside the freshness of what it makes.
- **`InvariantAtExit`.** `owedAtExit` and `owedAtCall` (part L7) owe the
  written postconditions and requirements alone, while REL-3's type
  invariant row owes each carried invariant after them, at the call for a
  parameter and at the exit for a result. A contract with no written
  postcondition and a result of the type `Pair` owes nothing at an exit, so
  nothing in the model derives `ordered` of the returned value.

What the instances ask of the model, which item 510 makes before any proof:

1. **What a state describes.** `Models` asks that the frame's roots are the
   names the state reads, each with its version's content and type, and that
   the frame's stores hold the roots' contents; an exit's view reads only the
   parameters and the result binder (`BareFrame`, REL-3).
2. **A content is a value of its type.** `Covers` asks that each root holds
   a value of its version's type, and `ActTaken` that each value an act
   makes is a value of its type (`IllTypedRead`, `ResultRange`). A value
   that only a branch not taken makes keeps no content, and no fact with no
   condition names it: a join's supremum of an input takes that input's
   facts with no condition, as STATE-4 says, and not, beside them, the type
   range of every value the form names, which the model as first written
   added (`UntakenValue`).
3. **What a step is given.** `ActTaken` reads a written value through
   `canon`, asks that each value an act makes is a value of its type and
   that a branch's condition has the truth type, and asks of a write, a
   binding and a call's return that the place written overlaps no other
   root's place, which the ownership rules give (parts L4 and L6);
   `SourceFactsHold` takes the freshness of the names an act makes
   (`AliasWrite`, `SharedPlace`, `DeclaredOver`, `TakenVersion`,
   `BranchOnOther`). An act, a header and a call read only values of the
   state they are applied to, and a row's result facts and a measure's facts
   name only the operands and the result (L5, L3) (`UnreadOperand`).
4. **Facts name values.** A state is well formed when its nodes' names are
   distinct and each fact reads only values of the state, and each statement
   over a state takes that; a clause one of whose reads the state has no
   value for adds no fact (`DanglingName`, `JoinedReferent`); the read of a
   whole version is its content, a reference included.
5. **A join's inputs.** A join has an input; its inputs extend the fork and
   name one value, one fact, one join and one alias by one name;
   `JoinBoundsHold` concludes of the bounds the join records (`MixedJoin`,
   `ContradictoryInputs`, `ForeignBound`, `EmptyJoin`).
6. **The laws.** `StateLaws` gains that a recorded supremum holds in every
   frame where the facts it was computed from hold (L9), that a comparison,
   truth or query row's value is the truth of what it states and the truth
   type's variants are the machine's truth values (L5, L13), that a part of
   a value of a type is a value of the part's type (L3), and that a
   constant's value lies in its bounds (L3); it loses
   `carried`, which `EntryArrival` and `PostconditionsAtReturn` take as
   holding with the other requirements and postconditions (`UnreadForm`,
   `BranchRow`, `CarriedLaw`).
7. **The entry, the call and the exit.** `EntryArrival` asks that each
   referent holds a value of its type and that the store holds each
   constant; a call's result entry has the call's result type and a value of
   it, a routed postcondition is true where the result holds another variant,
   and the conclusion names the valuation that gives the result its value;
   `variantOf` numbers every route of the contract (`Referent`,
   `ConstantRoot`, `ResultRange`, `RoutedElsewhere`, `RouteNumber`). The
   invariants REL-3 gives as requirements and as postconditions are premises
   apart from the written ones: `EntryArrival` and a call's return take them
   as holding, and `ExitDerivedGivesReturn` concludes of the written
   postconditions only, since an exit owes nothing else (`InvariantAtExit`).
8. **The header.** A header arrival's summaries name the path each reference
   root holds (L4's `HeaderSummaryCovers`), a next-header arrival is the
   previous one's binder plus one below the upper endpoint, and it keeps the
   inputs that the joins the entering state names took (`Summary`, `Binder`,
   `OuterChoice`).
9. **The code.** `StepStaysCovered` takes that the code's order lists every
   point after the points its state is computed from (`Order`).
10. **The join's bounds.** An input's value enters a form as the term a fact
    reads it by (`State.termOf`, a literal as its constant). A measure is a
    bounded place where some remaining input names that measure of its read
    of a joined root's version along one path, the whole value among them,
    whatever the binding's type, as STATE-4 says. Where every remaining
    input names it, the join makes the place's joined value and bounds it
    (`LiteralBound`, `MeasurePlace`, `MeasureOfPart`). Where some remaining
    input does not, the join makes no joined value for it, and a fact of the
    fork that names the measure's value at the fork gives no state form
    (`PartlyReadMeasure`).

    The second case records what the rule records. Every candidate form of
    such a place, and every state form of a fork fact that names its `x0`,
    names its joined value. The model takes a value to be one a state names,
    as it takes `x0` where the fork names it, and an input that names no
    value of the measure holds no fact of it, STATE-2's measure and type
    rows entering at the read; so that input has no supremum of a form that
    names the joined value, and the rule records no bound of the place and
    none from such a fact. No joined value is made because nothing gives it
    a content at an arrival that took an input which did not read the
    measure: the part may not exist there (a subscript out of range, another
    variant), and a measure's type facts enter with no condition. In the
    first case the joined measure has a value at every arrival because the
    input taken read it.

### The value of a branch not taken

The join's supremum as first modeled gave the theory step, beside the
input's facts, the type range of every value the form names. STATE-4 takes
"that input's facts connected to F's values", and a value's type fact is a
fact of the input under the condition of the branch that read the value
(STATE-2), so with no case split the rule gives no bound from the range of
a value that another branch made. An experiment took the extra ranges out
of `inputSup` (commit 74f46b785, taken back by 7b7494dd9): the join of
`UntakenValue` then records its other bounds, none over `n`, and covers the
arrival, and every other guard, the theorem table and the runs of the
`proof` check pass with nothing else changed (run 48038691544).

The other correction tried on paper, a valuation that gives every value a
content in its type's range so that the extra ranges hold, cannot be kept at
a join: a value of an input not taken may have a content, a literal for one,
and nothing in a state says that content is a value of the node's type.

DER-1's problem does take the range of each value's type beside the facts.
That adds nothing false where each type's range has a value; it belongs to
the proof that part L9's derivation is sound for `Models`, which is not part
L8's.

### Where each conjunct comes from

Asking of each statement which premise, law or lemma gives each conjunct of
`Covers` for the state it concludes of found the correction above and the
following, each read from the definitions with no instance built yet. Item
510 builds each instance before it adds the premise, and writes the whole
table, one row to a statement, into this record.

- The inputs of a join give each common root one type: the joined version
  takes the first remaining input's, and the store holds what the input
  taken left (`join`).
- No input of a join names the join: a run's arrival at the join differs
  from its arrival at the input's end in what the join took (`SymRun.join`),
  so the input's state must read nothing of that choice.
- The names a join, a header, a call's continuation, the entry and
  `valuesFor` give what they make are no nodes that something else made:
  `addNode`, `addValue` and `alias` do nothing on a name in use, so the
  transfer would take the other node for its own. An act's names are of none
  of those forms, and a binding declares no root the state has.
- Each root's version is a node of the state: the join leaves a root whose
  version has no type at the first input's version.
- A join's nodes hold each input's nodes, not in each input's order: two
  inputs that each read one version of the fork make one node, each after
  nodes of its own (`valuesFor` names a read by its version). The lemma that
  carries a state's contents to a larger state is therefore over the nodes
  the two states share, both well formed, and not over sublists.
- The aliases of one name in two inputs name one value: after a join
  `canon` reads the first input's alias, whatever input was taken.
- An act, a `HeaderInfo` and a `CallInfo` read only value nodes of the
  state, and `rowFacts` and `measureFacts` name only the operands and the
  result: no transfer checks a name it is given (`UnreadOperand`).

## What the checks cover

### The probes

`proof/Fixtures/States.lean` builds states by the library's rules over a
setting of its own and checks with `#guard` that a witness valuation covers
the arrival, contents and facts together, and that a wrong state is not
covered: F2, F3 and F4, the exchange, #216, STATE-6's unnamed path, SKELETON.md's
S2 (both arrivals, and the state keeping `s.count ↦ c1` on e), a call
whose effect row writes a path, an exit's view (`exitView`: the result and a
parameter the body set read as a postcondition reads them, the view
describing the frame of the return and deriving the postcondition, while
the exit's state and a view reading the parameter's current version do
neither), and a routed postcondition's state at an exit (`exitState`: the
returned value on its route, each binder at its payload field, and a state
reading the binders from swapped fields not describing the frame).

### The runs of the fragment over L2's rows

`SourceStates.lean` gives each case's source, read from its derivation tree
(`readSource`), a `SymCode` whose points are the rows' points (`SourcePt`)
and whose edges are those `sourceRowWith` takes, production by production,
each edge's acts in the order the row makes its steps. Its setting extends
L7's `fragmentSetting` (`FragmentRelations.lean`) to a `StateSetting`.
`Runs.lean` runs every run and accept case of `proof/fragment-cases.txt` on
the rows, whatever relations it writes, and decides STATE-1 at every arrival.
The valuation is a witness the run gives: each parameter's value at its
activation's entry for its entry version, each call's returned value and
each header version's content in the current iteration for the values of
their own, and the input each join last took. STATE-1 says some valuation
exists, so a failure may lie in the witness and not in the state. An
arrival whose activation's roots hold the same contents as the last arrival
decided at that point, under the same witness, is decided by that decision.
An arrival over a pair of points the symbolic code has no edge for fails the
case, so a construct the rows execute and `SourceStates.lean` does not give
(its module doc lists them: a counted loop, a match, a value initializer and
others no case of the fragment uses) would show as a failure. The stage
prints how many cases the monitor ran beside the run and accept cases run,
and fails where they differ.

On run 47990391070 (the fast workflow at commit 006b4ae0c, a timing probe
on the branch's model that leaves the monitor as it is), the monitor ran 91
of the 91 run and accept cases and decided 10,000,493 arrivals, 9,999,992 of
them by an earlier decision at their point, and found no uncovered arrival;
run 47989785922, on the model without the probe (commit 787050f62), passed
the same stage. The roots' contents it compared, by the transfer that made
the version:

| Transfer | Contents compared |
| --- | --- |
| entry | 247 |
| binding | 505 |
| write | 62 |
| write through a reference | 0 |
| join | 3 |
| header | 234 |
| call | 136 |

The facts it evaluated, by STATE-2's row:

| Row | Facts evaluated |
| --- | --- |
| a value's type | 3,509 |
| a read of a measure | 0 |
| an application of an operation table row | 44 |
| a branch's condition | 326 |
| a selection's arm | 0 |
| a function's entry | 147 |
| a reference's formation | 0 |
| a read of a constant | 0 |
| a join | 1 |
| a loop header | 149 |
| a call | 93 |
| a local invariant | 0 |

These are the counts the old fragment's monitor gave on the same cases, but
for one arrival more, from the five `form7-*` cases main added to the list.

Why each zero is zero:
- **Write through a reference, a reference's formation.** The fragment has
  no references.
- **A selection's arm.** The fragment has no `match`.
- **A read of a constant.** The fragment has no named consts.
- **A read of a measure.** No case of the fragment reads a measure.
- **A local invariant.** Of the six run and accept cases with an invariant
  statement, five hold it in a function or at a statement no run reaches.
  The sixth, `op2-pos-runtime-division-aliases`, states
  `product <= saved_count` over a quotient and a product, which the
  stand-in derivation does not derive, so no fact enters.

Of these, the probes of `States.lean` exercise a reference's formation and a
write through a reference (S2 and the call whose effect row writes a path).
No check exercises a read of a measure, a selection's arm, a read of a
constant, a payload binder's referent or a counted binder's edge.

### A fault the runs catch

With `State.write` keeping the old version at the written place, the runs
fail on the content conjunct: 59 problems in run 47990387193 (commit
271578bfb, reverted by the commit after it), each "the root … does not hold
the content of its version …". Among them is `fn9-pos-affine-parameter-bound`
("account at [3], phase 0: the root left does not hold the content of its
version entry left"), where `set left = left - used; return left;` writes a
place no later fact reads. The same fault also fails nine `#guard`s of
`States.lean`.

### The stand-in derivation

`IntervalTheory.lean` stands in for DER-1 in both fixtures until L9's
derivation runs through `toProblem`. Its theory step gives each atom the
interval its one-atom bounds give and finds a set contradictory when an
interval is empty or a bound of several atoms has a least value above zero
over that box. Its derivation derives a goal when the state's facts with no
condition, its literal values' equalities with their constants and the
premises are contradictory with the goal's negation. It derives no `defined`
obligation but a measure of a name whose type has it. It is sound and finds
less than DER-1. That leaves unchecked:
- that the bound a join records is the one the specification names: the
  runs check that each recorded bound holds, not that it is the supremum
  DER-1's theory step gives;
- that a fact enters where only DER-1's stronger steps derive it, such as
  the local invariant above: a header's or local invariant's fact and a
  contradictory route are checked only where the stand-in derives them, and
  an input a join leaves out only where the stand-in's theory step finds
  its facts contradictory;
- conditional facts, which the stand-in does not read.

### Time

The owner's raise of the runs stage to 45 s rests on the old fragment's
monitor: the check before a merge (run 47974867054) took 35.0 s in the
stage, and a probe on the fast workflow (run 47976156519) ran the cases with
the monitor in 24,488 ms and the rest of the stage in 429 ms, 24.9 s
together; the same cases took 17,414 ms without it. That runner was about
1.4 times faster than the check's.

On L2's rows, the stage took 24.1 s on the fast workflow in the fault's run
(run 47990387193), whose model differs from the branch's in one line of the
write rule. The probe
of run 47990391070 ran every case twice in one process: 23,608 ms with the
state monitor and 16,750 ms without it. The long case
`inv1-pos-break-free-inner-continue-outer`, 10 million steps, accounts for
nearly all of the difference, 22,862 ms against 16,630 ms; the next,
`inv1-pos-grouping-node-count`, took 282 ms against 113 ms, and no other case
took more than 9 ms either way. On the long case the monitor costs about
0.62 µs an arrival, against about 0.70 µs on the old fragment. The port does
not make the stage markedly faster, so the row keeps the owner's 45 s: the
budget file keeps a cell's value until its class has 20 runs. The rule over
the ported run alone would give 30 s, below the about 34 s the stage would
take on the check's slower runner at the ratio seen before.

## Density

Measured on 2026-12-07 over the branch's head, counted as LEAN-L1.md counts:
a Lean line is neither blank nor only comment, doc comments included in the
comments.

| Quantity | Value |
| --- | --- |
| Lean lines of part L8 (the seven library files) | 1,508 |
| counted lines of the seven rules | 54, of which 6 are `Rejection: none.` |
| Lean lines per counted line | 27.9 (31.4 per line that states behavior) |
| Lean lines per rule | 215 |
| statements of part L8 | 13, one proved, 122 lines in `StateStatements.lean` |
| fixture and tool lines beside the library (`States.lean`, `SourceStates.lean`, `IntervalTheory.lean`, and what `Runs.lean` gained over main's) | 1,065 |

Chapter 11's state is denser per counted line than chapter 10 (17.3)
because its lines state transfers over a representation the model defines
first: the values and versions, their cases, the conditions and the
valuation, which no other chapter reads.
