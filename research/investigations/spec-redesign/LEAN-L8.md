# Part L8 of the Lean model: the checker's state

Item 496 (L8) models the state of chapter 11 of `spec/next/kernel-spec.md`:
STATE-1, STATE-3, STATE-6, STATE-2, STATE-4 and STATE-5, and CALL-6, which
`proof/Whitefoot/coverage.txt` gives to this part. The part is seven files
of the library `Whitefoot`: `StateSetting.lean`, `State.lean`,
`StateSources.lean`, `StateJoin.lean`, `StateCall.lean`, `StateCode.lean` and
`StateStatements.lean`. Its fixtures are `proof/Fixtures/States.lean`,
`OldStates.lean` and `IntervalTheory.lean`, and `proof/Runs.lean` decides
STATE-1 during the runs of the old fragment's cases. This note records how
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
one"). Every place where STATE-4, STATE-5, CALL-6 or the local invariant row
asks whether a state is contradictory or an obligation is derived asks
`derives`; `contradictoryIn derives st` is `derives st .falsum`. No second
derivation interface is defined.

### Hand-offs

- **Parts L2 and L5: the symbolic code.** L1's rows are programs that go on
  from the values they read, so L8 does not read them. `SymCode` gives how
  each point's state arises (`Into`: an entry, a step with its acts, a join,
  a header, a call's continuation, a local invariant), and `statesOf`
  computes every point's state from it. `Describes` states that a symbolic
  code is faithful to the machine: every arrival of every execution is a
  `SymRun`. No statement of L8 takes it, and `StateLaws` has no field for
  it. The construct table's parts give only its steps: each machine row
  taken from an arrival is its symbolic step's acts.
- **SAFE-2's assembly (L14 by the skeleton): `Describes` and the contract
  premises.** A `SymRun`'s entry takes the callee's requirements as holding
  (`EntryArrival`) and its continuation the callee's postconditions
  (`PostconditionsAtReturn`), so `Describes` also says that they hold at
  every real entry and return. The assembly concludes it by induction on the
  execution, from the construct table's steps, `StepStaysCovered` at the
  earlier arrivals, and, for the two premises:
  - the requirements at an entry: part L7's `OwedInstancesHold` (second
    conjunct), from the call's `owedAtCall` derived in the caller's state;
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
  `ContradictoryHasNoArrival`, `LocalInvariantHolds`, `JoinKeepsCovered`,
  `HeaderCoversEveryIteration` and `StepStaysCovered` (these two also that
  the header's obligations are derived, `headerRejection … = none` and
  `HeadersAccepted`), and `ExitDerivedGivesReturn` (also that each
  obligation of `owedAtExit c ex false variantOf` is derived in the state
  `exitState` gives it).
- `JoinBoundsHold`: that the input taken is not found contradictory.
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

### The runs of the old fragment

`OldStates.lean` gives the old fragment's programs a `SymCode`, extending
L7's `oldSetting` (`OldRelations.lean`) to a `StateSetting`, and
`Runs.lean` decides STATE-1 at every arrival of every run and accept case of
`proof/fragment-cases.txt`. The valuation is a witness the run gives:
each parameter's value at its activation's entry for its entry version,
each call's returned value and each header version's content in the current
iteration for the values of their own, and the input each join last took.
STATE-1 says some valuation exists, so a failure may lie in the witness and
not in the state. An arrival whose activation's roots hold the same contents
as the last arrival decided at that point, under the same witness, is
decided by that decision.

On run 47961147824 (the fast workflow on the branch's model at d7f8d557f,
with a timing probe added), the monitor decided 10,000,492 arrivals, 9,999,992 of them by
an earlier decision at their point, and found no uncovered arrival. The
roots' contents it compared, by the transfer that made the version:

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

Why each zero is zero:
- **Write through a reference, a reference's formation.** The fragment has
  no references.
- **A selection's arm.** The fragment has no `match`.
- **A read of a constant.** The fragment has no named consts.
- **A read of a measure.** The old fragment's expressions and relations
  read no measure.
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
fail on the content conjunct: 59 problems in run 47961136843 (commit
0b0189188, reverted by the commit after it), each "the root … does not hold
the content of its version …". Among them is `fn9-pos-affine-parameter-bound`, where
`set left = left - used; return left;` writes a place no later fact reads.
The same fault also fails six `#guard`s of `States.lean`.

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
  the local invariant above: a header's or local invariant's fact, a
  contradictory input dropped at a join and a contradictory route are
  checked only where the stand-in derives them;
- conditional facts, which the stand-in does not read.

### Time

The runs stage took 42.4 s in two runs before the monitor looked each edge
up once and compared roots without building a list (runs 47959247468 and
47959241351), over its 25 s budget, and 22.0 s after (run 47961136843),
on different hosted runners. Within one run, the probe of run 47961147824
timed the long case `inv1-pos-break-free-inner-continue-outer`, 10 million
steps, at 17.5 s with the monitor and 12.8 s without it.

With main at 51fa85d2d merged, `proof.yml` of the check before the merge
(run 47974867054) took 35.0 s in the runs stage, over its 25 s budget. A
probe on the fast workflow (run 47976156519, commit b0eb1819a, reverted by
the commit after it) ran every case twice in one process: 24,488 ms with the
state monitor and 17,414 ms without it, the rest of the stage 429 ms. The
long case accounts for all of the difference, 24,419 ms against 17,391 ms;
no other case took more than 9 ms either way. The monitor costs about 0.7 µs
an arrival there, beside the machine's 1.7 µs a step; that runner was about
1.4 times faster than the check's.

## Density

Measured on 2026-12-07 over the branch's head, counted as LEAN-L1.md counts:
a Lean line is neither blank nor only comment, doc comments included in the
comments.

| Quantity | Value |
| --- | --- |
| Lean lines of part L8 (the seven library files) | 1,493 |
| counted lines of the seven rules | 54, of which 6 are `Rejection: none.` |
| Lean lines per counted line | 27.6 (31.1 per line that states behavior) |
| Lean lines per rule | 213 |
| statements of part L8 | 13, one proved, 115 lines in `StateStatements.lean` |
| fixture and tool lines beside the library (`States.lean`, `OldStates.lean`, `IntervalTheory.lean`, and what `Runs.lean` gained) | 1,005 |

Chapter 11's state is denser per counted line than chapter 10 (17.3)
because its lines state transfers over a representation the model defines
first: the values and versions, their cases, the conditions and the
valuation, which no other chapter reads.
