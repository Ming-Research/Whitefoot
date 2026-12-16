# Part L8 of the Lean model: the checker's state

Item 496 (L8) models the state of chapter 11 of `spec/next/kernel-spec.md`:
STATE-1, STATE-3, STATE-6, STATE-2, STATE-4 and STATE-5, and CALL-6, which
`proof/Whitefoot/coverage.txt` gives to this part. The part is ten files
of the library `Whitefoot`: `StateSetting.lean`, `State.lean`,
`StateSources.lean`, `StateJoin.lean`, `StateCall.lean`, `StateCode.lean`,
`StateStatements.lean`, and the symbolic code of a source,
`StateSource.lean`, `StateSourceEdges.lean` and `StateSourceCode.lean`. Its
fixtures are `proof/Fixtures/States.lean`, `SourceStates.lean`,
`FirstCaseStates.lean` and `IntervalTheory.lean`, and `proof/Runs.lean`
decides STATE-1 during the runs of the fragment's cases on part L2's
construct-table rows. This note records how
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
  symbolic step's acts. L8 gives the `SymCode` of L2's `Source`
  (`srcCode`, `StateSourceCode.lean`): its edges are those `sourceRowWith`
  takes (`symEdgesOf`, `StateSourceEdges.lean`), and what typing, the
  declarations and the relations give it comes in as `SourceStateParams`
  (`StateSource.lean`). The fragment's runs instantiate it from the
  fragment's readers (`Fixtures/SourceStates.lean`) and the first case from
  stand-ins read from its tree (`FirstCaseState.lean`). No statement proves
  its steps faithful to the rows (the construct table's half of
  `Describes`).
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

`ReadyArrivals.lean` states STATE-1's coverage machine by machine, for any
code. A strand is `Ready` at a machine when the execution has not ended and
the strand has not completed, owes no release or end of life, and is in the
mode that executes its running frame's row; `readyOf` lists those strands
and lists exactly them where the strands' ids are distinct (`readyOf_iff`).
`readyArrivals` reads each ready strand of each machine of an execution as
an arrival at its frame's point, and `CoveredRuns` says that the state
derived for that point covers each, a point with no state covering none.
It and `arrivalsOf` read an execution's machines from its start through
`fromStart`, `Execution` listing them newest first, take each activation's
entry store and the edges its joins took from one pass over the machines,
`arrivalRecords`, keyed by strand and activation, and place a root that
stands for what a reference refers to where that reference points
(`placesAt`). `ReadyArrivalsProof.lean` proves three closed statements,
listed with part L8: `ArrivalReady`, each arrival is a ready strand of its
machine; `ReadySinceArrival`, each ready strand arrived at its frame at
some step and its record has not changed since, a repeated arrival
counting; and `ArrivalsCovered`, where `CoveredRuns` holds every arrival
`arrivalsOf` reads is covered. The statements import no proof file, so a
statement that reads them needs none of part L12's proofs.

`arrivalRecords` keeps comparable data. The list `ArrivalState` maps each
strand and activation to an `ArrivalRecord` with its entry store, latest
point and a list of the predecessor indices taken at joins. These records,
the activations' witnesses and the machine form a key in
[`FactsClosure.lean`](../../../proof/Whitefoot/FactsClosure.lean). The key
keeps each strand's step count to recognize arrivals and reduces the trace
to its external history. This requires the history reading to depend only
on those events.

The closure checks every ready strand at each normalized machine and each
outgoing strand step, using the same checks as the first case's fixture
along one execution (`FactsStep.lean`). The comparison and normalization
are parameters. Machines that compare alike must normalize to the same
machine, normalization must commute with replacing the trace, and it must
leave reachable machines unchanged. Under those premises and the check
that steps are independent of the environment, `FactsClosureCovered`
proves `CoveredRuns` for every environment with every order open. Running
out of fuel gathering keys gives no verdict. See
[the proof and the distinct key count](../places-and-progress/FIRST-CASE-PROOF.md#the-facts-closure-as-built).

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

### The symbolic code of a source

`srcCode` gives a source, read from its derivation tree (`readSource`), a
`SymCode` whose points are the rows' points (`SourcePt`), with the points
the walk passes without a step, and whose edges are those `sourceRowWith`
takes, production by production, each edge's acts in the order the row
makes its steps:
- `let` of a value, of a declared call's result, of an object `shared_new`
  creates or `shared_share` shares (a value of its own), and of a starting
  call, whose arguments the start evaluates and whose result its join point
  (phase 5) binds as a value of its own;
- `set` of a binding, of an element and through a reference whose referent
  root the code knows: a reference parameter's `x^`, or an atomic
  statement's state;
- an expression statement, a conditional, an ordinary loop, `break`,
  `continue` and an invariant statement;
- a return of any expression whose activation goes on to phase 4, with the
  consumption of each value it releases;
- a counted loop: the preheader enters the header (phase 2) with the
  captures and the binder declared; the header's two edges carry the
  binder's facts (`Act.binder`); the update (phase 3), a next-header input,
  writes the binder the `+` row's result, so `Counted.next` is the binder's
  own root;
- an atomic statement: the edge into its block reads the handle, gives the
  state a root of its own (`Act.atomic`), forms the binding's reference to
  it and adds the guard's fact; a `set` through the binding writes through
  the reference; the block's end (phase 7) ends the state's scope.

A call of a declared function, a function of the source or one the rows
carry out as an operation, such as `std::process::exit_status`, is a call
[CALL-6]: its arguments' acts, then its continuation, its result a value of
its own. `Act.row` is used only for the operation table's rows. A match, a
value initializer, a delivery, a propagation, a result list, a
destructuring, a field place, a construction with fields, a whole-statement
starting call, a return that joins started contexts (phase 9) and an atomic
statement whose guard calls a declared function have no edge.

After an edge's other acts, each root that leaves scope on it leaves the
state (`Act.leave`), by STATE-3's line "A root that leaves scope [REF-2] has
no version in the state from then on": each binding in scope at the edge's
source and not at its target (`leavingRoots`), and an atomic statement's
state on the edge that ends its block, which SHARE-2 says leaves scope there.
A return leaves nothing: the exit's state keeps the parameters. Without the
scope end, a state after an atomic statement would keep the object's state
with the content the statement wrote, which another strand may since have
written (`Fixtures/FirstCaseStates.lean`, the first control).

Each edge also says how an arrival over it sets the valuation (`Arrive`):
the join input it is, the header it passes, the call's result, and each
other value of its own and version with no cases it makes with the root
whose place then holds it (`owns`): an object's handle, a starting call's
result, an atomic statement's state, a header's versions and a counted
binder. A root that stands for what a reference refers to is named
`x^` after the binding `x` that holds the reference, so `referentBinding`
gives `arrivalsOf` the `referent` that `placesAt` reads.

### The runs of the fragment over L2's rows

`SourceStates.lean` instantiates `srcCode` for each case's source: typing by
`FnInfo`'s binding types and `exprTy`, the declared functions the source's
functions of one result and `exit_status`, and the relations by
`fnRelations`. Its setting extends L7's `fragmentSetting`
(`FragmentRelations.lean`) to a `StateSetting`.
`Runs.lean` runs every run and accept case of `proof/fragment-cases.txt` on
the rows, whatever relations it writes, and decides STATE-1 at every arrival.
The valuation is a witness the run gives: each parameter's value at its
activation's entry for its entry version, each call's returned value and
each header version's content in the current iteration for the values of
their own, the content of each other version with no cases an edge it took
made (`base`, which the first case's object state needs), and the input
each join last took. A root that stands for what a reference refers to is
placed where the reference points (`placesAt`), and the monitor reads the
state under any state setting, the fragment's or the first case's. STATE-1 says some valuation
exists, so a failure may lie in the witness and not in the state. An
arrival whose activation's roots hold the same contents as the last arrival
decided at that point, under the same witness, is decided by that decision.
An arrival over a pair of points the symbolic code has no edge for fails the
case, so a construct the rows execute and the symbolic code does not give
(listed above) would show as a failure. The stage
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

`Runs.lean` records the monitor's totals over the fragment's cases (cases,
arrivals, repeats, contents and facts by kind) as `fragmentMonitorTotals`,
read off the monitor before it was made generic (run 49612885503, then run
49614389568 passing with them), and requires them after it (run
49614395299); it also requires that the arrivals the monitor decides equal
the arrivals the machine reports in the same run. It then runs the monitor
over the first case's two schedules and over wrong codes of its states, and
compares it with the independent walk of `FirstCaseStates.lean`.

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
constant or a payload binder's referent. The first case's states
(`FirstCaseStates.lean`) exercise a counted binder's edges, an atomic
statement's state and a write through its binding, an object's creation and
share, a starting call and its join, a declared call's result, and a root's
scope end; its guards first held in the `proof` check of fast workflow run
49542656621 (commit `182b1eb99`). There the kernel also evaluates a state of
the started context's code (`decide +kernel`): its elaboration and kernel
check took 366 ms (a probe on commit `7d9cc50ca`, fast workflow run
49545409170, removed by the commit after it).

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
