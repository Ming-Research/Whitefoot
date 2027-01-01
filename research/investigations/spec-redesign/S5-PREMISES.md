# Who gives each premise of the safety composition

Each work writes only its own numbered note in `S5-PREMISES/`. To
correct another note or this record, give its file, heading and the sentence
or row to replace, then give the replacement in the correcting work's own
note. The later correction takes precedence. Search the numbered notes for
the premise or passage when reading its current account.

See [the #2321 reconciliation and current recount](S5-PREMISES/2321.md#current-recount) for the composition across chapters.

For the premise and ownership tables, use the original columns under
`New rows` or `Changed rows`. Start each row with the premise or item as
this record spells it. To find an owner, read the `Owner` column, then the
owner's note and any later correction. This record and its notes are
deleted when item 516 merges.

`chaptersGiveSafety` (`proof/Whitefoot/SafetyProof.lean`) proves SAFE-1 to
SAFE-3 of one accepted program from `ChapterPremises` and seven statements
of the proof blocks. Those statements give ownership and call progress,
state coverage, race freedom, typed event reads, and well-typed and formed
row ends. [1879](S5-PREMISES/1879.md) records
the premises of the composition, and [2066](S5-PREMISES/2066.md) records
the proof of `CallStepsProgress`. The current statement inventory comes
from `lake exe theorems`. This record says of each premise what gives it: a
statement of the draft model (named with its status, proved or open), an item that
owes the proof, or a statement nobody has written yet and the item that
writes it. The items of the second table cite it as the boundary between
them. It is deleted when item 516, which composes the final theorem, merges.

An item "owes" a premise when its result is a proof of it for the code and
the views that the reader of item 762 gives (`Reader`, `Safety.lean`). Until
then the safety of an accepted program is not proved; no premise here is a
condition of acceptance.

## How the work is divided

One item lists what gives each premise, in this record, and corrects the
premise on overlapped members' ends; seven other parts prove the premises no
chapter gives. Two other divisions were not taken: every part in one item in
stages, where the parts would queue and other items would start from the wrong
premise until all of it merged; and two further items, one for ownership,
calls, syntax and types and one for facts and concurrency, where unrelated
parts would still queue within each and each review would be larger.

The stuck reasons of chapter 7 are five statements: the machine's and the
unadmitted controls' are proved with their composition, and the rows, the
handles and the releases are an item each. Proving every group in one item was
not taken: the three groups could only be proved one after another, and the new
premises would reach main last, so that other work built on the old ones would
be redone.

That the symbolic code describes the real execution is six items: #1881 states
the pieces and proves that they compose, and #1910 to #1914 took a piece each:
formed code, rows, entries and returns, joins and headers, other strands. Two
other divisions were not taken. In one item for all of it the parts would
queue, one blocked part would hold back all of them, and one review would be
very large. With one item for the statements and two for the proofs, four of
the pieces would still queue in one item, while the five items read only each
other's statements and none waits for another. Of the last piece #1914 proved
what a step of another strand keeps, #2021 the rest of `OthersAndAtomic`, and
#2011 has what is of an object's state, so
that work that needs only that does not wait for them.

## The premises

### Chapter 7: `OwnershipPremises`

Chapter 7's statements take `RealizesProgram`. The composition rebuilds it
(`codeRealizes`, by `viewsRealize`) from acceptance and two fields: `views`
(`ViewPremises`), that the two views describe one program read as typing
judged it, and `realizes` (`RealizesRest`), what no judgment of the views
gives. The rows of `views` are its fields. The rows of `realizes` are the
conjuncts of `RealizesProgram`; those that `viewsRealize` gives are no part of
the field.

For one program the construct table's rows meet `RealizesProgram` and
chapter 9's `RealizesCalls`: `firstCase_realizes`
(`proof/Whitefoot/FirstCaseRealizes.lean`) and `firstCase_realizesCalls`
(`proof/Fixtures/FirstCaseCalls.lean`) prove them of
`tests/programs/bound_context_block_end.wf`. The rows of these tables ask
them of every program. A function that declares several results cannot meet
chapter 7's relation, whose bodies name at most one result (#1891).

| Premise | What gives it | Owner |
| --- | --- | --- |
| `views`, `agree` (`ViewsAgree`) | the reading of a program, for the two views it gives | #762 |
| `views`, `calls` and `rows` (`coarseCallsOk`, `RowAloneSeparates`) | no statement: they are the limit of what is proved, and some accepted programs do not meet them | #1891 removes them |
| `views`, `read` (`CallsRead`) | the reading: each call is a written one GRAM-8, TYPE-5, OP-12 and WAIT-3 accept | #762 |
| `views`, `events` (`otherEventsTyped`) | chapter 6's typing of the events that are neither calls nor returns; no statement for its three conditions on the places a formation or a selection through a reference selects | #762; the three conditions, #508 |
| `views`, `parts` (`writtenStructural`) | the types of a written place and of its locations, which agree in having parts | #762 |
| `views`, `constants` (`constantsUnwritten`) | SET-1's judgment: no event writes a named constant itself | #762 |
| `views`, `exchanges` | OP-11's judgment (`programOp11`) of every exchange; the reading says which operands copy | #762 |
| `views`, `constArgs` | CONST-2's judgment (`judgeConst2`) of a const program that lists each constant a call may write (`constWritesOf`) | #762 reads that program |
| `realizes`, `accepted` | acceptance (`Accepts.ownership`), which `codeRealizes` hands to `viewsRealize`; no field takes or gives it | none |
| `realizes`, `programFormed`, `namesFormed` | L2's construct table for the bodies the reader gives | #762 |
| `realizes`, `programArgsApart`, `refArgsApart` | `viewsRealize` (proved), from EFF-5's judgment (`eff5Check`) and OP-11's (`views`, `exchanges`) where the two views agree and the program is within `coarseCallsOk`. Chapter 7's row keeps no subscript and no window part and also compares reference parameters no entry names, so some accepted calls are outside that limit | #1877, proved up to that limit; #1891 beyond it; #762: what OP-11 judges |
| `realizes`, `tailArgsFromParams` | `viewsRealize` (proved), from FN-10's judgment (`fn10Check`) | #1877, proved |
| `realizes`, `rowsCover` | `viewsRealize` (proved), from EFF-1's and EFF-2's judgments (`eff1Check`, `eff2Check`), CONST-2's (`views`, `constArgs`), `writtenStructural` and `constantsUnwritten` | #1877, proved; #762: the last three |
| `realizes`, `writesFromRows` | a clause of `viewsAgree` (`views`, `agree`): no judgment of chapter 9 speaks of the written paths chapter 7's view records | #762 |
| `realizes`, `callsTyped` | `viewsRealize` (proved), from GRAM-8's argument count, L3's typing, L5's `judgeOp12`, L6's `returnCheck` and `fn10Check` for calls, updates, starts, transfers and returns, where the calls are read as `CallsRead` says; `otherEventsTyped` is the rest | #1877, proved; #762: `CallsRead` and `otherEventsTyped`, but for its three conditions on formed places, #508 |
| `realizes`, `nodeOf` of the entry | the map between the code's points and chapter 7's nodes | #1225 |
| `realizes`, `entryTakesNothing` | the composition's entry takes nothing; an entry with parameters is #1824's | #1824 |
| `realizes`, a site and `stepRealizes` at each running frame | the construct table's rows. `controlMatches` admits none of the controls `.overlap`, `.tail`, `.host`, `.input`, `.endExecution`, `.close`, `.create .frozen` and `.create .word` (below) | #1876 for `.host`, `.input` and `.endExecution`, #1889 for `.tail`, #1890 for `.overlap`; #1899 for `.close`, `.create .frozen` and `.create .word`; #1225 for the rows |
| `realizes`, `joinsTakeUnboundStarts` | the rows of a join | #1225 |
| `realizes`, `apartGround`, that a covering pair of entries was compared | `viewsRealize` (proved), from the function's row where it holds the two places apart without its contract (`RowAloneSeparates`) | #1877, proved up to that limit; #1891 beyond it |
| `realizes`, `apartGround`, that the two paths' places do not overlap (`coveringPathsApart`) | `rowsApartHeld` of #814; #1877 takes this and the next row as one named premise, `CutEntriesApart` | #814 |
| `realizes`, `apartGround`, that both paths select a place and neither covers the other's range base (`coveringPathsApart`) | no statement | #1891 |
| `realizes`, `CreationsWalkTheirType`, `SharedStates`, `CapturesKept` | the rows of a creation, an atomic statement and a formation | #1225 |
| the objects atomic statements hold live (`StatementObjectsLiveTo` in `RunPremises`), which no field states | `reached_of_realizes` (proved), from `realizes`, `holds`, `constants`, `handles`, `walks` and `starts` | those fields |
| `realizes`, `LawfulCells` | L3's type property table; no statement of the model gives them | #1225 |
| `realizes`, that each value written has its type's shape (`fitsF`) | the construct table's rows: an enum's value carries no heap flag. A map's value has a shape only where its element type is an entry's (`TypeCells.entryType`), which `PropertyTable.lean` gives as `Option`; `LawfulCells` does not ask it | #1225 |
| `holds` | `ProvesHoldsOfCover` (L8, proved) from its three premises: `RunningCovered`, `LocalDerivationSound` and `QueryAgrees` (below); that is of the executions that take no parallel group's permission, since the states need not cover an overlapped member's arrival | #1880; #2118: in an execution that takes a permission |
| `constants` | L3's folded constants | #762 |
| `attempts` | `RowsAttemptTheirNode`: each access a row attempts, completed or stuck, is its node's next, and each selection whose operand is read took the variant its event names. `attempts_of_realized` gives it of the rows that complete without a claim; `stepRealizes` is true of a stuck row, so it does not follow from `realizes` there | #1225 |
| `exchanges` | `ExchangesAtTheirEvents`: where a row stands at an exchange of two places, an exchange event of its node has only its two reads and two writes left, so what OP-11's judgment says of the event holds of the places the row writes. `attempts` compares each access apart and accepts a node whose other events make the same four accesses (`Fixtures/ExchangeEvents.lean`), so it does not give this. No proof of it exists yet | #1225 |
| `headers` | `HeadersMatchTheirStatements`: an atomic statement's header is read-only as its handle is, and its guard's reads are the statement's; `controlMatches` compares neither | #1225 |
| `transfers`, `named`, `states`, `results`, `owners` | `transfersFollowTailCalls`, `programPlacesNamed`, `readOnlyStatesKept`, `resultsReceived` and `programReleasesOwners`, each decided on the bodies the reader gives; `states` also needs SHARE-2's judgment (`AtomicStmt.readOnlyWrites`) read on these bodies. `results` fails for an ordinary call that lacks a destination for a nonprimitive result. The `expr_stmt` row of `Rows.lean` gives the call's results bindings and releases them where the parameter `RowParams.discarded` gives the releases, and gives the call no destination where it does not | #762, which also gives `discarded` |
| `handles`, `walks`, `starts`, `edges` | `RowsKeepHandles`, `ExitsWalkTheirType`, `StartsWalkTheirType` and `EdgeInputs`: the rows | #1225 |

`OwnershipStepsProgress` concludes from these that no strand is stuck
for a reason of chapter 7's. It is proved (`ownershipStepsProgress`,
`proof/Whitefoot/OwnProofs/RowStops.lean`) from the exclusion of each group's
reasons: those of rows and guards (`RowStopsExcluded`), of handles
(`HandleStopsExcluded`), of releases (`ReleaseStopsExcluded`), the machine's
own and those of controls the relation does not admit.

### Chapter 9: `CallPremises`

| Premise | What gives it | Owner |
| --- | --- | --- |
| `realizes`, `NodeRealized` at each placed point | the construct table's rows | #1225 |
| `realizes`, `DestinationsRealized` | the same rows, with the nodes' paths read from one program | #1225, with #762's view |
| `structural` | `ControlCellsStructural`: the rows' continuations. `BodyView.numbered` is the structural graph's and a clause of `viewsAgree` | #1225; `numbered` #762 |
| `members` | `MembersRealized`: the rows' points inside a member and at its end. The witness reads both classes from a point of the source: `SourcePt.returnsMember` holds at a member's end, whose phase is `discardPhase` where the statement releases its call's results and `memberReturnPhase` where it does not, and a point where a member executes carries the caller its operands are read for (`SourcePt.caller`, set by `Site.entry`). The site alone does not tell: `SiteCode.siteAt` also gives it for the point that launches the run, which is no member's. `SiteCode.inMember` and `SiteCode.memberEnd` (`ReadBodies/Launches.lean`) give the classes ([2174.md](S5-PREMISES/2174.md)) | #1225 for the rows, #2169 for the classes |
| `values`, `exact` | L3's typing of values; no statement of L3 speaks of a machine's values | #1879 |
| `ReturnsLeaveNoReleaseWork`, `DestinationsExist` | the composition derives them from `OwnershipStepsProgress` | none of their own |
| `ChildrenJoinedBeforeLeave` | the composition derives it from chapter 12's `stops` | none of its own |
| `SuppliedCodeConfined` | the composition derives it from the trusted base (`TrustedBase.supplied`) | none |

### Chapters 8, 10 and 11: `StatePremises`

| Premise | What gives it | Owner |
| --- | --- | --- |
| `laws`: `theory_sound`, `theory_sup`, `sup_holds` | L9's theory step | #1205 |
| `laws`: `row_facts`, `row_cmp`, `row_truth`, `row_query`, `row_facts_names`, `row_facts_stable`, `projection_row_slots` | L5's operation table | #1880 |
| `laws`: `measure_facts_names`, `measure_facts_stable`, `measures`, `measure_inside`, `element_len` | L3's measures | #1880 |
| `laws`: `truth_variants`, `ranges`, `variants`, `variants_distinct`, `range_ordered`, `parts`, `const_bounds`, `const_names`, `int_no_referent`, `int_no_element`, `int_no_field`, `int_no_payload`, `same_ty`, `same_ty_refl`, `steps_fields`, `steps_payloads` | L3's types and constants | #1880 |
| `laws`: `layout_stable`, `layout_apart`, `slots_apart`, `slots_beside`, `part_slots`, `lookup_reads`, `slot_outside`, `projection_slots` | L3's layouts | #1880 |
| `counted`, which gives `sound` | `DerivesCountedSound`, and from it `DerivesSound`: L9's composition ([2412.md](S5-PREMISES/2412.md), [2451.md](S5-PREMISES/2451.md)) | proved (#1205, #2412) |
| `ArrivalPaths` and `inOrder` (`OperationsInOrder`) | for an execution that reaches no parallel group: every arrival has the path of edges that led to it (`StatePath`), and no strand is stuck for a reason of an operation's, one waiting at the guard of an atomic statement among them. `piecesDescribe` gives both from the statements below | #1881, from them |
| `ArrivalPaths` and `inOrder` | the same for an execution that reaches a parallel group and runs its members in order on the strand that reached it. A member runs in an activation of its own at points the symbolic code does not name (`proof/Fixtures/OverlapStates.lean`) | #1915; the edges of such an execution: #2253 |
| `overlapped` | for an execution that takes a group's permission, only that no strand is stuck for a reason of an operation's. SAFE-2 does not speak of such an execution, and nothing says that its arrivals are symbolic runs' | #893 |

`ArrivalPaths.covered` (proved) then covers every ready strand of an execution
that overlaps no members. It reads the state's valuation off the path of edges
([2415](LEAN-L8/2415.md#what-replaced-the-statement)).

### The pieces of `ArrivalPaths` and `inOrder`

`PiecesDescribe` (`proof/Whitefoot/SafetyProof/Pieces.lean`, proved as
`piecesDescribe`) concludes `OperationsInOrder` and `ArrivalPaths`. It takes
the statements and the fields of `DescribePremises` that follow, and for
parallel groups those of [1915](S5-PREMISES/1915.md). That each arrival a
recorded run reaches is covered in the state at its point (`RunsCovered`) is
no premise: the proof uses `runsCovered`.

| Premise | What it says or what gives it | Owner |
| --- | --- | --- |
| `EdgesSupported` | the writes, cuts and tracked selections of each edge, and that a reference valid later was valid before (`EdgeSupport`), at every machine of an execution that launches no group (open). It says nothing of a state at the edge's end | #2263 |
| `MemberEdgesGiven` | the same, with the reads of the clauses, the joins' record, the entered headers and what a further iteration keeps (`ViewedEdges`), for an execution that launches a group (open) | #2253 |
| `AcceptedCodeFormed` | the symbolic code of an accepted program is formed (proved, `acceptedCodeFormed` in `DescribeProof/Formed.lean`): `srcCode` orders its points, and acceptance asks that each transfer is formed | #1910 |
| `RowTakesActs` | a row executed is a symbolic run over the acts of its edge, each write apart from what another root reads (`PlaceApart`); a row that returns is at an end that names its value; a strand stuck for a reason of an operation's reached a site that is undefined; and the arguments of a call are evaluated by the acts before it (`CallsTake`) (open). `rowTakesActs_of_parts` proves it from `ExpressionsTakeActs`, `WritesTakeActs`, `FormsTakeActs` and `ReferencesSelect` | #1998, #1999, #2000: the parts |
| `ClauseReadsAvailable` | what the clauses of an entry, a return, a header and an invariant statement read is there (`ReadUse.available`, `ReadsHeld`), and each reference the clauses of a header, in both batches, and of an invariant statement read through points where the state records (`ReadSources`) (open). `clauseReadsAvailable_of_parts` proves it from `ReferencesSelect` and `SelectedReadsAvailable` | #1999, #2001: the parts |
| `AcceptedOperationsDefined` | acceptance excludes every site that is undefined (open) | #2002 |
| `EntriesAndReturns` | an activation's first arrival is a run from its entry, and a return's, of a call that runs a body or of one made in place, a run from the call's continuation: `CallReturned`, with `writesAlike` and `shownAlike`, and the source of each referent the clauses read (`ReturnSelectionSource`); of a call made in place also `rowExecuted` and `rowAgrees` (open) | #1912 |
| `JoinsAndHeaders` | the machine's record keeps the edge a join took, and a header is reached as its invariants' batches assume (open) | #1913 |
| `OthersAndAtomic` | other sources leave what a state reads as it was, and an atomic statement's state gets a root of its own (proved, [2021.md](S5-PREMISES/2021.md)) | #2021 |
| `GuardedStatesTyped` | where a strand waits for an object no other strand holds, the object's state is a value of the type the statement's act names and satisfies the invariants that type carries (open) | #2011 |
| `ObjectStatesKept` | the state of an object no strand holds satisfies the invariants of its type (open). The induction of `piecesDescribe` carries it; it is no assumption | #2011 |
| `DescribePremises.accepts` | the program is accepted | none: a hypothesis of SAFE-1 to SAFE-3 |
| `DescribePremises.reads` | the reading is true of the program's records (`Reader.Reads`, `StateReading.lean`). Its rows run the operation table at the table's value rows (`table`). Its types are those the source writes, and the source is well typed by them where a value is passed on (`TypesRead`, `StateTypes.lean`). A type the source fixes and the reading does not give is refused, so a reading owes a type for every binding, literal and place of a program and knows every step a place selects by; a borrow's type refers to its place's. Of an operation row, a construction, a result list and an object's creation it asks that the value made be of the expression's type. A type name the setting does not read, of a struct for one, is tied by its uses alone. Its rows and its setting select the same places (`PlacesRead`, `StatePlaces.lean`): at each step of each place the source writes, the index of a field and of a payload field, the slot of a subscript with the path to it, the value of a measure and the cell a run is formed by. A measure read from a word lies below the value (`MeasureSelects`), and a step of a second row has the cell of the step the source writes, including a held subscript (`HeldCells`). For a staged return this comparison uses the rewrite of the selected item alone, at its evaluation stage. The collection of completed results adds no steps. So too the tag and fields of a constructed, matched or destructured value, the fields of a result list, what a propagation passes on (`outcome`) and the bindings `release` and `remaining` name. The rows ask for a field, an arm's variant, a subscript cell and a measure by where the source writes it (`RowParams.step`, `.arm`, `.subscript`, `.measure`), and the reader answers by the type there. So a reader must keep the places of different files apart. The page selector is read apart from a field: a reading owes the type of each page's place and borrow (`exprTy`), with a proof that one map gives those types, each of the paged type's elements (`PageTypes`), and no answer of the rows at the selector. The rows have no form that reads a page count, so `p.pages.len` has its type by its form and stops outside the model. `operation` is tied by `table`, `callee` by the declarations, the types and these conditions, and `constant` is read by the rows and the symbolic code alike; no act of a state depends on `readOnlyTarget` or `resultRelease`, so nothing is asked of them here. Its effect rows (`rowWrites`, `rowPaths`), references to runs and call graph (`component`) are those the source writes. An ordinary range parameter of a formed entry lists its elements directly. A selected entry is found through the capture (`listed`, [2200](S5-PREMISES/2200.md)). An entry's selection is the one its tokens write at the type it is taken from, a segment, a page or a window's part by the setting's cells (`rangeCells`), and `rowSlots` gives the slots those cells do (`RowRegion.Selects`). What the contract of a declared function outside the source promises holds of every result the rows return for it (`RowsRead`, `StateRows.lean`). An operation a call resolves to and a declaration names has no Domain failure (`total`), since such a call is judged by what the declaration requires alone | #762 for every source, with the setting #1880 fills; proved of the two whole programs (`StateReadingProof.lean`) |
| `DescribePremises.base` | the trusted base | none: a hypothesis of SAFE-1 to SAFE-3 |
| `DescribePremises.laws`, `.sound` | the first rows of the table above | #1880, #1205 |
| `DescribePremises.ownership`, `.calls`, `.contexts`, `.rows` | the tables of chapters 7, 9 and 12 and of the other reasons | as in those tables |

`OperationsInOrder` and `ArrivalPaths` also take `RaceFreeRuns`, which the composition of SAFE-3
derives (`ChapterTwelveRaceFree`).

**Two premises cannot be given one after the other.** No field of the four
chapters names `ArrivalPaths` or `inOrder`, but what gives a field may.

- `OwnershipPremises.holds` comes from `ProvesHoldsOfCover`, which takes
  `RunningCovered`. Of an execution that takes no parallel group's permission
  that comes from the cover of its arrivals, which `ArrivalPaths.covered` proves,
  and `piecesDescribe` gives `ArrivalPaths` from
  `DescribePremises`, whose field `ownership` contains `holds`.
- `holds` is stated where no execution has a race. `racesExcluded` proves that
  from `ContextFacts.faithful`, whose part `counted` `reached_of_realizes`
  gives from `holds`.
- `ContextPremises.facts` (`LaunchFactsHold`) says that the state's answers
  are true at each launching machine, which takes that no machine before it
  has a race, and `racesExcluded` proves that from `facts`.

Each says of a whole execution what another needs only of the machines
before it. So they have to be given together, machine by machine, by one
induction on the execution, and `ProvesHolds` needs a form that speaks of the
machines up to one. The composition is proved as it is stated; what is missing
is a way to give these premises for a program, which #1967 owes. Until then a
piece that uses `holds` should say at which machines, so that the induction can
give it there.

#1205 adds premises to the statements of part L8 that a sound derivation
needs. Each goes to the item whose statement or proof has what gives it.

| Premise of #1205 | What gives it | Owner |
| --- | --- | --- |
| `ReadSources`, both batches of a header and an invariant statement | `ClauseReadsAvailable` concludes it | #2001 |
| `ExitSources` | proved at covered exits from saved parameter versions in [2189.md](S5-PREMISES/2189.md) | #2189 |
| `FrameSources`, at the frames of a run (`LocalDerivationSound`) | the reads of chapter 7's questions, and the lemma that proves `ReadSources` | #1880 |
| `WriteGives`, a part of `ActTaken` | `RowTakesActs` for a row's writes, those that evaluate a call's arguments among them, `EntriesAndReturns` for what a call gives | #1998, #1999, #1912 |
| `TransfersFormed` | `Accepts.complete`, whose part `unformedSteps` asks it at every point of the order, with the order. `acceptedCodeFormed` gives `CodeFormed`, and `accepted_states` that under `StateLaws` every point of the order has a well-formed state | #1910 gives both; #1967 states `TransfersFormed` from them, unless the statement is on main when #1910 merges |
| `MeasuresTyped` | the types of the values a covered state names, along a path of the edges of a source execution (`StatePath.record`), whose every point ends with the measures its relations read | #1967 |

Three boundaries go with these statements.

- **What acceptance judges of the states.** `Accepts.states` asks
  `stateRejections` (`StateJudgments.lean`) to be empty: each operation's
  Domain, each subscript, each run of elements, each end, each invariant
  statement, each type invariant and the definedness of the reads of each
  function's requirements. What a judgment cannot read it refuses. It does
  not judge whether the reads of a type invariant's own clause are defined,
  since the symbolic code reads no declaration of a type: #762.
- **A join two edges from one point reach.** The record an arrival is read
  from (`ArrivalRecord`) names a join's input by the point it comes from, so
  it cannot tell two such edges apart, and would name the first for both. An
  `if` whose block is empty has one. `Accepts.complete` asks that there is
  none (`sharedInputs`), so such a program gets no verdict. The limit goes
  away once the record names the edge: no item yet.
- **An instance, not a proof.** `proof/Fixtures/StatementInstances.lean`
  proves of each statement of the second whole program that a step of its run
  is the symbolic step of its edge, under the valuation of its own arrival.
  The pieces are about every valuation a run admits.

### Chapter 12: `ContextPremises`

| Premise | What gives it | Owner |
| --- | --- | --- |
| `separation` | `launchesSeparate`, from the conditions of [2067.md](S5-PREMISES/2067.md#new-rows) | proved; the conditions, as there |
| `faithful`, `covered` | `CoveredIn`: `EffectCover` (L4, proved) for the writes, the map between the views, and the read half | #1882, from #508's read half |
| `faithful`, `sites` | `SitesFaithfulIn`: the rows of an overlapped run and their sites | #1882 |
| `faithful`, `stayLocal` | `RowsStayLocalIn`: no row names a place its frame may not name | #1882 |
| `faithful`, `counted` | `HandlesCountedIn` at each machine passed. `reached_of_realizes` (`OwnProofs/CountedRuns.lean`) proves it for every realized program, with the agreement of the machines its run reaches, from the rows' `RowsKeepHandles`, `ExitsWalkTheirType` and `StartsWalkTheirType` | proved; #1225: the three premises on rows |
| `faithful`, `firstFrame` | `FirstFrameTailsIn`: PAR-1 lets no member with a tail transfer overlap | #1882 |
| `faithful`, `names` | `CopiesUnnamedIn`: no step names a member's copy of a cell. The source's names come from the construct table [GRAM-13], and the names of the copies are reserved to the machine (`machineName`, `Realizes.lean`) | #1882 |
| `stops`, a member whose step waits | `MembersNeverWait` (L12, proved) excludes it, from `permitted`, `sites` and `stayLocal`; the composition uses it | none |
| `stops`, every other reason of chapter 12's | that contexts are joined, that statements begin on live objects, and that no row gives one of these texts of its own | #1882 |

### The handles of an overlapped run

No field of `ContextPremises` holds these. The statements that an overlapped
execution gives the in-order result take them (`HandlesFaithful`,
`proof/Whitefoot/Concurrency.lean`).

| Premise | What gives it | Owner |
| --- | --- | --- |
| `FrozenHoldsNoShared` | `FrozenHandlesFollow` (proved), from `HandlesNotMade`, `CreationsListHandles` and `RowsStayLocalIn` | the premises below |
| `CleanupOwned` | `CleanupHandlesFollow` (proved), from the same and `HandlesCountedIn` | the premises below |
| `MembersEndNoOutsideShared` | `MemberHandlesFollow` (proved), from `MemberFacts`, `ViewsTellHandles`, `LaunchValuesCovered`, `HandlesNotMade` and `CreationsListHandles` | the premises below |
| `HandlesFaithful` | `HandlesFaithfulFollows` (proved), from `HandleViewsFaithful`, `HandlesNotMade` and `CreationsListHandles` | the premises below |
| `HandlesNotMade`, the rows | `KeptRowsMakeNoHandle` (proved) gives it from `RowsKeepHandles` at every control but `.overlap` and `.tail`, whose arguments `Control.carriedHandles` does not list | #1225 for `RowsKeepHandles`; #1976 for the arguments of `.overlap` and `.tail` |
| `HandlesNotMade`, the inputs and what the host gives | no statement. `HostMeets` gives that each value is owned and of its declared type (`typedHeld`), and a handle is such a value at a handle type. What is missing is that no declared type of an input, an outcome or a host write holds a handle | #1225, which derives from `HostMeets` that a host value holds no handle of the program's, or adds it there; #1976 once #1896 adds host functions whose results do hold handles, which this premise excludes |
| `HandlesNotMade`, the cells a site accumulates | no site of a `SiteCode` lists a cell | none while that is so |
| `CreationsListHandles`, the walks | `DerivedWalksListHandles` (proved) gives them of the derived walk: at a value that fits its type under `LawfulCells`, and of a word at every value | #1225, that a creation carries the derived walk (`CreationsWalkTheirType`); #1899, that the realization admits `.create .frozen` and `.create .word`, of a value that fits |
| `CreationsListHandles`, that a frozen value holds no handle of a shared object | SHARE-1 and TYPE-12 on the value's type, and that a handle's type says which kind of object it names | #1976 |
| `ViewsTellHandles` | the answer of `Judges.holdsHandle` read against the store, of an access with no resolved place too. #1920 proves that a view covers the accesses, not what the answer says | #1975 |
| `LaunchValuesCovered` | PAR-1: a member's statement consumes its arguments. The machine does so in the launching row, which #1920's accesses of the member do not include | #1975 |

### The other reasons a row gives: `RowPremises`

| Premise | What gives it | Owner |
| --- | --- | --- |
| `form` | L2's recognition and L13's names, for each row | #1879 |
| `typing` | L3's typing of each operand | #1879 |
| `modeled` | true once each form `StopOwner.unmodeled` lists has a row | the item `stopTable` names beside the reason, #2454, #2452 or #762 |
| `named` | the texts of the operations and outcomes the reader supplies (`RowParams`) | #762 |

A reason is a text (`.outside why`), and `StopsExcluded` compares texts. So
every `stops` premise, `form` and `typing` also says that no row outside the
owner's gives one of the owner's texts.

### Premises of the chapters' statements that no field names

`CallStepsProgress` takes only what the tables above give. The other
statements of L6 are not part of the composition, but L4's, L8's and L12's
owners read their conclusions, and they take these.

| Premise | What gives it | Owner |
| --- | --- | --- |
| `ResolvedOverlapSound` | `viewsOverlapSound` (proved) at a machine whose answers are true and whose running frames hold well-formed references | #1877, proved; #814: the references, and `CoverTargetsHeld`, which `comparedTargetsHeld` (proved) carries to the paths a call compares; #762: what that takes of the views, that place resolution takes a path step by step (`OverlapAt.Appends`) and that no row or contract names a loop-header summary (`Boundary.NamesNoSummary`) |
| `RowCoverHyp`, the writes | `viewsCoverWrites` (proved), from L4's accesses, the two views' agreement and that of their runs (`RunsAgree`), and `FormedBefore` | #1877, proved; #508: `FormedBefore`; #762: the points' nodes in `RunsAgree`; #1880: its one valuation for both chapters |
| `RowCoverHyp`, the reads | no statement | #508 |
| `CoversSelectCallPlaces` | false of some correct programs as it stands (`LEAN-L6.md`); it is restated with `RowApartSound` | #508 |
| `ConstArgsUnwritten` | `constArgs_of_const2` (proved), from CONST-2's judgment of a const program that lists `constWritesOf` of the calls | #1877, proved; #762: that program |
| `EntryReferentsApart` | the trusted base (`EntryMeets`, `Safety.lean`) | #1824 |
| `ParametersMissOpenedStates` | `ParameterStateApart` of L4, through the map | #1225 |
| `RowsFollowRenaming` | the rows use identities only as names | #762 |
| `SafeRuns` | the composition itself (`NeverStuckAt`, `RaceFreeAt`) | #516 |
| `LicensedCreatesNone`, `LicensedSharesNone`, `LicensedReadsNone`, `LicensedStartsNone` | conditions EFF-3 sets on a licensed call | none: hypotheses on the call, met where the statement is used |
| `ArgsUnchangedBetween`, `ResultsKeptBetween` | the state between the two calls of a deduplication (parts L4 and L8) | none: hypotheses on the two calls, met where the statement is used |
| `CallTakesNothing` | that the deduplicated call's step only reads, reads no one-word cell's word and ends no argument whose release does work (parts L3 and L4) | none: a hypothesis on the second call, met where the statement is used |
| `ResultUntouched` | L2's graph and temporaries, L4's ownership and L12's joins, between an exit's write and the return sink | [#2111](S5-PREMISES/2111.md) derives the save and isolation through cleanup and whole joins from source operand delivery under the listed premises. `ForwardedFailureReturned` still takes it as a premise. |
| `RunningCovered` | the cover of the execution's arrivals (`ArrivalsCoveredIn`), at each running frame's. `ArrivalPaths.covered` gives it of an execution that takes no parallel group's permission, and nothing gives it of another: the states need not cover an overlapped member's arrival | #1880: the executions that take no permission. For the others `holds` needs another ground, #2118 |
| `LocalDerivationSound` | `DerivesSound` (#1205), at the frames of the run, given that each read of a question of chapter 7 is available there and each reference it reads through points where the state records. The second follows along a run as it does for the clauses (`ClauseReadsAvailable`, #2001) | #1880, with `RunningCovered` and `QueryAgrees` |
| `QueryAgrees` | the translation of chapter 7's question keeps its truth | #1880 |
| `CellsAccumulate`, `CellsLawfulIn` | `siteCode_cellsAccumulate` and `siteCode_cellsLawfulIn` for every `SiteCode`, whose sites list no cells | none |
| `MemberSite.Contributions`, that no row of a member ends an atomic statement (`EndsNoStatement`), whatever its copies hold at the launch | proved for every source, with the rest of `Contributions` (`siteCode_contributions`, [1923.md](S5-PREMISES/1923.md#the-members-of-a-site)) | none |

## What each item owns

| Item | Owns | Leaves to |
| --- | --- | --- |
| #1876 | `RealizesProgram` admits `.host`, `.input` and `.endExecution`, and the proved theorems of chapter 7 still follow | #1889: `.tail`; #1890: `.overlap`; #1896: host functions that create, share or end a handle; #1225: that the rows meet the relation. #1899: `.close`, `.create .frozen` and `.create .word` |
| #1877 | the condition that chapter 7's and chapter 9's views describe one program (`ViewsAgree`), with the map between their nodes, and the premises the tables say it proves from that condition | #762: the views themselves and that they agree; #508: the reads; #1891: calls that chapter 7's coarser row does not separate, functions of several results, and that the paths `apartGround` compares select places and miss each other's range bases; #814: that those places do not overlap; #1880: one valuation for both chapters, `RunningCovered` and `QueryAgrees`; #1225: the entry's node and `ParametersMissOpenedStates` |
| #1934 | `RowStopsExcluded`, proved (`rowStopsExcluded`) from four statements alone ([the boundary facts](LEAN-L4/1935.md), [the later accesses](LEAN-L4/1936.md), and [L4's table](LEAN-L4.md#the-rows-stops-in-four-parts-1934)), without `FramesAgree`; `OwnershipStepsProgress`, proved from it with the next row's (`ownershipStepsProgress`) | #1225: that the rows meet `attempts` and `headers` |
| #1895 | `ReleaseStopsExcluded`, proved | #1225: that the rows meet `attempts` and `headers` |
| #1879 | `StopsExcluded .form` and `.typing`, `ValuesWellTyped`, `TypeValuesExact` | #1043 and #1637: L3's own statements |
| #1880 | `holds`, from `RunningCovered`, `LocalDerivationSound` and `QueryAgrees`, in the executions that take no parallel group's permission; a filled `StateSetting` and the laws the table above gives it, the reads of the setting from L6 (`rowPaths`, `rowWrites` and `component`, which `RowsRead` asks to be the source's; the slots a segment, a page or a window part of a row selects, `rowSlots`, which `RowsRead` asks to be those of `rangeCells`; the fields, slots and measures, which `PlacesRead` asks to be the ones the rows select; `Scope.requires`, `Member.accesses`, `Judges.next`), and one valuation that meets both chapter 7's and chapter 9's statements (`RunsAgree`) | #1205: the theory's laws; #893: what takes the setting as a parameter; #2118: `holds` in the other executions |
| #1881 | the statements of the five pieces and the proof that they give the edges that led to each arrival and the exclusion of `.operations` stops for executions that reach no parallel group (`piecesDescribe`); the judgments of the states acceptance reads; the conditions a true reading meets (`StateReading`) | #1910 to #1913, #2021, #2011: the pieces; #1915: groups run in order; #893: overlapped groups; #762: the conditions of every source, and the reads of a type invariant |
| #1910 | `AcceptedCodeFormed`, proved with the order of `srcCode`'s points (`SymCode.Ordered`), and `accepted_states` | none |
| #1911 | `RowTakesActs` and `ClauseReadsAvailable` from their parts ([its record](LEAN-L8/1911.md)); the statement of `AcceptedOperationsDefined` | #1998 to #2001: the parts; #2002: `AcceptedOperationsDefined`; #2021: what they take of other sources |
| #1998 | `ExpressionsTakeActs`, which gives `RowsTake.calls` | #1999, #2021 |
| [#2416](S5-PREMISES/2416.md#combined-proof) including [#2224](S5-PREMISES/2224.md#final-selector) | `exchange_second_of_sources` and `exchanges_of_prefixes` connect the cuts and both writes conditionally. `ExchangeSourceFacts` and `ExchangeSecondTarget` remain open. `ExchangeSite.one_type` proves one type of the two places from the swap's event | #2416 owns the operand, prefix and final exchange proofs for #2259. The event's place is the field `exchanges`, owed by #1225. The read composition uses #2263 under active tables (#2317). #2457 owes `ParameterUsesChecked` for #2259. The second target needs no such check. Recheck the local selection with #2257 |
| #1999 | `ReferencesSelect`, `WritesTakeActs` | #2021 |
| #2000 | `FormsTakeActs` | #1998, #1999, #2021 |
| #2001 | `SelectedReadsAvailable` | #1999: `ReferencesSelect` |
| #2002 | `AcceptedOperationsDefined` | none |
| #1912 | `EntriesAndReturns`, using #2189 for callee guarantees | #1998 to #2001, #2021: what it takes of rows, reads and other sources |
| #1913 | `JoinsAndHeaders` | #1910, #1998 to #2001, #2021: what it takes of them |
| #1914 | `other_reads_kept` and `others_kept`, proved: a step of another strand or the host keeps what a strand can read, and so what its state reads where each root of the state is placed there ([its record](LEAN-L8/1914.md)) | #2021: that the roots are placed there, proved |
| #2021 | `OthersAndAtomic`, proved ([its record](S5-PREMISES/2021.md)) | none |
| #2011 | `ObjectStatesKept`, `GuardedStatesTyped` | #1998 to #2000: that a row takes its acts |
| #1915 | `StatePremises.inOrder` | #893: `overlapped` |
| #1967 | one induction on an execution that gives together the premises that depend on each other: `holds`, the description of the execution and the count of handles; `MeasuresTyped` | #1880, #1910 to #1913, #2021, #2011: what each step gives |
| #1882 | `covered`, `sites`, `stayLocal`, `firstFrame` and `names` of `StepsFaithful`, and what `ContextPremises.stops` still says | #1798: `counted`; #827: live objects |
| #1923 | what [its own file](S5-PREMISES/1923.md) says, proved | none |

No premise has two of these items as its owner. `CodeFormed`,
`ValuesWellTyped` and `TypeValuesExact` were
named by the background of none of them on 2026-12-23; the table gives each
to the item whose other work it needs.

## Two answers the items need

**Chapter 7's realization excludes eight controls.** `controlMatches`
(`proof/Whitefoot/Realizes.lean`) ends in a default case that is false. No
case names the controls below, and its one case for a creation is
`.create .shared`. `RealizesProgram` asks every running frame to be at a node
whose step it realizes, so it is false of the code of a program that reaches
one of them, and `OwnershipPremises.realizes` cannot be proved of it, whatever
the rows are.

| Control | What reaches it | Owner |
| --- | --- | --- |
| `.host`, `.input`, `.endExecution` | a host call, an input of the host, an end of the execution | #1876 |
| `.tail` | a self-tail transfer | #1889 |
| `.overlap` | an overlapped run | #1890 |
| `.create .frozen` | a call of `frozen_new`, which the construct table's own row makes (`Prelude.objectOp`, `ObjectOp.apply`) | #1899 |
| `.create .word` | the supplied definition of `decision_cell_new` (`Prelude/Supplied.lean`) | #1899 |
| `.close` | the supplied definition of `shared_close` (`Prelude/Supplied.lean`) | #1899 |

#1888 covers the first three lines only; #814 and #1225 come after it.
`realizes` stays unproved of the programs that reach the last three until
#1899 is done too.

**Safety needs a written value to fit its place, not to equal its source.**
`writesMatchSources` compares the value a write leaves with its source's
operands (`srcGives`): equal for one operand and for an aggregate, and only
of the result's shape (`fitsTy`) for an operation, whose value chapter 7 does
not know. The uses in chapter 7's proofs are these.

- Every use of `srcGives` ends in `FitEdit.source_fit`, whose conclusion is
  that the value fits the destination's type. The equality of the first two
  cases only carries the operands' fit to it
  (`proof/Whitefoot/OwnProofs/RowKeeps.lean`, `Here.source_step` and
  `Here.init`).
- The writes that are no source's are used as values: the new `len` of an end
  take (`OwnProofs/RowShape.lean`), and what `evWrites` says a transfer and a
  selection's binders receive (`OwnProofs/RowKeeps.lean`, `Here.binds`).
  These are places and shapes the ownership state tracks.

So chapter 7's safety needs no equality for an operation's result, and
`fitsTy` there is enough. Which value an operation gives matters to the facts
of chapter 8, and `Describes` says it: each machine row makes its symbolic
step's acts. Neither statement is to be strengthened for the other.
